//! STARK Fibonacci Proof — Off-chain prover + devnet submission (Single-TX Verification).
//!
//! Generates a complete STARK proof for Fibonacci sequence computation,
//! uploads it to a Solana devnet program, and triggers on-chain verification
//! using single-tx verification (OP_VERIFY).

use anyhow::{Context, Result};
use sha2::{Sha256, Digest};
use solana_rpc_client::rpc_client::RpcClient;
use solana_sdk::{
    commitment_config::CommitmentConfig,
    compute_budget::ComputeBudgetInstruction,
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
    signature::{Keypair, Signer},
    system_instruction,
    transaction::Transaction,
};
use std::str::FromStr;
use std::thread;
use std::time::Duration;

// ============================================================
// Configuration — edit these before running
// ============================================================

const PROGRAM_ID: &str = ""; // Paste your deployed program ID here
const RPC_URL: &str = "https://api.devnet.solana.com";

// ============================================================
// STARK Parameters
// ============================================================

const TRACE_LEN: usize = 32;
const BLOWUP: usize = 16;
const LDE_SIZE: usize = TRACE_LEN * BLOWUP; // 512
const LOG_LDE: u32 = 9;
const LOG_TRACE: u32 = 5;
const NUM_QUERIES: usize = 4;
const NUM_FRI_LAYERS: usize = 7;
const FRI_STOP_DEGREE: usize = 4;
const MERKLE_DEPTH: usize = 9;
const GRINDING_BITS: usize = 20;
const COSET_OFFSET: u64 = PRIMITIVE_ROOT;

const HEADER_SIZE: usize = 96;
const MAX_ACCOUNT_SIZE: usize = 96 + 20 * 1024;
const OP_INIT: u8 = 0x01;
const OP_WRITE_PROOF: u8 = 0x02;
const OP_VERIFY: u8 = 0x03;

// ============================================================
// Goldilocks Field: p = 2^64 - 2^32 + 1
// ============================================================

const P: u64 = 0xFFFFFFFF00000001;
const PRIMITIVE_ROOT: u64 = 7;
const ONE: u64 = 1;
const ZERO: u64 = 0;

fn field_add(a: u64, b: u64) -> u64 {
    let (sum, carry) = a.overflowing_add(b);
    if carry || sum >= P { sum.wrapping_sub(P) } else { sum }
}

fn field_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { P - (b - a) }
}

fn reduce128(x: u128) -> u64 {
    let x_lo = x as u64;
    let x_hi = (x >> 64) as u64;
    let mid = (x_hi as u128) * ((1u128 << 32) - 1);
    let sum = (x_lo as u128) + mid;
    let s_lo = sum as u64;
    let s_hi = (sum >> 64) as u64;
    let adj = (s_hi as u128) * ((1u128 << 32) - 1);
    let sum2 = (s_lo as u128) + adj;
    (sum2 % (P as u128)) as u64
}

fn field_mul(a: u64, b: u64) -> u64 { reduce128((a as u128) * (b as u128)) }

fn field_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut result = ONE;
    base = if base >= P { base % P } else { base };
    while exp > 0 {
        if exp & 1 == 1 { result = field_mul(result, base); }
        exp >>= 1;
        if exp > 0 { base = field_mul(base, base); }
    }
    result
}

fn field_inv(a: u64) -> u64 {
    assert!(a != 0, "division by zero");
    field_pow(a, P - 2)
}

fn field_generator(log_n: u32) -> u64 {
    assert!(log_n <= 32);
    field_pow(PRIMITIVE_ROOT, (P - 1) >> log_n)
}

fn field_from_bytes(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&bytes[..8]);
    let val = u64::from_le_bytes(buf);
    if val >= P { val - P } else { val }
}

// ============================================================
// AIR Constraint Evaluation
// ============================================================

fn evaluate_constraints(
    x: u64, t_x: u64, t_gx: u64, t_g2x: u64,
    trace_omega: u64, trace_len: usize,
    a0: u64, a1: u64, result: u64, alpha: u64,
) -> u64 {
    let transition_num = field_sub(t_g2x, field_add(t_gx, t_x));
    let x_n = field_pow(x, trace_len as u64);
    let x_n_minus_1 = field_sub(x_n, ONE);
    let g_n_1 = field_pow(trace_omega, (trace_len - 1) as u64);
    let g_n_2 = field_pow(trace_omega, (trace_len - 2) as u64);
    let exc1 = field_sub(x, g_n_1);
    let exc2 = field_sub(x, g_n_2);
    let exceptions = field_mul(exc1, exc2);
    let transition = field_mul(transition_num, field_mul(exceptions, field_inv(x_n_minus_1)));

    let b0 = field_mul(field_sub(t_x, a0), field_inv(field_sub(x, ONE)));
    let b1 = field_mul(field_sub(t_x, a1), field_inv(field_sub(x, trace_omega)));
    let br = field_mul(field_sub(t_x, result), field_inv(field_sub(x, g_n_1)));

    let alpha2 = field_mul(alpha, alpha);
    let alpha3 = field_mul(alpha2, alpha);
    let mut comp = transition;
    comp = field_add(comp, field_mul(alpha, b0));
    comp = field_add(comp, field_mul(alpha2, b1));
    comp = field_add(comp, field_mul(alpha3, br));
    comp
}

// ============================================================
// SHA-256 Hashing (off-chain)
// ============================================================

fn sha256_hash(data: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(data);
    let r = h.finalize();
    let mut out = [0u8; 32];
    out.copy_from_slice(&r);
    out
}

fn hash_leaf(value: &[u8; 8]) -> [u8; 32] {
    let mut input = Vec::with_capacity(12);
    input.extend_from_slice(b"leaf:");
    input.extend_from_slice(value);
    sha256_hash(&input)
}

fn hash_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut input = Vec::with_capacity(64);
    input.extend_from_slice(left);
    input.extend_from_slice(right);
    sha256_hash(&input)
}

// ============================================================
// Merkle Tree
// ============================================================

fn build_merkle_tree(values: &[u64]) -> (Vec<Vec<[u8; 32]>>, [u8; 32]) {
    let leaves: Vec<[u8; 32]> = values.iter().map(|v| hash_leaf(&v.to_le_bytes())).collect();
    let mut layers: Vec<Vec<[u8; 32]>> = vec![leaves];
    while layers.last().unwrap().len() > 1 {
        let prev = layers.last().unwrap();
        let next: Vec<[u8; 32]> = (0..prev.len())
            .step_by(2)
            .map(|i| hash_pair(&prev[i], &prev[i + 1]))
            .collect();
        layers.push(next);
    }
    let root = layers.last().unwrap()[0];
    (layers, root)
}

fn get_merkle_proof(layers: &[Vec<[u8; 32]>], index: usize) -> Vec<[u8; 32]> {
    let mut proof = Vec::new();
    let mut idx = index;
    for layer in &layers[..layers.len() - 1] {
        let sibling = if idx & 1 == 0 { idx + 1 } else { idx - 1 };
        proof.push(layer[sibling]);
        idx >>= 1;
    }
    proof
}

// ============================================================
// FFT over Goldilocks
// ============================================================

fn bit_reverse(mut x: usize, bits: usize) -> usize {
    let mut r = 0;
    for _ in 0..bits { r = (r << 1) | (x & 1); x >>= 1; }
    r
}

fn fft(values: &mut [u64], omega: u64) {
    let n = values.len();
    let log_n = n.trailing_zeros() as usize;
    for i in 0..n {
        let j = bit_reverse(i, log_n);
        if i < j { values.swap(i, j); }
    }
    let mut len = 1;
    while len < n {
        let step_omega = field_pow(omega, (n / (2 * len)) as u64);
        for start in (0..n).step_by(2 * len) {
            let mut w = ONE;
            for j in 0..len {
                let u = values[start + j];
                let v = field_mul(values[start + j + len], w);
                values[start + j] = field_add(u, v);
                values[start + j + len] = field_sub(u, v);
                w = field_mul(w, step_omega);
            }
        }
        len *= 2;
    }
}

fn ifft(values: &mut [u64], omega: u64) {
    let n = values.len();
    fft(values, field_inv(omega));
    let n_inv = field_inv(n as u64);
    for v in values.iter_mut() { *v = field_mul(*v, n_inv); }
}

fn evaluate_on_coset(coeffs: &[u64], domain_size: usize, omega: u64, offset: u64) -> Vec<u64> {
    let mut shifted = vec![ZERO; domain_size];
    let mut offset_pow = ONE;
    for (i, &c) in coeffs.iter().enumerate() {
        shifted[i] = field_mul(c, offset_pow);
        offset_pow = field_mul(offset_pow, offset);
    }
    fft(&mut shifted, omega);
    shifted
}

// ============================================================
// Fiat-Shamir Transcript
// ============================================================

fn fs_alpha(trace_root: &[u8; 32]) -> u64 {
    let mut input = Vec::with_capacity(37);
    input.extend_from_slice(trace_root);
    input.extend_from_slice(b"alpha");
    field_from_bytes(&sha256_hash(&input))
}

fn fs_fri_challenges(comp_root: &[u8; 32], fri_roots: &[[u8; 32]]) -> Vec<u64> {
    let mut challenges = Vec::with_capacity(1 + fri_roots.len());
    let seed = {
        let mut input = Vec::new();
        input.extend_from_slice(comp_root);
        input.extend_from_slice(b"fri");
        sha256_hash(&input)
    };
    challenges.push(field_from_bytes(&seed));
    let mut prev = seed;
    for root in fri_roots {
        let mut input = Vec::new();
        input.extend_from_slice(&prev);
        input.extend_from_slice(root);
        input.extend_from_slice(b"fold");
        let h = sha256_hash(&input);
        challenges.push(field_from_bytes(&h));
        prev = h;
    }
    challenges
}

fn fs_query_indices(fri_roots: &[[u8; 32]], num_queries: usize, domain_size: usize, nonce: u32) -> Vec<usize> {
    let mut seed_input = Vec::new();
    for root in fri_roots { seed_input.extend_from_slice(root); }
    seed_input.extend_from_slice(b"queries");
    seed_input.extend_from_slice(&nonce.to_le_bytes());
    let seed = sha256_hash(&seed_input);
    let mut indices = Vec::with_capacity(num_queries);
    for i in 0..num_queries {
        let mut input = Vec::new();
        input.extend_from_slice(&seed);
        input.extend_from_slice(&(i as u16).to_le_bytes());
        let h = sha256_hash(&input);
        let idx = u32::from_le_bytes(h[..4].try_into().unwrap()) as usize % domain_size;
        indices.push(idx);
    }
    indices
}

// ============================================================
// Proof-of-Work Grinding
// ============================================================

/// Check if a hash has GRINDING_BITS leading zero bits.
fn check_grinding_bits(seed: &[u8; 32]) -> bool {
    let full_bytes = GRINDING_BITS / 8;
    let remaining_bits = GRINDING_BITS % 8;
    for i in 0..full_bytes {
        if seed[i] != 0 { return false; }
    }
    if remaining_bits > 0 {
        let mask = 0xFF << (8 - remaining_bits);
        if seed[full_bytes] & mask != 0 { return false; }
    }
    true
}

fn grind_nonce(fri_roots: &[[u8; 32]]) -> u32 {
    let mut base_input = Vec::new();
    for root in fri_roots { base_input.extend_from_slice(root); }
    base_input.extend_from_slice(b"queries");
    let base_len = base_input.len();
    for nonce in 0u32.. {
        base_input.truncate(base_len);
        base_input.extend_from_slice(&nonce.to_le_bytes());
        let seed = sha256_hash(&base_input);
        if check_grinding_bits(&seed) {
            // Also check query index uniqueness before accepting
            let indices = fs_query_indices(fri_roots, NUM_QUERIES, LDE_SIZE, nonce);
            let mut unique = true;
            for i in 0..indices.len() {
                for j in (i + 1)..indices.len() {
                    if indices[i] == indices[j] {
                        unique = false;
                        break;
                    }
                }
                if !unique { break; }
            }
            if unique { return nonce; }
        }
    }
    unreachable!()
}

// ============================================================
// FRI Prover
// ============================================================

fn fri_fold(evals: &[u64], omega: u64, offset: u64, alpha: u64) -> Vec<u64> {
    let half = evals.len() / 2;
    let two_inv = field_inv(2);
    (0..half)
        .map(|i| {
            let x = field_mul(offset, field_pow(omega, i as u64));
            let f_even = field_mul(field_add(evals[i], evals[i + half]), two_inv);
            let f_odd = field_mul(field_sub(evals[i], evals[i + half]), field_inv(field_mul(2, x)));
            field_add(f_even, field_mul(alpha, f_odd))
        })
        .collect()
}

// ============================================================
// Full STARK Prover
// ============================================================

fn generate_proof(a0: u64, a1: u64) -> (Vec<u8>, u64) {
    println!("  Generating Fibonacci trace...");
    let mut trace = vec![ZERO; TRACE_LEN];
    trace[0] = a0;
    trace[1] = a1;
    for i in 2..TRACE_LEN { trace[i] = field_add(trace[i - 1], trace[i - 2]); }
    let result = trace[TRACE_LEN - 1];

    println!("  Interpolating (IFFT)...");
    let trace_omega = field_generator(LOG_TRACE);
    let mut trace_coeffs = trace.clone();
    ifft(&mut trace_coeffs, trace_omega);

    println!("  LDE on coset domain...");
    let lde_omega = field_generator(LOG_LDE);
    let trace_lde = evaluate_on_coset(&trace_coeffs, LDE_SIZE, lde_omega, COSET_OFFSET);

    println!("  Committing trace...");
    let (trace_layers, trace_root) = build_merkle_tree(&trace_lde);

    println!("  Computing composition polynomial...");
    let alpha = fs_alpha(&trace_root);
    let mut comp_lde = vec![ZERO; LDE_SIZE];
    for i in 0..LDE_SIZE {
        let x = field_mul(COSET_OFFSET, field_pow(lde_omega, i as u64));
        comp_lde[i] = evaluate_constraints(
            x, trace_lde[i],
            trace_lde[(i + BLOWUP) % LDE_SIZE],
            trace_lde[(i + 2 * BLOWUP) % LDE_SIZE],
            trace_omega, TRACE_LEN, a0, a1, result, alpha,
        );
    }

    println!("  Committing composition...");
    let (comp_layers, comp_root) = build_merkle_tree(&comp_lde);

    println!("  FRI protocol ({} layers)...", NUM_FRI_LAYERS);
    let mut all_fri_roots: Vec<[u8; 32]> = Vec::new();
    let mut all_fri_evals: Vec<Vec<u64>> = Vec::new();
    let mut all_fri_merkle: Vec<Vec<Vec<[u8; 32]>>> = Vec::new();
    let mut current_evals = comp_lde.clone();
    let mut current_omega = lde_omega;
    let mut current_offset = COSET_OFFSET;

    for layer in 0..NUM_FRI_LAYERS {
        let ch = fs_fri_challenges(&comp_root, &all_fri_roots);
        let folded = fri_fold(&current_evals, current_omega, current_offset, ch[layer]);
        current_omega = field_mul(current_omega, current_omega);
        current_offset = field_mul(current_offset, current_offset);
        let (merkle_layers, root) = build_merkle_tree(&folded);
        all_fri_roots.push(root);
        all_fri_evals.push(current_evals.clone());
        all_fri_merkle.push(merkle_layers);
        current_evals = folded;
    }

    assert_eq!(current_evals.len(), FRI_STOP_DEGREE);

    println!("  Grinding for nonce ({} bits)...", GRINDING_BITS);
    let grinding_nonce = grind_nonce(&all_fri_roots);
    println!("  Found nonce: {} (after ~{} attempts)", grinding_nonce, grinding_nonce + 1);

    println!("  Assembling proof ({} queries)...", NUM_QUERIES);
    let query_indices = fs_query_indices(&all_fri_roots, NUM_QUERIES, LDE_SIZE, grinding_nonce);

    let mut out = Vec::new();
    // Proof header (76 bytes)
    out.extend_from_slice(&trace_root);
    out.extend_from_slice(&comp_root);
    out.extend_from_slice(&(NUM_FRI_LAYERS as u16).to_le_bytes());
    out.extend_from_slice(&(NUM_QUERIES as u16).to_le_bytes());
    out.extend_from_slice(&(current_evals.len() as u16).to_le_bytes());
    out.extend_from_slice(&(MERKLE_DEPTH as u16).to_le_bytes());
    out.extend_from_slice(&grinding_nonce.to_le_bytes());

    // FRI roots
    for root in &all_fri_roots { out.extend_from_slice(root); }
    // Final poly
    for &val in &current_evals { out.extend_from_slice(&val.to_le_bytes()); }

    // Per-query data
    for &q_pos in &query_indices {
        let positions = [q_pos % LDE_SIZE, (q_pos + BLOWUP) % LDE_SIZE, (q_pos + 2 * BLOWUP) % LDE_SIZE];
        // Trace values
        for &pos in &positions { out.extend_from_slice(&trace_lde[pos].to_le_bytes()); }
        // Trace Merkle proofs
        for &pos in &positions {
            let proof = get_merkle_proof(&trace_layers, pos);
            for hash in proof.iter().take(MERKLE_DEPTH) { out.extend_from_slice(hash); }
            for _ in proof.len()..MERKLE_DEPTH { out.extend_from_slice(&[0u8; 32]); }
        }
        // Composition value + proof
        out.extend_from_slice(&comp_lde[q_pos].to_le_bytes());
        let cp = get_merkle_proof(&comp_layers, q_pos);
        for hash in cp.iter().take(MERKLE_DEPTH) { out.extend_from_slice(hash); }
        for _ in cp.len()..MERKLE_DEPTH { out.extend_from_slice(&[0u8; 32]); }

        // FRI layer data (val + sibling + 2 Merkle proofs per layer)
        let mut fri_pos = q_pos;
        let mut fri_domain_size = LDE_SIZE;
        for layer in 0..NUM_FRI_LAYERS {
            let src = &all_fri_evals[layer];
            let half = fri_domain_size / 2;
            let val = src[fri_pos];
            let sib_pos = if fri_pos < half { fri_pos + half } else { fri_pos - half };
            let conj = src[sib_pos];
            out.extend_from_slice(&val.to_le_bytes());
            out.extend_from_slice(&conj.to_le_bytes());
            let depth = MERKLE_DEPTH - layer;
            let src_merkle = if layer == 0 { &comp_layers } else { &all_fri_merkle[layer - 1] };
            // Val proof
            let val_proof = get_merkle_proof(src_merkle, fri_pos % src_merkle[0].len());
            for hash in val_proof.iter().take(depth) { out.extend_from_slice(hash); }
            for _ in val_proof.len().min(depth)..depth { out.extend_from_slice(&[0u8; 32]); }
            // Sibling proof
            let sib_proof = get_merkle_proof(src_merkle, sib_pos % src_merkle[0].len());
            for hash in sib_proof.iter().take(depth) { out.extend_from_slice(hash); }
            for _ in sib_proof.len().min(depth)..depth { out.extend_from_slice(&[0u8; 32]); }
            fri_pos = fri_pos % half;
            fri_domain_size = half;
        }
    }

    (out, result)
}

// ============================================================
// Transaction Helpers
// ============================================================

fn load_keypair(path: &str) -> Result<Keypair> {
    let data = std::fs::read_to_string(path).context("reading keypair file")?;
    let bytes: Vec<u8> = serde_json::from_str(&data).context("parsing keypair JSON")?;
    Keypair::try_from(bytes.as_slice()).map_err(|e| anyhow::anyhow!("invalid keypair: {}", e))
}

fn send_tx(rpc: &RpcClient, payer: &Keypair, ixs: &[Instruction], extra: &[&Keypair]) -> Result<String> {
    let blockhash = rpc.get_latest_blockhash()?;
    let mut signers: Vec<&Keypair> = vec![payer];
    signers.extend(extra);
    let tx = Transaction::new_signed_with_payer(ixs, Some(&payer.pubkey()), &signers, blockhash);
    let sig = rpc.send_and_confirm_transaction_with_spinner(&tx)?;
    Ok(sig.to_string())
}

// ============================================================
// Main
// ============================================================

fn main() -> Result<()> {
    println!("=== STARK Fibonacci Proof — Devnet (Single-TX Verification) ===\n");
    println!("Security: {} queries x log2({}) + {} grinding = {} bits\n",
        NUM_QUERIES, BLOWUP, GRINDING_BITS, NUM_QUERIES * 4 + GRINDING_BITS);

    if PROGRAM_ID.is_empty() {
        eprintln!("ERROR: Set PROGRAM_ID in src/main.rs to your deployed program address.");
        std::process::exit(1);
    }

    // Accept keypair path as CLI arg or use default Solana CLI path
    let keypair_path = std::env::args().nth(1).unwrap_or_else(|| {
        let home = std::env::var("HOME")
            .or_else(|_| std::env::var("USERPROFILE"))
            .unwrap_or_else(|_| ".".to_string());
        format!("{}/.config/solana/id.json", home)
    });

    let program_id = Pubkey::from_str(PROGRAM_ID)?;
    let rpc = RpcClient::new_with_commitment(RPC_URL.to_string(), CommitmentConfig::confirmed());
    let payer = load_keypair(&keypair_path)?;

    println!("Program:  {}", program_id);
    println!("Payer:    {}", payer.pubkey());
    println!("Balance:  {:.4} SOL\n", rpc.get_balance(&payer.pubkey())? as f64 / 1e9);

    let a0: u64 = 1;
    let a1: u64 = 1;
    println!("Generating STARK proof for fib({}, {}, {})...", a0, a1, TRACE_LEN);
    let (proof_bytes, result) = generate_proof(a0, a1);
    println!("  Result: {}", result);
    println!("  Proof size: {} bytes\n", proof_bytes.len());

    // Create verification account
    println!("--- Creating verification account ---");
    let account_kp = Keypair::new();
    let lamports = rpc.get_minimum_balance_for_rent_exemption(MAX_ACCOUNT_SIZE)?;

    let create_ix = system_instruction::create_account(
        &payer.pubkey(), &account_kp.pubkey(), lamports, MAX_ACCOUNT_SIZE as u64, &program_id,
    );

    let mut init_data = vec![OP_INIT];
    init_data.extend_from_slice(&a0.to_le_bytes());
    init_data.extend_from_slice(&a1.to_le_bytes());
    init_data.extend_from_slice(&result.to_le_bytes());
    init_data.extend_from_slice(&(TRACE_LEN as u64).to_le_bytes());
    init_data.extend_from_slice(&(BLOWUP as u64).to_le_bytes());

    let init_ix = Instruction::new_with_bytes(
        program_id, &init_data,
        vec![AccountMeta::new(payer.pubkey(), true), AccountMeta::new(account_kp.pubkey(), true)],
    );

    let sig = send_tx(&rpc, &payer, &[create_ix, init_ix], &[&account_kp])?;
    println!("  Init tx: {}", sig);
    println!("  Account: {}\n", account_kp.pubkey());

    // Upload proof in chunks
    println!("--- Uploading proof ({} bytes) ---", proof_bytes.len());
    let chunk_size = 900;
    let mut offset = 0usize;
    let mut chunk_num = 0;
    while offset < proof_bytes.len() {
        let end = (offset + chunk_size).min(proof_bytes.len());
        let chunk = &proof_bytes[offset..end];
        let mut data = vec![OP_WRITE_PROOF];
        data.extend_from_slice(&(offset as u16).to_le_bytes());
        data.extend_from_slice(chunk);
        let ix = Instruction::new_with_bytes(
            program_id, &data,
            vec![AccountMeta::new(payer.pubkey(), true), AccountMeta::new(account_kp.pubkey(), false)],
        );
        let sig = send_tx(&rpc, &payer, &[ix], &[])?;
        chunk_num += 1;
        println!("  Chunk {}: {} bytes at offset {} — {}", chunk_num, chunk.len(), offset, sig);
        offset = end;
        thread::sleep(Duration::from_millis(500));
    }

    // Verify on-chain (single transaction)
    println!("\n--- Verifying on-chain (single tx) ---");
    let cu_ix = ComputeBudgetInstruction::set_compute_unit_limit(1_400_000);

    let verify_ix = Instruction::new_with_bytes(
        program_id, &[OP_VERIFY],
        vec![AccountMeta::new(payer.pubkey(), true), AccountMeta::new(account_kp.pubkey(), false)],
    );
    let sig = send_tx(&rpc, &payer, &[cu_ix, verify_ix], &[])?;
    println!("  Verify tx: {}", sig);

    // Check result
    let acc = rpc.get_account(&account_kp.pubkey())?;
    let status = acc.data[8];
    match status {
        2 => println!("\n*** STARK PROOF VERIFIED ON DEVNET ***\n  fib({}, {}, len={}) = {}\n  Security: {}-bit conjectured soundness",
            a0, a1, TRACE_LEN, result, NUM_QUERIES * 4 + GRINDING_BITS),
        3 => println!("\n*** VERIFICATION FAILED ***"),
        s => println!("\n*** UNEXPECTED STATUS: {} ***", s),
    }

    Ok(())
}

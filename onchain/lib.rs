//! STARK Fibonacci Verifier — Single-file Solana Program
//!
//! Verifies STARK proofs of Fibonacci sequence computation on-chain.
//! Uses Goldilocks field (p = 2^64 - 2^32 + 1), FRI protocol, and
//! Fiat-Shamir transcript with SHA-256.
//!
//! Supports both single-tx verification (OP_VERIFY) and multi-tx
//! batched verification (OP_VERIFY_BATCH) for CU-constrained environments.
//!
//! Designed for Solana Playground (beta.solpg.io) — paste this file as lib.rs.

use solana_program::{
    account_info::{next_account_info, AccountInfo},
    entrypoint,
    entrypoint::ProgramResult,
    hash,
    msg,
    program_error::ProgramError,
    pubkey::Pubkey,
};

entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    data: &[u8],
) -> ProgramResult {
    if data.is_empty() {
        return Err(ProgramError::InvalidInstructionData);
    }
    match data[0] {
        OP_INIT => process_init(program_id, accounts, data),
        OP_WRITE_PROOF => process_write_proof(program_id, accounts, data),
        OP_VERIFY => {
            msg!("STARK: Verify proof (single-tx)");
            process_verify(program_id, accounts)
        }
        OP_VERIFY_BATCH => {
            msg!("STARK: Verify proof batch");
            process_verify_batch(program_id, accounts, data)
        }
        _ => {
            msg!("STARK: Unknown opcode 0x{:02x}", data[0]);
            Err(ProgramError::InvalidInstructionData)
        }
    }
}

// ============================================================
// Constants & Account Layout
// ============================================================

const DISCRIMINATOR: [u8; 8] = *b"STARK\0\0\0";
const OP_INIT: u8 = 0x01;
const OP_WRITE_PROOF: u8 = 0x02;
const OP_VERIFY: u8 = 0x03;
const OP_VERIFY_BATCH: u8 = 0x04;

// Account layout:
//   [0..8]     discriminator
//   [8]        status: 0=empty, 1=proof_loaded, 2=verified_ok, 3=verified_fail
//   [9..41]    authority (Pubkey, 32 bytes — only this signer can write/verify)
//   [41..42]   padding
//   [48..56]   a0 (u64 LE)
//   [56..64]   a1 (u64 LE)
//   [64..72]   result (u64 LE)
//   [72..80]   trace_len (u64 LE)
//   [80..88]   blowup_factor (u64 LE)
//   [88]       batch_bitmap (which verify batches have passed)
//   [89..96]   reserved
//   [96..]     proof data
const HEADER_SIZE: usize = 96;
const AUTHORITY_OFFSET: usize = 9;
const A0_OFFSET: usize = 48;
const A1_OFFSET: usize = 56;
const RESULT_OFFSET: usize = 64;
const TRACE_LEN_OFFSET: usize = 72;
const BLOWUP_OFFSET: usize = 80;
const BATCH_BITMAP_OFFSET: usize = 88;
const MAX_ACCOUNT_SIZE: usize = 96 + 20 * 1024; // 4 queries → ~16KB proof + header

// Hardcoded security parameters — verifier MUST NOT trust proof header
const EXPECTED_NUM_QUERIES: usize = 4;
const EXPECTED_NUM_FRI_LAYERS: usize = 7;
const EXPECTED_MERKLE_DEPTH: usize = 9;
const EXPECTED_GRINDING_BITS: usize = 20;
const EXPECTED_FRI_FINAL_POLY_LEN: usize = 4;
const QUERIES_PER_BATCH: usize = 4;
const NUM_BATCHES: usize = 1; // EXPECTED_NUM_QUERIES / QUERIES_PER_BATCH
const MAX_TRACE_LEN: usize = 1024;
const MAX_BLOWUP: usize = 16;
const EXPECTED_TRACE_LEN: usize = 32;
const EXPECTED_BLOWUP: usize = 16;

// ============================================================
// Custom Errors
// ============================================================

#[derive(Debug, Clone)]
enum StarkError {
    AlreadyInitialized,
    NotInitialized,
    InvalidProof,
    VerificationFailed,
    WriteOverflow,
    InvalidBatch,
}

impl From<StarkError> for ProgramError {
    fn from(e: StarkError) -> Self {
        ProgramError::Custom(e as u32)
    }
}

// ============================================================
// Goldilocks Field Arithmetic: p = 2^64 - 2^32 + 1
// ============================================================

const P: u64 = 0xFFFFFFFF00000001;
const PRIMITIVE_ROOT: u64 = 7;
const ONE: u64 = 1;
const ZERO: u64 = 0;

#[inline(always)]
fn field_add(a: u64, b: u64) -> u64 {
    let (sum, carry) = a.overflowing_add(b);
    if carry || sum >= P { sum.wrapping_sub(P) } else { sum }
}

#[inline(always)]
fn field_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { P - (b - a) }
}

#[inline(always)]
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

#[inline(always)]
fn field_mul(a: u64, b: u64) -> u64 {
    reduce128((a as u128) * (b as u128))
}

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

#[inline]
fn field_inv(a: u64) -> u64 {
    assert!(a != 0, "division by zero in field inverse");
    field_pow(a, P - 2)
}

fn field_generator(log_n: u32) -> u64 {
    assert!(log_n <= 32, "max 2-adicity is 32");
    let exp = (P - 1) >> log_n;
    field_pow(PRIMITIVE_ROOT, exp)
}

fn field_to_bytes(val: u64) -> [u8; 8] { val.to_le_bytes() }

fn field_from_bytes(bytes: &[u8]) -> u64 {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&bytes[..8]);
    let val = u64::from_le_bytes(buf);
    if val >= P { val - P } else { val }
}

// ============================================================
// Merkle Tree (SHA-256 via Solana syscall)
// ============================================================

fn hash_pair(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let h = hash::hashv(&[left, right]);
    let mut out = [0u8; 32];
    out.copy_from_slice(h.as_ref());
    out
}

fn hash_leaf(value: &[u8; 8]) -> [u8; 32] {
    let h = hash::hashv(&[b"leaf:", value]);
    let mut out = [0u8; 32];
    out.copy_from_slice(h.as_ref());
    out
}

fn merkle_verify(leaf_hash: &[u8; 32], index: usize, proof: &[[u8; 32]], root: &[u8; 32]) -> bool {
    let mut current = *leaf_hash;
    let mut idx = index;
    for sibling in proof {
        if idx & 1 == 0 {
            current = hash_pair(&current, sibling);
        } else {
            current = hash_pair(sibling, &current);
        }
        idx >>= 1;
    }
    current == *root
}

// ============================================================
// AIR Constraints (Fibonacci)
// ============================================================

fn evaluate_constraints(
    x: u64, t_x: u64, t_gx: u64, t_g2x: u64,
    trace_omega: u64, trace_len: usize,
    a0: u64, a1: u64, result: u64, alpha: u64,
) -> u64 {
    // Transition: T(g^2x) - T(gx) - T(x) = 0
    let transition_num = field_sub(t_g2x, field_add(t_gx, t_x));
    let x_n = field_pow(x, trace_len as u64);
    let x_n_minus_1 = field_sub(x_n, ONE);
    let g_n_1 = field_pow(trace_omega, (trace_len - 1) as u64);
    let g_n_2 = field_pow(trace_omega, (trace_len - 2) as u64);
    let exc1 = field_sub(x, g_n_1);
    let exc2 = field_sub(x, g_n_2);
    let exceptions = field_mul(exc1, exc2);
    let transition = field_mul(transition_num, field_mul(exceptions, field_inv(x_n_minus_1)));

    // Boundary constraints
    let b0 = field_mul(field_sub(t_x, a0), field_inv(field_sub(x, ONE)));
    let b1 = field_mul(field_sub(t_x, a1), field_inv(field_sub(x, trace_omega)));
    let br = field_mul(field_sub(t_x, result), field_inv(field_sub(x, g_n_1)));

    // Combine: transition + alpha*b0 + alpha^2*b1 + alpha^3*br
    let alpha2 = field_mul(alpha, alpha);
    let alpha3 = field_mul(alpha2, alpha);
    let mut comp = transition;
    comp = field_add(comp, field_mul(alpha, b0));
    comp = field_add(comp, field_mul(alpha2, b1));
    comp = field_add(comp, field_mul(alpha3, br));
    comp
}

// ============================================================
// FRI Verifier
// ============================================================

const TWO_INV: u64 = (P + 1) / 2;

#[inline]
fn fold_pair(val: u64, sibling: u64, x: u64, alpha: u64) -> u64 {
    let sum = field_add(val, sibling);
    let diff = field_sub(val, sibling);
    let x_inv = field_inv(x);
    let alpha_diff_over_x = field_mul(alpha, field_mul(diff, x_inv));
    field_mul(field_add(sum, alpha_diff_over_x), TWO_INV)
}

// ============================================================
// Proof Parsing
// ============================================================

const PROOF_HEADER_SIZE: usize = 76;

struct ProofHeader {
    trace_root: [u8; 32],
    composition_root: [u8; 32],
    num_fri_layers: usize,
    num_queries: usize,
    fri_final_poly_len: usize,
    merkle_depth: usize,
    grinding_nonce: u32,
}

impl ProofHeader {
    fn from_bytes(data: &[u8]) -> Option<Self> {
        if data.len() < PROOF_HEADER_SIZE { return None; }
        let mut trace_root = [0u8; 32];
        trace_root.copy_from_slice(&data[0..32]);
        let mut composition_root = [0u8; 32];
        composition_root.copy_from_slice(&data[32..64]);
        Some(ProofHeader {
            trace_root,
            composition_root,
            num_fri_layers: u16::from_le_bytes(data[64..66].try_into().ok()?) as usize,
            num_queries: u16::from_le_bytes(data[66..68].try_into().ok()?) as usize,
            fri_final_poly_len: u16::from_le_bytes(data[68..70].try_into().ok()?) as usize,
            merkle_depth: u16::from_le_bytes(data[70..72].try_into().ok()?) as usize,
            grinding_nonce: u32::from_le_bytes(data[72..76].try_into().ok()?),
        })
    }
}

fn read_fri_roots(data: &[u8], offset: usize, count: usize) -> Option<Vec<[u8; 32]>> {
    let mut roots = Vec::with_capacity(count);
    let mut off = offset;
    for _ in 0..count {
        if off + 32 > data.len() { return None; }
        let mut root = [0u8; 32];
        root.copy_from_slice(&data[off..off + 32]);
        roots.push(root);
        off += 32;
    }
    Some(roots)
}

fn read_fri_final_poly(data: &[u8], offset: usize, count: usize) -> Option<Vec<u64>> {
    let mut coeffs = Vec::with_capacity(count);
    let mut off = offset;
    for _ in 0..count {
        if off + 8 > data.len() { return None; }
        coeffs.push(field_from_bytes(&data[off..off + 8]));
        off += 8;
    }
    Some(coeffs)
}

struct QueryReader<'a> {
    data: &'a [u8],
    offset: usize,
    merkle_depth: usize,
    num_fri_layers: usize,
}

impl<'a> QueryReader<'a> {
    fn new(data: &'a [u8], offset: usize, merkle_depth: usize, num_fri_layers: usize) -> Self {
        QueryReader { data, offset, merkle_depth, num_fri_layers }
    }

    fn trace_values(&self) -> Option<[u64; 3]> {
        let off = self.offset;
        if off + 24 > self.data.len() { return None; }
        Some([
            field_from_bytes(&self.data[off..off + 8]),
            field_from_bytes(&self.data[off + 8..off + 16]),
            field_from_bytes(&self.data[off + 16..off + 24]),
        ])
    }

    fn read_merkle_proof(&self, off: usize, depth: usize) -> Option<Vec<[u8; 32]>> {
        let mut proof = Vec::with_capacity(depth);
        let mut o = off;
        for _ in 0..depth {
            if o + 32 > self.data.len() { return None; }
            let mut h = [0u8; 32];
            h.copy_from_slice(&self.data[o..o + 32]);
            proof.push(h);
            o += 32;
        }
        Some(proof)
    }

    fn trace_proofs(&self) -> Option<[Vec<[u8; 32]>; 3]> {
        let base = self.offset + 24;
        let proof_size = self.merkle_depth * 32;
        let p0 = self.read_merkle_proof(base, self.merkle_depth)?;
        let p1 = self.read_merkle_proof(base + proof_size, self.merkle_depth)?;
        let p2 = self.read_merkle_proof(base + 2 * proof_size, self.merkle_depth)?;
        Some([p0, p1, p2])
    }

    fn composition_value(&self) -> Option<u64> {
        let off = self.offset + 24 + 3 * self.merkle_depth * 32;
        if off + 8 > self.data.len() { return None; }
        Some(field_from_bytes(&self.data[off..off + 8]))
    }

    fn composition_proof(&self) -> Option<Vec<[u8; 32]>> {
        let off = self.offset + 24 + 3 * self.merkle_depth * 32 + 8;
        self.read_merkle_proof(off, self.merkle_depth)
    }

    fn fri_layer(&self, layer_idx: usize) -> Option<(u64, u64, Vec<[u8; 32]>, Vec<[u8; 32]>)> {
        let fri_base = self.offset + 24 + 3 * self.merkle_depth * 32 + 8 + self.merkle_depth * 32;
        let mut off = fri_base;
        for l in 0..layer_idx {
            let depth = self.merkle_depth.saturating_sub(l);
            off += 16 + 2 * depth * 32;
        }
        let depth = self.merkle_depth.saturating_sub(layer_idx);
        if off + 16 + 2 * depth * 32 > self.data.len() { return None; }
        let val = field_from_bytes(&self.data[off..off + 8]);
        let sib = field_from_bytes(&self.data[off + 8..off + 16]);
        let val_proof = self.read_merkle_proof(off + 16, depth)?;
        let sib_proof = self.read_merkle_proof(off + 16 + depth * 32, depth)?;
        Some((val, sib, val_proof, sib_proof))
    }

    fn byte_size(&self) -> usize {
        let trace_part = 24 + 3 * self.merkle_depth * 32;
        let comp_part = 8 + self.merkle_depth * 32;
        let mut fri_part = 0;
        for l in 0..self.num_fri_layers {
            let depth = self.merkle_depth.saturating_sub(l);
            fri_part += 16 + 2 * depth * 32;
        }
        trace_part + comp_part + fri_part
    }
}

// ============================================================
// Grinding Check
// ============================================================

/// Check that the query seed has EXPECTED_GRINDING_BITS leading zero bits.
fn check_grinding(query_seed: &[u8]) -> bool {
    let bits = EXPECTED_GRINDING_BITS;
    let full_bytes = bits / 8;
    let remaining_bits = bits % 8;
    for i in 0..full_bytes {
        if query_seed[i] != 0 {
            return false;
        }
    }
    if remaining_bits > 0 {
        let mask = 0xFF << (8 - remaining_bits);
        if query_seed[full_bytes] & mask != 0 {
            return false;
        }
    }
    true
}

// ============================================================
// Verification Context (shared between single-tx and batch)
// ============================================================

/// Common verification logic: parse proof, derive challenges, return everything needed.
/// This avoids duplicating the Fiat-Shamir derivation between verify and verify_batch.
struct VerifyContext {
    header: ProofHeader,
    fri_roots: Vec<[u8; 32]>,
    fri_final_poly: Vec<u64>,
    fri_challenges: Vec<u64>,
    query_indices: Vec<usize>,
    alpha: u64,
    trace_omega: u64,
    lde_omega: u64,
    coset_offset: u64,
    lde_domain_size: usize,
    #[allow(dead_code)]
    queries_start: usize,
    query_offsets: Vec<usize>,
    a0: u64,
    a1: u64,
    result: u64,
    trace_len: usize,
    blowup: usize,
}

fn build_verify_context(acc_data: &[u8]) -> Result<VerifyContext, ProgramError> {
    if acc_data.len() < HEADER_SIZE {
        msg!("Account data too small: {} < {}", acc_data.len(), HEADER_SIZE);
        return Err(StarkError::InvalidProof.into());
    }
    let a0 = u64::from_le_bytes(acc_data[A0_OFFSET..A0_OFFSET + 8].try_into().unwrap());
    let a1 = u64::from_le_bytes(acc_data[A1_OFFSET..A1_OFFSET + 8].try_into().unwrap());
    let result = u64::from_le_bytes(acc_data[RESULT_OFFSET..RESULT_OFFSET + 8].try_into().unwrap());
    let trace_len = u64::from_le_bytes(acc_data[TRACE_LEN_OFFSET..TRACE_LEN_OFFSET + 8].try_into().unwrap()) as usize;
    let blowup = u64::from_le_bytes(acc_data[BLOWUP_OFFSET..BLOWUP_OFFSET + 8].try_into().unwrap()) as usize;

    let proof_data = &acc_data[HEADER_SIZE..];

    let header = ProofHeader::from_bytes(proof_data)
        .ok_or(StarkError::InvalidProof)?;

    let num_fri_layers = EXPECTED_NUM_FRI_LAYERS;
    let num_queries = EXPECTED_NUM_QUERIES;
    let merkle_depth = EXPECTED_MERKLE_DEPTH;
    let fri_final_poly_len = EXPECTED_FRI_FINAL_POLY_LEN;

    if header.num_fri_layers != num_fri_layers {
        msg!("Proof header num_fri_layers {} != expected {}", header.num_fri_layers, num_fri_layers);
        return Err(StarkError::InvalidProof.into());
    }
    if header.num_queries != num_queries {
        msg!("Proof header num_queries {} != expected {}", header.num_queries, num_queries);
        return Err(StarkError::InvalidProof.into());
    }
    if header.merkle_depth != merkle_depth {
        msg!("Proof header merkle_depth {} != expected {}", header.merkle_depth, merkle_depth);
        return Err(StarkError::InvalidProof.into());
    }
    if header.fri_final_poly_len != fri_final_poly_len {
        msg!("Proof header fri_final_poly_len {} != expected {}", header.fri_final_poly_len, fri_final_poly_len);
        return Err(StarkError::InvalidProof.into());
    }

    let fri_roots_offset = PROOF_HEADER_SIZE;
    let fri_roots = read_fri_roots(proof_data, fri_roots_offset, num_fri_layers)
        .ok_or(StarkError::InvalidProof)?;

    let final_poly_offset = fri_roots_offset + num_fri_layers * 32;
    let fri_final_poly = read_fri_final_poly(proof_data, final_poly_offset, fri_final_poly_len)
        .ok_or(StarkError::InvalidProof)?;

    // Fiat-Shamir challenges
    let alpha_hash = hash::hashv(&[&header.trace_root, b"alpha"]);
    let alpha = field_from_bytes(alpha_hash.as_ref());

    let mut fri_challenges = Vec::with_capacity(num_fri_layers);
    let seed_hash = hash::hashv(&[&header.composition_root, b"fri"]);
    fri_challenges.push(field_from_bytes(seed_hash.as_ref()));
    let mut prev_hash = seed_hash;
    for root in &fri_roots {
        let ch = hash::hashv(&[prev_hash.as_ref(), root, b"fold"]);
        fri_challenges.push(field_from_bytes(ch.as_ref()));
        prev_hash = ch;
    }

    // Query seed with grinding nonce
    let mut query_seed_input = Vec::new();
    for root in &fri_roots {
        query_seed_input.extend_from_slice(root);
    }
    query_seed_input.extend_from_slice(b"queries");
    query_seed_input.extend_from_slice(&header.grinding_nonce.to_le_bytes());
    let query_seed = hash::hashv(&[&query_seed_input]);

    // Grinding check: N leading zero bits
    if !check_grinding(query_seed.as_ref()) {
        msg!("Grinding check failed: need {} leading zero bits", EXPECTED_GRINDING_BITS);
        return Err(StarkError::VerificationFailed.into());
    }

    let lde_domain_size = trace_len * blowup;
    let mut query_indices = Vec::with_capacity(num_queries);
    for i in 0..num_queries {
        let idx_hash = hash::hashv(&[query_seed.as_ref(), &(i as u16).to_le_bytes()]);
        let idx_bytes: [u8; 4] = idx_hash.as_ref()[..4].try_into().unwrap();
        let idx = u32::from_le_bytes(idx_bytes) as usize % lde_domain_size;
        query_indices.push(idx);
    }

    // Check for duplicate query indices
    for i in 0..num_queries {
        for j in (i + 1)..num_queries {
            if query_indices[i] == query_indices[j] {
                msg!("Duplicate query index");
                return Err(StarkError::VerificationFailed.into());
            }
        }
    }

    let log_lde = (lde_domain_size as u64).trailing_zeros();
    let lde_omega = field_generator(log_lde);
    let log_trace = (trace_len as u64).trailing_zeros();
    let trace_omega = field_generator(log_trace);
    let coset_offset = PRIMITIVE_ROOT;

    let queries_start = final_poly_offset + fri_final_poly_len * 8;
    let mut query_offsets = Vec::with_capacity(num_queries);
    let mut off = queries_start;
    for _ in 0..num_queries {
        query_offsets.push(off);
        let qr = QueryReader::new(proof_data, off, merkle_depth, num_fri_layers);
        off += qr.byte_size();
    }

    Ok(VerifyContext {
        header,
        fri_roots,
        fri_final_poly,
        fri_challenges,
        query_indices,
        alpha,
        trace_omega,
        lde_omega,
        coset_offset,
        lde_domain_size,
        queries_start,
        query_offsets,
        a0,
        a1,
        result,
        trace_len,
        blowup,
    })
}

// ============================================================
// Query Range Verification
// ============================================================

/// Verify a range of queries [start..end) against the proof.
fn verify_query_range(
    ctx: &VerifyContext,
    proof_data: &[u8],
    query_start: usize,
    query_end: usize,
) -> bool {
    let merkle_depth = EXPECTED_MERKLE_DEPTH;
    let num_fri_layers = EXPECTED_NUM_FRI_LAYERS;

    for q_idx in query_start..query_end {
        let query_pos = ctx.query_indices[q_idx];
        let qr = QueryReader::new(
            proof_data,
            ctx.query_offsets[q_idx],
            merkle_depth,
            num_fri_layers,
        );

        // 1. Read and verify trace values + Merkle proofs
        let trace_vals = match qr.trace_values() {
            Some(v) => v,
            None => return false,
        };
        let trace_proofs = match qr.trace_proofs() {
            Some(v) => v,
            None => return false,
        };

        let positions = [
            query_pos % ctx.lde_domain_size,
            (query_pos + ctx.blowup) % ctx.lde_domain_size,
            (query_pos + 2 * ctx.blowup) % ctx.lde_domain_size,
        ];
        for (i, &pos) in positions.iter().enumerate() {
            let leaf_hash = hash_leaf(&field_to_bytes(trace_vals[i]));
            if !merkle_verify(&leaf_hash, pos, &trace_proofs[i], &ctx.header.trace_root) {
                msg!("Query {}: trace Merkle proof {} failed", q_idx, i);
                return false;
            }
        }

        // 2. Verify composition value + Merkle proof
        let comp_val = match qr.composition_value() {
            Some(v) => v,
            None => return false,
        };
        let comp_proof = match qr.composition_proof() {
            Some(v) => v,
            None => return false,
        };
        let comp_leaf = hash_leaf(&field_to_bytes(comp_val));
        if !merkle_verify(&comp_leaf, query_pos, &comp_proof, &ctx.header.composition_root) {
            msg!("Query {}: composition Merkle proof failed", q_idx);
            return false;
        }

        // 3. Evaluate AIR constraints at the query point
        let x = field_mul(ctx.coset_offset, field_pow(ctx.lde_omega, query_pos as u64));
        let expected_comp = evaluate_constraints(
            x,
            trace_vals[0],
            trace_vals[1],
            trace_vals[2],
            ctx.trace_omega,
            ctx.trace_len,
            ctx.a0, ctx.a1, ctx.result,
            ctx.alpha,
        );

        if expected_comp != comp_val {
            msg!("Query {}: constraint evaluation mismatch", q_idx);
            return false;
        }
    }

    // 4. Verify FRI for this range of queries
    let batch_indices: Vec<usize> = (query_start..query_end).map(|i| ctx.query_indices[i]).collect();
    let batch_offsets: Vec<usize> = (query_start..query_end).map(|i| ctx.query_offsets[i]).collect();

    let fri_ok = verify_fri_queries(
        &ctx.fri_roots,
        &ctx.fri_final_poly,
        &ctx.fri_challenges,
        &batch_indices,
        ctx.lde_domain_size,
        ctx.lde_omega,
        ctx.coset_offset,
        &ctx.header.composition_root,
        proof_data,
        &batch_offsets,
        merkle_depth,
        num_fri_layers,
    );

    fri_ok
}

// ============================================================
// FRI Query Verification
// ============================================================

/// Rebuild a small Merkle tree from the final poly values and return the root.
fn rebuild_final_poly_root(values: &[u64]) -> [u8; 32] {
    let leaves: Vec<[u8; 32]> = values.iter().map(|v| hash_leaf(&field_to_bytes(*v))).collect();
    let mut layer = leaves;
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len() / 2);
        for i in (0..layer.len()).step_by(2) {
            next.push(hash_pair(&layer[i], &layer[i + 1]));
        }
        layer = next;
    }
    layer[0]
}

fn verify_fri_queries(
    fri_roots: &[[u8; 32]],
    fri_final_poly: &[u64],
    fri_challenges: &[u64],
    query_indices: &[usize],
    lde_domain_size: usize,
    lde_omega: u64,
    coset_offset: u64,
    composition_root: &[u8; 32],
    proof_data: &[u8],
    query_offsets: &[usize],
    merkle_depth: usize,
    num_fri_layers: usize,
) -> bool {
    // Verify final poly commitment matches the last FRI root
    let expected_root = rebuild_final_poly_root(fri_final_poly);
    if expected_root != fri_roots[num_fri_layers - 1] {
        msg!("FRI final poly root mismatch");
        return false;
    }

    for (q_idx, &query_pos) in query_indices.iter().enumerate() {
        let qr = QueryReader::new(
            proof_data,
            query_offsets[q_idx],
            merkle_depth,
            num_fri_layers,
        );

        let comp_val = match qr.composition_value() {
            Some(v) => v,
            None => return false,
        };

        let mut current_pos = query_pos;
        let mut current_domain_size = lde_domain_size;
        let mut current_omega = lde_omega;
        let mut current_offset = coset_offset;
        let mut expected_val = comp_val;

        for layer in 0..num_fri_layers {
            let (val, sibling, val_proof, sib_proof) = match qr.fri_layer(layer) {
                Some(v) => v,
                None => return false,
            };

            if val != expected_val {
                return false;
            }

            // Verify Merkle proof for val
            let commitment_root = if layer == 0 {
                composition_root
            } else {
                &fri_roots[layer - 1]
            };
            let leaf_hash = hash_leaf(&field_to_bytes(val));
            if !merkle_verify(&leaf_hash, current_pos, &val_proof, commitment_root) {
                return false;
            }

            // HARDENED: Verify sibling Merkle proof — prevents forged sibling values
            let half = current_domain_size / 2;
            let sibling_pos = if current_pos < half {
                current_pos + half
            } else {
                current_pos - half
            };
            let sibling_leaf = hash_leaf(&field_to_bytes(sibling));
            if !merkle_verify(&sibling_leaf, sibling_pos, &sib_proof, commitment_root) {
                return false;
            }

            // Compute domain point and fold
            let (use_val, use_sib, fold_pos) = if current_pos < half {
                (val, sibling, current_pos)
            } else {
                (sibling, val, current_pos - half)
            };

            let fold_x = field_mul(current_offset, field_pow(current_omega, fold_pos as u64));
            expected_val = fold_pair(use_val, use_sib, fold_x, fri_challenges[layer]);

            current_pos = current_pos % half;
            current_domain_size = half;
            current_omega = field_mul(current_omega, current_omega);
            current_offset = field_mul(current_offset, current_offset);
        }

        // Check against final polynomial
        if current_pos >= fri_final_poly.len() || fri_final_poly[current_pos] != expected_val {
            return false;
        }
    }

    true
}

// ============================================================
// Instruction Processors
// ============================================================

fn process_init(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let iter = &mut accounts.iter();
    let authority = next_account_info(iter)?;
    let account = next_account_info(iter)?;

    if !authority.is_signer { return Err(ProgramError::MissingRequiredSignature); }
    if account.owner != program_id { return Err(ProgramError::IncorrectProgramId); }

    // Reject reinitialization
    {
        let existing = account.data.borrow();
        if existing[..8] == DISCRIMINATOR {
            msg!("Account already initialized");
            return Err(StarkError::AlreadyInitialized.into());
        }
    }

    if data.len() < 41 { return Err(ProgramError::InvalidInstructionData); }
    let a0 = u64::from_le_bytes(data[1..9].try_into().unwrap());
    let a1 = u64::from_le_bytes(data[9..17].try_into().unwrap());
    let result = u64::from_le_bytes(data[17..25].try_into().unwrap());
    let trace_len = u64::from_le_bytes(data[25..33].try_into().unwrap());
    let blowup = u64::from_le_bytes(data[33..41].try_into().unwrap());

    // Validate parameters
    let tl = trace_len as usize;
    let bl = blowup as usize;
    if tl != EXPECTED_TRACE_LEN {
        msg!("Invalid trace_len: {} (expected {})", trace_len, EXPECTED_TRACE_LEN);
        return Err(ProgramError::InvalidInstructionData);
    }
    if bl != EXPECTED_BLOWUP {
        msg!("Invalid blowup: {} (expected {})", blowup, EXPECTED_BLOWUP);
        return Err(ProgramError::InvalidInstructionData);
    }
    let lde_size = tl * bl;
    let log_lde = (lde_size as u64).trailing_zeros();
    if log_lde > 32 || log_lde as usize != EXPECTED_MERKLE_DEPTH {
        msg!("LDE domain size {} incompatible with expected merkle depth {}", lde_size, EXPECTED_MERKLE_DEPTH);
        return Err(ProgramError::InvalidInstructionData);
    }

    let mut acc_data = account.data.borrow_mut();
    // Clear proof region
    for b in acc_data[HEADER_SIZE..].iter_mut() { *b = 0; }

    acc_data[..8].copy_from_slice(&DISCRIMINATOR);
    acc_data[8] = 0; // status: empty

    // Store authority pubkey
    acc_data[AUTHORITY_OFFSET..AUTHORITY_OFFSET + 32].copy_from_slice(authority.key.as_ref());

    // Padding
    acc_data[41..48].fill(0);

    acc_data[A0_OFFSET..A0_OFFSET + 8].copy_from_slice(&a0.to_le_bytes());
    acc_data[A1_OFFSET..A1_OFFSET + 8].copy_from_slice(&a1.to_le_bytes());
    acc_data[RESULT_OFFSET..RESULT_OFFSET + 8].copy_from_slice(&result.to_le_bytes());
    acc_data[TRACE_LEN_OFFSET..TRACE_LEN_OFFSET + 8].copy_from_slice(&trace_len.to_le_bytes());
    acc_data[BLOWUP_OFFSET..BLOWUP_OFFSET + 8].copy_from_slice(&blowup.to_le_bytes());
    acc_data[BATCH_BITMAP_OFFSET] = 0; // clear batch bitmap
    acc_data[89..96].fill(0);

    msg!("Initialized STARK account: a0={}, a1={}, result={}, trace_len={}", a0, a1, result, trace_len);
    Ok(())
}

fn process_write_proof(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let iter = &mut accounts.iter();
    let authority = next_account_info(iter)?;
    let account = next_account_info(iter)?;

    if !authority.is_signer { return Err(ProgramError::MissingRequiredSignature); }
    if account.owner != program_id { return Err(ProgramError::IncorrectProgramId); }

    // Verify discriminator, freeze status, and authority
    {
        let acc_data = account.data.borrow();
        if acc_data[..8] != DISCRIMINATOR { return Err(StarkError::NotInitialized.into()); }
        let status = acc_data[8];
        if status >= 2 {
            msg!("Account already verified (status={}), writes are frozen", status);
            return Err(StarkError::AlreadyInitialized.into());
        }
        let stored = Pubkey::new_from_array(
            acc_data[AUTHORITY_OFFSET..AUTHORITY_OFFSET + 32].try_into().unwrap()
        );
        if *authority.key != stored {
            msg!("Authority mismatch: expected {}, got {}", stored, authority.key);
            return Err(ProgramError::MissingRequiredSignature);
        }
    }

    if data.len() < 3 { return Err(ProgramError::InvalidInstructionData); }
    let offset = u16::from_le_bytes(data[1..3].try_into().unwrap()) as usize;
    let chunk = &data[3..];
    let dest_start = HEADER_SIZE + offset;
    let dest_end = dest_start + chunk.len();

    let mut acc_data = account.data.borrow_mut();
    if dest_end > acc_data.len() {
        msg!("Write overflow: offset={} len={} account_size={}", offset, chunk.len(), acc_data.len());
        return Err(StarkError::WriteOverflow.into());
    }
    acc_data[dest_start..dest_end].copy_from_slice(chunk);
    acc_data[8] = 1; // status: proof_loaded
    msg!("Wrote {} bytes at proof offset {}", chunk.len(), offset);
    Ok(())
}

/// Legacy single-tx verification (verifies ALL queries in one transaction).
fn process_verify(program_id: &Pubkey, accounts: &[AccountInfo]) -> ProgramResult {
    let iter = &mut accounts.iter();
    let authority = next_account_info(iter)?;
    let account = next_account_info(iter)?;

    if !authority.is_signer { return Err(ProgramError::MissingRequiredSignature); }
    if account.owner != program_id { return Err(ProgramError::IncorrectProgramId); }

    let acc_data = account.data.borrow();
    if acc_data[..8] != DISCRIMINATOR { return Err(StarkError::NotInitialized.into()); }

    // Verify authority
    let stored = Pubkey::new_from_array(
        acc_data[AUTHORITY_OFFSET..AUTHORITY_OFFSET + 32].try_into().unwrap()
    );
    if *authority.key != stored {
        msg!("Authority mismatch");
        return Err(ProgramError::MissingRequiredSignature);
    }

    let ctx = build_verify_context(&acc_data)?;
    let proof_data = &acc_data[HEADER_SIZE..];

    msg!("Verifying all {} queries in single tx", EXPECTED_NUM_QUERIES);

    let ok = verify_query_range(&ctx, proof_data, 0, EXPECTED_NUM_QUERIES);

    if !ok {
        msg!("Verification failed");
        drop(acc_data);
        set_status(account, 3);
        return Err(StarkError::VerificationFailed.into());
    }

    drop(acc_data);
    set_status(account, 2); // verified_ok
    msg!("STARK proof VERIFIED: fib({}, {}, len={}) = {}", ctx.a0, ctx.a1, ctx.trace_len, ctx.result);
    Ok(())
}

/// Multi-tx batch verification. Each batch verifies QUERIES_PER_BATCH queries.
/// When all batches pass, status is set to verified_ok.
///
/// Data format: [OP_VERIFY_BATCH, batch_index: u8]
fn process_verify_batch(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    data: &[u8],
) -> ProgramResult {
    let iter = &mut accounts.iter();
    let authority = next_account_info(iter)?;
    let account = next_account_info(iter)?;

    if !authority.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if account.owner != program_id {
        return Err(ProgramError::IncorrectProgramId);
    }

    if data.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    let batch_index = data[1] as usize;

    if batch_index >= NUM_BATCHES {
        msg!("Invalid batch index: {} (max {})", batch_index, NUM_BATCHES - 1);
        return Err(StarkError::InvalidBatch.into());
    }

    let acc_data = account.data.borrow();
    if acc_data[..8] != DISCRIMINATOR {
        return Err(StarkError::NotInitialized.into());
    }

    let stored_authority = Pubkey::new_from_array(
        acc_data[AUTHORITY_OFFSET..AUTHORITY_OFFSET + 32].try_into().unwrap()
    );
    if *authority.key != stored_authority {
        msg!("Authority mismatch");
        return Err(ProgramError::MissingRequiredSignature);
    }

    let ctx = build_verify_context(&acc_data)?;
    let proof_data = &acc_data[HEADER_SIZE..];

    let query_start = batch_index * QUERIES_PER_BATCH;
    let query_end = (query_start + QUERIES_PER_BATCH).min(EXPECTED_NUM_QUERIES);

    msg!("Verifying batch {}: queries {}..{}", batch_index, query_start, query_end);

    let ok = verify_query_range(&ctx, proof_data, query_start, query_end);

    if !ok {
        msg!("Batch {} verification failed", batch_index);
        drop(acc_data);
        set_status(account, 3);
        return Err(StarkError::VerificationFailed.into());
    }

    // Update batch bitmap
    let current_bitmap = acc_data[BATCH_BITMAP_OFFSET];
    drop(acc_data);

    let new_bitmap = current_bitmap | (1u8 << batch_index);
    {
        let mut acc_data = account.data.borrow_mut();
        acc_data[BATCH_BITMAP_OFFSET] = new_bitmap;
    }

    // Check if all batches are done
    let all_batches_mask = (1u8 << NUM_BATCHES) - 1;
    if new_bitmap & all_batches_mask == all_batches_mask {
        set_status(account, 2); // verified_ok
        msg!("All batches verified! STARK proof VERIFIED: fib({}, {}, len={}) = {}",
            ctx.a0, ctx.a1, ctx.trace_len, ctx.result);
    } else {
        msg!("Batch {} passed (bitmap: 0b{:08b}, need: 0b{:08b})",
            batch_index, new_bitmap, all_batches_mask);
    }

    Ok(())
}

fn set_status(account: &AccountInfo, status: u8) {
    let mut data = account.data.borrow_mut();
    data[8] = status;
}

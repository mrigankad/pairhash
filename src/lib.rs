//! A keyed, non-cryptographic hash for hash maps. No `unsafe`, no dependencies, no CPU features needed, and the
//! same output on every platform for the same keys.
//!
//! 1. **Absorb.** Input is summed into a 128 bit accumulator, every word under its own secret key word:
//!    integers as `x * K[i]`, and 16 byte blocks as `(a + K[i]) * (b + K[i+1])` (the NH hash from UMAC).
//!    The products do not depend on each other, so the CPU runs them in parallel. Data of more than 64 bytes is
//!    first reduced to 16, in the same way but with keys of its own.
//! 2. **Chain.** Only once the key words run out, the accumulator becomes two coefficients of a polynomial modulo
//!    `2^127 - 1`.
//! 3. **Finish.** `((lo + A0) * (mix(hi, lo) + A1) + B) >> 64`, modulo `2^128`, with 128 bit keys that are
//!    different for every map.
//!
//! See DESIGN.md for the collision bound, its proof, and what it does not cover.
//!
//! ```
//! # #[cfg(feature = "std")] {
//! let mut map = pairhash::HashMap::default();
//! map.insert("key", 1);
//! assert_eq!(map["key"], 1);
//! # }
//! ```
//!
//! # Without the standard library
//!
//! Turn off the default feature `std`. `RandomState::new` and the map types are then missing, as they need random
//! numbers from the operating system. Bring your own to [`Table::from_random`] and [`RandomState::with_keys`].

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

use core::fmt;
use core::hash::{BuildHasher, Hasher};

/// Key words per block.
const WORDS: usize = 128;
const P127: u128 = (1 << 127) - 1;

/// The secret key words for absorbing input. One table is enough for a whole program.
pub struct Table {
    words: [u64; WORDS],
    /// The same two for the data of long `write`s only. Their results are input to the polynomial at `point`, so
    /// the proof needs them to be independent of it.
    long: [u64; WORDS],
    long_point: u128,
    /// Where the polynomial is evaluated. Below 2^126.
    point: u128,
}

impl Table {
    /// A table from random words. They must come from a good source, such as the operating system, and stay secret:
    /// otherwise the limit on collisions does not hold.
    pub const fn from_random(random: &[u64; 260]) -> Table {
        let (mut words, mut long) = ([0; WORDS], [0; WORDS]);
        let mut i = 0;
        while i < WORDS {
            words[i] = random[i];
            long[i] = random[WORDS + i];
            i += 1;
        }
        let point = wide(random[256], random[257]) >> 2;
        Table { words, long, point, long_point: wide(random[258], random[259]) >> 2 }
    }
}

const fn wide(high: u64, low: u64) -> u128 {
    (high as u128) << 64 | low as u128
}

/// The keys of the finishing step: 128 bits each.
#[derive(Clone, Copy)]
struct Finish {
    a0: u128,
    a1: u128,
    b: u128,
}

impl Finish {
    const fn from_random(r: &[u64; 6]) -> Finish {
        Finish { a0: wide(r[0], r[1]), a1: wide(r[2], r[3]), b: wide(r[4], r[5]) }
    }
}

/// The first `N` outputs of SplitMix64.
const fn splitmix<const N: usize>(mut state: u64) -> [u64; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        out[i] = z ^ (z >> 31);
        i += 1;
    }
    out
}

/// Builds [`PairHasher`]s. Every `RandomState::new()` has different keys.
#[derive(Clone)]
pub struct RandomState {
    table: &'static Table,
    finish: Finish,
}

impl RandomState {
    /// Keys that nobody can know: the secrets of the process, and a count, so that every map has different ones.
    #[cfg(feature = "std")]
    pub fn new() -> Self {
        random::state()
    }

    /// The same hashes in every run and on every platform. The keys are then public to anyone who knows the seed and
    /// the source, so do not use this where an attacker chooses the input.
    pub fn with_seed(seed: u64) -> Self {
        static FIXED: Table = Table::from_random(&splitmix(0x243f_6a88_85a3_08d3));
        RandomState { table: &FIXED, finish: Finish::from_random(&splitmix(seed)) }
    }

    /// Keys from your own random words. Use six new ones for every map.
    pub const fn with_keys(table: &'static Table, random: &[u64; 6]) -> Self {
        RandomState { table, finish: Finish::from_random(random) }
    }
}

// The keys must not end up in a log.
impl fmt::Debug for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Table { .. }")
    }
}

impl fmt::Debug for RandomState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("RandomState { .. }")
    }
}

impl fmt::Debug for PairHasher {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("PairHasher { .. }")
    }
}

#[cfg(feature = "std")]
impl Default for RandomState {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl BuildHasher for RandomState {
    type Hasher = PairHasher;
    #[inline(always)]
    fn build_hasher(&self) -> PairHasher {
        PairHasher::new(self.table, self.finish)
    }
}

#[cfg(feature = "std")]
mod random {
    use super::{Finish, PairHasher, RandomState, Table};
    use core::hash::{BuildHasher, Hasher};
    use std::cell::Cell;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::OnceLock;

    struct Process {
        table: Table,
        /// Derives the keys of each map.
        derive: Finish,
    }

    /// Process-wide secrets. Their entropy is what the standard library gets from the OS for its own `RandomState`.
    fn process() -> &'static Process {
        static PROCESS: OnceLock<Process> = OnceLock::new();
        PROCESS.get_or_init(|| {
            let sip = std::collections::hash_map::RandomState::new();
            let random = |from: u64, i: usize| sip.hash_one(from + i as u64);
            Process {
                table: Table::from_random(&core::array::from_fn(|i| random(0, i))),
                derive: Finish::from_random(&core::array::from_fn(|i| random(260, i))),
            }
        })
    }

    pub fn state() -> RandomState {
        thread_local!(static COUNT: Cell<u64> = const { Cell::new(0) });
        static THREADS: AtomicU64 = AtomicU64::new(0);
        thread_local!(static THREAD: u64 = THREADS.fetch_add(1, Ordering::Relaxed));
        let process = process();
        let map = COUNT.with(|c| c.replace(c.get().wrapping_add(1)));
        let thread = THREAD.with(|t| *t);
        let random = core::array::from_fn(|i| {
            let mut h = PairHasher::new(&process.table, process.derive);
            h.write_u64(map);
            h.write_u64(thread);
            h.write_u64(i as u64);
            h.finish()
        });
        RandomState { table: &process.table, finish: Finish::from_random(&random) }
    }
}

/// The standard library's map, with this hash.
#[cfg(feature = "std")]
pub type HashMap<K, V> = std::collections::HashMap<K, V, RandomState>;
/// The standard library's set, with this hash.
#[cfg(feature = "std")]
pub type HashSet<T> = std::collections::HashSet<T, RandomState>;

/// The state of one hash computation.
#[derive(Clone)]
pub struct PairHasher {
    /// `chain`, plus the terms of this block.
    acc: u128,
    /// The polynomial over the finished blocks. It starts from 1, so that their number is part of it.
    chain: u128,
    /// How many key words this block has used.
    used: usize,
    table: &'static Table,
    finish: Finish,
}

#[inline(always)]
fn wide_mul(a: u64, b: u64) -> u128 {
    u128::from(a) * u128::from(b)
}

/// One NH term. The additions must be modular, not xors: the proof needs it.
#[inline(always)]
fn pair(a: u64, b: u64, k: &[u64; 2]) -> u128 {
    wide_mul(a.wrapping_add(k[0]), b.wrapping_add(k[1]))
}

#[inline(always)]
fn u64_at(d: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(d[at..at + 8].try_into().unwrap())
}

#[inline(always)]
fn u32_at(d: &[u8], at: usize) -> u64 {
    u64::from(u32::from_le_bytes(d[at..at + 4].try_into().unwrap()))
}

/// At most 16 bytes as two words. No two inputs of the same length give the same words.
#[inline(always)]
fn read_short(d: &[u8]) -> (u64, u64) {
    let n = d.len();
    if n >= 8 {
        (u64_at(d, 0), u64_at(d, n - 8))
    } else if n >= 4 {
        (u32_at(d, 0), u32_at(d, n - 4))
    } else if n > 0 {
        (u64::from(d[0]) | u64::from(d[n / 2]) << 8 | u64::from(d[n - 1]) << 16, 0)
    } else {
        (0, 0)
    }
}

/// `x` modulo 2^127 - 1, in `0..=P127`.
#[inline(always)]
fn reduce(x: u128) -> u128 {
    (x & P127) + (x >> 127)
}

/// `x * point` modulo 2^127 - 1, for `x <= P127` and `point < 2^126`. Fully reduced.
fn mul_p127(x: u128, point: u128) -> u128 {
    let (x0, x1) = (x as u64, (x >> 64) as u64);
    let (p0, p1) = (point as u64, (point >> 64) as u64);
    let ll = wide_mul(x0, p0);
    let hh = wide_mul(x1, p1);
    // (x1 < 2^63 and p1 < 2^62, so none of these can overflow.)
    let mid = wide_mul(x0, p1) + wide_mul(x1, p0) + (ll >> 64);
    let low = (mid << 64) | u128::from(ll as u64);
    let high = hh + (mid >> 64);
    let r = reduce((low & P127) + ((high << 1) | (low >> 127)));
    if r == P127 { 0 } else { r }
}

impl PairHasher {
    #[inline(always)]
    fn new(table: &'static Table, finish: Finish) -> Self {
        PairHasher { acc: 1, chain: 1, used: 0, table, finish }
    }

    /// The next `N` key words, from a new block if this one has fewer left.
    #[inline(always)]
    fn keys<const N: usize>(&mut self) -> &'static [u64; N] {
        if self.used > WORDS - N {
            // (Not given `self`, which would force the whole state through memory.)
            self.chain = end_block(self.table, self.chain, self.acc, self.used);
            self.acc = self.chain;
            self.used = 0;
        }
        let at = self.used;
        self.used += N;
        self.table.words[at..at + N].try_into().unwrap()
    }

    #[inline(always)]
    fn word(&mut self, x: u64) {
        let [k] = self.keys();
        self.acc = self.acc.wrapping_add(wide_mul(x, *k));
    }
}

/// How many key words were used counts as well, or zeros could be appended. It goes into the high half, which needs
/// no carry.
#[inline(always)]
fn with_count(acc: u128, used: usize) -> u128 {
    acc.wrapping_add((used as u128) << 64)
}

/// The chain after a block of integers and short writes.
#[cold]
#[inline(never)]
fn end_block(table: &Table, chain: u128, acc: u128, used: usize) -> u128 {
    extend(chain, with_count(acc, used).wrapping_sub(chain), table.point)
}

/// Two more coefficients for the polynomial.
#[inline]
fn extend(chain: u128, sum: u128, point: u128) -> u128 {
    let chain = mul_p127(reduce(chain + u128::from(sum as u64)), point);
    mul_p127(reduce(chain + (sum >> 64)), point)
}

/// Two sums, so that one addition does not wait for the one before it.
#[inline(always)]
fn sum_blocks(keys: &[u64], body: &[u8]) -> u128 {
    let (mut even, mut odd) = (0_u128, 0_u128);
    let (mut d, mut k) = (body.chunks_exact(32), keys.chunks_exact(4));
    for (d, k) in (&mut d).zip(&mut k) {
        even = even.wrapping_add(pair(u64_at(d, 0), u64_at(d, 8), &[k[0], k[1]]));
        odd = odd.wrapping_add(pair(u64_at(d, 16), u64_at(d, 24), &[k[2], k[3]]));
    }
    if let (d @ [_, ..], &[k0, k1]) = (d.remainder(), k.remainder()) {
        even = even.wrapping_add(pair(u64_at(d, 0), u64_at(d, 8), &[k0, k1]));
    }
    even.wrapping_add(odd)
}

/// Key words for each `write`, whatever its length: one for the length, eight for the data.
const WRITE_WORDS: usize = 9;

/// The NH terms of more than 16 bytes. Up to 64 there is no loop, and every length in a class does the same work, so
/// that lengths which vary cost few mispredicted branches. Reads may overlap: two inputs of one length still differ
/// in some word.
#[inline(never)]
fn sum_over_16(table: &Table, k: &[u64; WRITE_WORDS], d: &[u8]) -> u128 {
    let n = d.len();
    let at = |i: usize, k0: u64, k1: u64| pair(u64_at(d, i), u64_at(d, i + 8), &[k0, k1]);
    if n <= 64 {
        let ends = at(0, k[1], k[2]).wrapping_add(at(n - 16, k[3], k[4]));
        if n <= 32 {
            return ends;
        }
        return ends.wrapping_add(at(16, k[5], k[6]).wrapping_add(at(n - 32, k[7], k[8])));
    }
    let digest = digest_long(table, d);
    pair(digest as u64, (digest >> 64) as u64, &[k[1], k[2]])
}

/// More than 64 bytes as 16: a polynomial over the NH sums of blocks of 1 KiB, the last of which is only added.
/// It has its own keys, so that the result can be treated like any other 16 bytes.
#[inline(never)]
fn digest_long(table: &Table, data: &[u8]) -> u128 {
    let keys = &table.long;
    let (mut chain, mut rest) = (1, data);
    while rest.len() > WORDS * 8 {
        let (block, after) = rest.split_at(WORDS * 8);
        chain = extend(chain, sum_blocks(keys, block), table.long_point);
        rest = after;
    }
    // Whole pairs, then the last 16 bytes, which may overlap them.
    let body = (rest.len() - 1) / 16 * 16;
    let (last, at) = (&data[data.len() - 16..], body / 8);
    let last = pair(u64_at(last, 0), u64_at(last, 8), &[keys[at], keys[at + 1]]);
    chain.wrapping_add(sum_blocks(&keys[..at], &rest[..body])).wrapping_add(last)
}

impl Hasher for PairHasher {
    #[inline(always)]
    fn write(&mut self, data: &[u8]) {
        let k: &[u64; WRITE_WORDS] = self.keys();
        let sum = if data.len() <= 16 {
            let (a, b) = read_short(data);
            pair(a, b, &[k[1], k[2]])
        } else {
            sum_over_16(self.table, k, data)
        };
        self.acc = self.acc.wrapping_add(wide_mul(data.len() as u64, k[0])).wrapping_add(sum);
    }

    #[inline(always)]
    fn write_u8(&mut self, x: u8) {
        self.word(x.into());
    }
    #[inline(always)]
    fn write_u16(&mut self, x: u16) {
        self.word(x.into());
    }
    #[inline(always)]
    fn write_u32(&mut self, x: u32) {
        self.word(x.into());
    }
    #[inline(always)]
    fn write_u64(&mut self, x: u64) {
        self.word(x);
    }
    #[inline(always)]
    fn write_usize(&mut self, x: usize) {
        self.word(x as u64);
    }
    #[inline(always)]
    fn write_u128(&mut self, x: u128) {
        let k = self.keys();
        self.acc = self.acc.wrapping_add(pair(x as u64, (x >> 64) as u64, k));
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        let sum = with_count(self.acc, self.used);
        let (lo, hi) = (sum as u64, (sum >> 64) as u64);
        // A bijection of (lo, hi), so it cannot add collisions. Without it, the high word of a small integer's
        // product hardly varies, and the result is close to linear in the integer.
        let hi = hi ^ lo.rotate_left(32);
        let Finish { a0, a1, b } = self.finish;
        let product = a0.wrapping_add(lo.into()).wrapping_mul(a1.wrapping_add(hi.into()));
        (product.wrapping_add(b) >> 64) as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mul_p127_matches_double_and_add() {
        let random = splitmix::<80_000>(1);
        let mut random = random.chunks_exact(2).map(|w| super::wide(w[0], w[1]));
        for i in 0..20_000 {
            let mut wide = || random.next().unwrap();
            let x = if i % 50 == 0 { P127 - (i as u128 / 50) % 3 } else { wide() >> 1 };
            let k = if i % 70 == 0 { (1 << 126) - 1 } else { wide() >> 2 };
            let mut want = 0_u128;
            for bit in (0..126).rev() {
                want = (want << 1) % P127;
                if k >> bit & 1 == 1 {
                    want = (want + x % P127) % P127;
                }
            }
            assert_eq!(mul_p127(x, k), want);
        }
    }

    /// The absorb step with 4 bit words, over every key and every pair of blocks: no difference of the 8 bit
    /// results may have probability above 2^-4. And shows the bound fails if the keys are xored in instead.
    #[test]
    fn nh_bound_holds_exhaustively_in_miniature() {
        let worst = |add: fn(u32, u32) -> u32| {
            let mut worst = 0;
            for m in 0..256_u32 {
                for n in 0..m {
                    let mut seen = [0_u32; 256];
                    for k in 0..256_u32 {
                        let f = |m: u32| add(m & 15, k & 15) * add(m >> 4, k >> 4);
                        seen[(f(m).wrapping_sub(f(n)) & 255) as usize] += 1;
                    }
                    worst = worst.max(*seen.iter().max().unwrap());
                }
            }
            worst
        };
        assert!(worst(|a, k| (a + k) & 15) <= 16);
        assert!(worst(|a, k| a ^ k) > 16);
    }

    /// The polynomial with 4 bit words and the prime 2^7 - 1: every pair of sums, every difference, every point. Two
    /// chains of degree d, added to anything modulo 2^8, may agree at d points at most, even though the moduli
    /// differ. (Both are below the prime, so only one difference modulo the prime fits one modulo 2^8.)
    #[test]
    fn polynomial_bound_holds_exhaustively_in_miniature() {
        let chain = |sum: u32, s: u32| ((1 + (sum & 15)) * s + (sum >> 4)) * s % 127;
        // The chains of one block against another
        for x in 0..256 {
            for y in 0..x {
                let mut seen = [0_u32; 256];
                (0..64).for_each(|s| seen[(chain(x, s).wrapping_sub(chain(y, s)) & 255) as usize] += 1);
                assert!(*seen.iter().max().unwrap() <= 2, "{x} {y}");
            }
        }
        // Two blocks against one, as the number of blocks can differ: the coefficients of the difference
        for i in 0..16 * 16 * 31 * 31_i32 {
            let (a, b, c, d) = (1 + i % 16, i / 16 % 16, i / 256 % 31 - 16, i / 7936 - 15);
            let mut seen = [0_u32; 127];
            (0..64).for_each(|s| seen[((((a * s + b) * s + c) * s + d) * s).rem_euclid(127) as usize] += 1);
            assert!(*seen.iter().max().unwrap() <= 4, "{a} {b} {c} {d}");
        }
    }

    /// The finishing step with 4 bit words, over every key: for any two different accumulators, all 256 pairs of
    /// results are exactly equally likely.
    #[test]
    fn finish_is_pairwise_independent_in_miniature() {
        for (x, y) in [(0_u32, 1), (0, 16), (0, 128), (7, 8), (0x80, 0x08), (0xff, 0), (0x5a, 0xa5), (3, 0x33)] {
            let mut seen = [0_u32; 256];
            for a0 in 0..256_u32 {
                for a1 in 0..256_u32 {
                    let p = |x: u32| {
                        let (lo, hi) = (x & 15, x >> 4);
                        let hi = hi ^ ((lo << 2 | lo >> 2) & 15);
                        (a0 + lo) * (a1 + hi)
                    };
                    for b in 0..256_u32 {
                        let f = |x| ((p(x) + b) >> 4) & 15;
                        seen[(f(x) << 4 | f(y)) as usize] += 1;
                    }
                }
            }
            assert!(seen.iter().all(|&c| c == 1 << 16), "{x:x} {y:x}: {seen:?}");
        }
    }
}

//! ns per hash. Latency: each input depends on the previous hash. Throughput: independent inputs.
//! Best of 15 interleaved rounds, so that a slow spell of the machine hits every hash alike.
use std::{collections::HashMap, hash::{BuildHasher, Hash}, hint::black_box, time::Instant};
const ROUNDS: usize = 15;

/// PolymurHash hashes one string at a time. Its own `Hasher` copies the input to a `Vec`, so this is kinder to it:
/// every write is hashed where it is, with the state so far as the tweak, and the 0xff after a `str` costs nothing.
struct PolymurState(&'static polymur_hash::PolymurHash, u64);
/// `BuildHasher::Hasher` cannot borrow, so the parameters are leaked once.
#[derive(Clone)]
struct PolymurBuild(&'static polymur_hash::PolymurHash);
impl BuildHasher for PolymurBuild {
    type Hasher = PolymurState;
    #[inline(always)]
    fn build_hasher(&self) -> Self::Hasher { PolymurState(self.0, 0) }
}
impl std::hash::Hasher for PolymurState {
    #[inline(always)]
    fn write(&mut self, d: &[u8]) { self.1 = self.0.hash_with_tweak(d, self.1) }
    #[inline(always)]
    fn write_u8(&mut self, _: u8) {}
    #[inline(always)]
    fn write_u32(&mut self, x: u32) { self.write(&x.to_le_bytes()) }
    #[inline(always)]
    fn write_u64(&mut self, x: u64) { self.write(&x.to_le_bytes()) }
    #[inline(always)]
    fn finish(&self) -> u64 { self.1 }
}

#[inline(never)]
fn int_lat<S: BuildHasher>(s: &S) -> f64 {
    let t = Instant::now(); let mut x = 1_u64;
    for _ in 0..1_000_000 { x = s.hash_one(x) }
    black_box(x); t.elapsed().as_nanos() as f64 / 1e6
}
#[inline(never)]
fn int_tput<S: BuildHasher>(s: &S) -> f64 {
    let t = Instant::now(); let mut x = 0_u64;
    for i in 0..1_000_000_u64 { x ^= s.hash_one(black_box(i)) }
    black_box(x); t.elapsed().as_nanos() as f64 / 1e6
}
#[inline(never)]
fn tuple_lat<S: BuildHasher>(s: &S) -> f64 {
    let t = Instant::now(); let mut x = 1_u64;
    for _ in 0..1_000_000 { x = s.hash_one((x, x as u32, 7_u64)) }
    black_box(x); t.elapsed().as_nanos() as f64 / 1e6
}
#[inline(never)]
fn str_lat<S: BuildHasher>(s: &S, len: usize) -> f64 {
    let buf = "a".repeat(len + 64); let n = (4_000_000 / (len + 20)).max(2000);
    let t = Instant::now(); let mut x = 0_u64;
    for _ in 0..n { let o = (x & 31) as usize; x = s.hash_one(&buf[o..o + black_box(len)]) }
    black_box(x); t.elapsed().as_nanos() as f64 / n as f64
}
/// Lengths which the branch predictor cannot learn.
#[inline(never)]
fn str_mixed<S: BuildHasher>(s: &S, strs: &[String]) -> f64 {
    let t = Instant::now(); let mut x = 0_u64;
    for v in strs { x ^= s.hash_one(v.as_str()) }
    black_box(x); t.elapsed().as_nanos() as f64 / strs.len() as f64
}
#[inline(never)]
fn map<K: Hash + Eq + Clone, S: BuildHasher + Clone>(s: &S, keys: &[K]) -> f64 {
    let t = Instant::now();
    let mut m = HashMap::with_hasher(s.clone());
    for k in keys { m.insert(k.clone(), 1_u32); }
    let mut n = 0; for k in keys { n += m[k] }
    black_box(n); t.elapsed().as_nanos() as f64 / (2 * keys.len()) as f64
}
fn main() {
    let a = ahash::RandomState::with_seeds(1, 2, 3, 4);
    let p = pairhash::RandomState::new();
    let fq = foldhash::quality::RandomState::default();
    let ff = foldhash::fast::RandomState::default();
    let sip = std::collections::hash_map::RandomState::new();
    let poly = PolymurBuild(Box::leak(Box::new(polymur_hash::PolymurHash::new(1))));
    let fx = rustc_hash::FxBuildHasher;
    let mut r = 1_u64; let mut rnd = || { r = r.wrapping_mul(6364136223846793005).wrapping_add(1); r >> 33 };
    let strs: Vec<String> = (0..200_000).map(|_| "x".repeat(rnd() as usize % 41)).collect();
    let ints: Vec<u64> = (0..200_000).collect();
    let names: Vec<String> = (0..200_000).map(|i| format!("user:{i}")).collect();
    println!("{:<22}{:>9}{:>9}{:>9}{:>9}{:>9}{:>9}{:>9}", "", "pairhash", "ahash", "polymur", "fold-q", "fold-f", "fx", "sip13");
    macro_rules! row { ($n:expr, $f:expr) => {{
        let mut b = [f64::MAX; 7];
        for _ in 0..ROUNDS {
            b[0] = b[0].min($f(&p)); b[1] = b[1].min($f(&a)); b[2] = b[2].min($f(&fq));
            b[3] = b[3].min($f(&ff)); b[4] = b[4].min($f(&fx)); b[5] = b[5].min($f(&sip)); b[6] = b[6].min($f(&poly));
        }
        print!("{:<22}", $n); [0, 1, 6, 2, 3, 4, 5].iter().for_each(|&i| print!("{:>9.2}", b[i])); println!();
    }} }
    row!("u64 latency", |s| int_lat(s));
    row!("u64 throughput", |s| int_tput(s));
    row!("(u64,u32,u64) latency", |s| tuple_lat(s));
    for len in [4, 8, 16, 24, 32, 64, 128, 256, 1024, 4096, 65536] { row!(format!("str {len} latency"), |s| str_lat(s, len)); }
    row!("str 0..40 mixed", |s| str_mixed(s, &strs));
    row!("map u64", |s| map(s, &ints));
    row!("map String", |s| map(s, &names));
}

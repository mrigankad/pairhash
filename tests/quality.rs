use pairhash::{RandomState, Table};
use std::hash::{BuildHasher, Hasher};

fn bytes(s: &RandomState, d: &[u8]) -> u64 {
    let mut h = s.build_hasher();
    h.write(d);
    h.finish()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
}

/// A new table as well as new finishing keys. Leaks the table.
fn fully_keyed(seed: u64) -> RandomState {
    let mut r = Rng(seed);
    let table = Table::from_random(&std::array::from_fn(|_| r.next()));
    RandomState::with_keys(Box::leak(Box::new(table)), &std::array::from_fn(|_| r.next()))
}

/// Worst bias, over (input bit, output bit), of "this input bit flips this output bit", in standard deviations.
fn avalanche(inputs: &mut dyn FnMut() -> Vec<u8>, hash: &dyn Fn(&[u8]) -> u64) -> f64 {
    const N: u32 = 20_000;
    let bits = inputs().len() * 8;
    let mut flips = vec![[0_u32; 64]; bits];
    for _ in 0..N {
        let mut d = inputs();
        let base = hash(&d);
        for (bit, row) in flips.iter_mut().enumerate() {
            d[bit / 8] ^= 1 << (bit % 8);
            let diff = base ^ hash(&d);
            d[bit / 8] ^= 1 << (bit % 8);
            row.iter_mut().enumerate().for_each(|(o, c)| *c += (diff >> o & 1) as u32);
        }
    }
    let sd = (N as f64 / 4.0).sqrt();
    flips.iter().flatten().map(|&c| (c as f64 - N as f64 / 2.0).abs() / sd).fold(0.0, f64::max)
}

#[test]
fn avalanche_of_bytes_and_integers() {
    let mut bad = vec![];
    for seed in 0..4 {
        let s = fully_keyed(seed);
        for len in [1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 24, 32, 33, 64, 100] {
            if len < 3 { continue } // fewer distinct inputs than samples: not a random-input statistic
            let mut r = Rng(seed);
            let z = avalanche(&mut || (0..len).map(|_| r.next() as u8).collect(), &|d| bytes(&s, d));
            if z > 6.5 { bad.push(format!("seed {seed} bytes {len}: {z:.1}")) }
        }
        // Random integers, and small ones, which are what maps mostly hold.
        for limit in [64, 32, 20] {
            let mut r = Rng(seed);
            let z = avalanche(&mut || (r.next() >> (64 - limit)).to_le_bytes().to_vec(), &|d| {
                s.hash_one(u64::from_le_bytes(d.try_into().unwrap()))
            });
            if z > 6.5 { bad.push(format!("seed {seed} u64 below 2^{limit}: {z:.1}")) }
        }
    }
    assert!(bad.is_empty(), "{bad:#?}");
}

fn assert_no_full_collisions(name: &str, mut v: Vec<u64>) {
    v.sort_unstable();
    let same = v.windows(2).filter(|w| w[0] == w[1]).count();
    assert_eq!(same, 0, "{name}");
}

/// Chi squared of the low and the high 16 bits, as standard deviations from its mean. Both signs matter: too even is
/// not random either, but it does not hurt a map, so only "too uneven" fails.
fn assert_spread(name: &str, v: &[u64]) {
    for shift in [0, 24, 48] {
        let mut n = vec![0_u32; 1 << 16];
        v.iter().for_each(|h| n[(h >> shift & 0xffff) as usize] += 1);
        let e = v.len() as f64 / 65536.0;
        let chi: f64 = n.iter().map(|&c| (c as f64 - e).powi(2) / e).sum();
        let z = (chi - 65535.0) / (2.0 * 65535.0_f64).sqrt();
        println!("{name} >> {shift}: {z:.2}");
        assert!(z < 6.0, "{name} bits {shift}..: {z}");
    }
}

#[test]
fn structured_keys() {
    for seed in 0..8 {
        let s = fully_keyed(seed);
        let sets: Vec<(&str, Vec<u64>)> = vec![
            ("sequential", (0..1 << 20).map(|i: u64| s.hash_one(i)).collect()),
            ("high bits", (0..1 << 20).map(|i: u64| s.hash_one(i << 44)).collect()),
            ("middle bits", (0..1 << 20).map(|i: u64| s.hash_one(i << 22)).collect()),
            ("pointers", (0..1 << 20).map(|i: u64| s.hash_one(0x7fff_0000_0000 + i * 64)).collect()),
            ("floats", (0..1 << 20).map(|i: u64| s.hash_one((i as f64).to_bits())).collect()),
            ("grid", (0..1 << 20).map(|i: u32| s.hash_one((i >> 10, i & 1023))).collect()),
            ("text", (0..1 << 20).map(|i: u64| s.hash_one(format!("user:{i}"))).collect()),
        ];
        for (name, v) in sets {
            assert_spread(name, &v);
            assert_no_full_collisions(name, v);
        }
    }
}

/// aHash's own test: every sequence of up to 7 of these words, 21 million inputs.
#[test]
fn sparse_words() {
    const OPTIONS: [u32; 11] =
        [0, 0x1000_0000, 0x2000_0000, 0x4000_0000, 0x8000_0000, 0xF000_0000, 1, 2, 4, 8, 15];
    fn go(s: &RandomState, buf: &mut Vec<u8>, depth: u32, out: &mut Vec<u64>) {
        if depth == 0 { return }
        for o in OPTIONS {
            buf.extend(o.to_le_bytes());
            out.push(bytes(s, buf));
            go(s, buf, depth - 1, out);
            buf.truncate(buf.len() - 4);
        }
    }
    let mut out = vec![];
    go(&fully_keyed(9), &mut vec![], 7, &mut out);
    assert_eq!(out.len(), 21_435_887);
    assert_no_full_collisions("sparse words", out);
}

#[test]
fn two_bytes_set_in_zeros() {
    for (seed, len) in [(1, 16), (2, 64), (3, 256), (4, 2500)] {
        let s = fully_keyed(seed);
        let mut d = vec![0_u8; len];
        let mut out = vec![bytes(&s, &d)];
        let step = (len / 256).max(1);
        for i in (0..len).step_by(step) {
            for j in (i + 1..len).step_by(step) {
                for (a, b) in [(1, 1), (1, 255), (128, 128), (255, 1), (0x80, 1), (255, 255)] {
                    (d[i], d[j]) = (a, b);
                    out.push(bytes(&s, &d));
                }
                (d[i], d[j]) = (0, 0);
            }
        }
        assert_no_full_collisions("two bytes", out);
    }
}

/// Every length matters, including across the block boundary, as does where one `write` ends and the next begins.
#[test]
fn lengths_and_boundaries() {
    let s = fully_keyed(5);
    for fill in [0, 1, 255] {
        let d = vec![fill; 5000];
        assert_no_full_collisions("lengths", (0..=5000).map(|n| bytes(&s, &d[..n])).collect());
        let splits = (0..=3000).map(|n| {
            let mut h = s.build_hasher();
            h.write(&d[..n]);
            h.write(&d[n..3000]);
            h.finish()
        });
        assert_no_full_collisions("splits", splits.collect());
    }
    let zeros = (0..2000).map(|n| {
        let mut h = s.build_hasher();
        (0..n).for_each(|_| h.write_u64(0));
        h.finish()
    });
    assert_no_full_collisions("number of zero words", zeros.collect());
}

/// The data of long writes shares its keys, so only the keys of the 16 byte results tell the writes apart.
#[test]
fn long_writes_in_any_order() {
    let s = fully_keyed(8);
    let parts: Vec<Vec<u8>> = (0..24_u8).map(|i| vec![i; 65 + i as usize / 2 * 100]).collect();
    let mut out = vec![];
    for a in &parts {
        for b in &parts {
            for c in &parts {
                let mut h = s.build_hasher();
                [a, b, c].iter().for_each(|d| h.write(d));
                out.push(h.finish());
            }
        }
    }
    assert_no_full_collisions("order of long writes", out);
}

#[test]
fn every_byte_matters() {
    let s = fully_keyed(6);
    for len in (1..80).chain([1000, 1007, 1008, 1009, 1024, 1025, 2047, 4096]) {
        let mut d = vec![7_u8; len];
        let mut out = vec![bytes(&s, &d)];
        for i in 0..len {
            d[i] ^= 0x80;
            out.push(bytes(&s, &d));
            d[i] ^= 0x80;
        }
        assert_no_full_collisions("flipped byte", out);
    }
}

/// Fixed pairs of inputs an attacker would try, over many keys. Twelve bits of the hash, so that the bound is
/// measurable: it allows 2^-12, plus a negligible term.
#[test]
fn chosen_differences_over_random_keys() {
    let z = [0_u8; 32];
    let mut pairs: Vec<(Vec<u8>, Vec<u8>)> = vec![
        (z[..16].into(), vec![0xff; 16]), // the complement, which collided in older aHash
        (z[..8].into(), z[..9].into()),
        (z.into(), [vec![0; 15], vec![0x80], vec![0; 15], vec![0x80]].concat()),
        (z[..16].into(), [vec![0; 7], vec![0x80], vec![0; 7], vec![0x80]].concat()),
        ([vec![1; 16], vec![2; 16]].concat(), [vec![2; 16], vec![1; 16]].concat()),
    ];
    pairs.push((vec![0; 2100], { let mut d = vec![0; 2100]; d[3] = 0x80; d[1100] = 0x80; d }));
    const KEYS: u64 = 400_000;
    let mut hits = vec![[0_u32; 3]; pairs.len()];
    let mut seeds = Rng(77);
    // The table is leaked, so reuse each one for many finishing keys would not test it; 400k tables is 416 MB.
    for _ in 0..KEYS {
        let s = fully_keyed(seeds.next());
        for ((a, b), n) in pairs.iter().zip(&mut hits) {
            let diff = bytes(&s, a) ^ bytes(&s, b);
            assert_ne!(diff, 0);
            [0, 26, 52].iter().zip(n).for_each(|(at, n)| *n += (diff >> at & 0xfff == 0) as u32);
        }
    }
    let mean = KEYS as f64 / 4096.0;
    println!("expected {mean:.1}: {hits:?}");
    assert!(hits.iter().flatten().all(|&h| (h as f64) < mean + 5.0 * mean.sqrt()), "{hits:?}");
}

#[test]
fn keys_are_not_printed() {
    let s = RandomState::new();
    assert_eq!(format!("{s:?} {:?}", s.build_hasher()), "RandomState { .. } PairHasher { .. }");
}

#[test]
fn hash_map_and_seeds() {
    let mut m = pairhash::HashMap::default();
    (0..100_000).for_each(|i| { m.insert(format!("k{i}"), i); });
    assert!((0..100_000).all(|i| m[&format!("k{i}")] == i));
    assert_eq!(RandomState::with_seed(1).hash_one("a"), RandomState::with_seed(1).hash_one("a"));
    assert_ne!(RandomState::with_seed(1).hash_one("a"), RandomState::with_seed(2).hash_one("a"));
    assert_ne!(RandomState::new().hash_one("a"), RandomState::new().hash_one("a"));
}

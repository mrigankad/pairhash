//! Hashes made by reference/pairhash.py, which shares no code with this crate.
use std::hash::{BuildHasher, Hasher};

#[test]
fn same_as_the_reference() {
    let mut s = 99_u64;
    let data: Vec<u8> = (0..1000)
        .flat_map(|_| {
            s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let z = (s ^ s >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
            (z ^ z >> 31).to_le_bytes()
        })
        .collect();
    let zeros = vec![0; 5000];
    let mut lines = 0;
    for line in include_str!("vectors.txt").lines().filter(|l| !l.starts_with('#')) {
        let mut parts: Vec<&str> = line.split_whitespace().collect();
        let want = u64::from_str_radix(parts.pop().unwrap(), 16).unwrap();
        let mut h = pairhash::RandomState::with_seed(parts[0].parse().unwrap()).build_hasher();
        for call in &parts[1..] {
            let (call, times) = call.split_once('*').unwrap_or((call, "1"));
            for _ in 0..times.parse().unwrap() {
                let x = &call[1..];
                match &call[..1] {
                    "u" => h.write_u64(x.parse().unwrap()),
                    "w" => h.write_u128(x.parse().unwrap()),
                    "b" => h.write(&data[..x.parse().unwrap()]),
                    "z" => h.write(&zeros[..x.parse().unwrap()]),
                    _ => panic!("{line}"),
                }
            }
        }
        assert_eq!(h.finish(), want, "{line}");
        lines += 1;
    }
    assert!(lines >= 161) // CI adds random ones;
}

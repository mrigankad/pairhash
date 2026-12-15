<p align="center"><img src="assets/banner.png" alt="pairhash: a fast hash for maps, with a proof of how rarely two keys collide"></p>

[![crates.io](https://img.shields.io/crates/v/pairhash.svg)](https://crates.io/crates/pairhash) [![docs.rs](https://docs.rs/pairhash/badge.svg)](https://docs.rs/pairhash)

Many fast hashes are tested hard but have no proof. pairhash has a proven limit: two keys picked without knowing the
secret get the same 64 bit hash at most about once in 6 quintillion tries. It is safe Rust with no dependencies, works
without the standard library, and needs no special CPU.

```toml
[dependencies]
pairhash = "0.0.7"
```

```rust
let mut map = pairhash::HashMap::default();
map.insert("key", 1);
```

**Experimental, version 0.0.7.** The output will still change. The proof is checked by Lean, but nobody outside the
project has reviewed what it states.

## Speed

![Time per hash against aHash](assets/speed.png)

Nanoseconds, lower is better. Ryzen 5 5600H, Rust 1.100, default build. Red is time that aHash does not need.

pairhash is slower for single integers and for strings whose length keeps changing. With AES turned on, aHash is about
three times as fast on 4 KiB. If speed is all you need, use foldhash or aHash.

<details>
<summary>All numbers, with PolymurHash, foldhash and SipHash</summary>

| | pairhash | aHash b3d007e | PolymurHash | foldhash quality | SipHash-1-3 |
|---|---|---|---|---|---|
| `u64` | 3.89 | 3.14 | 6.18 | 2.81 | 10.47 |
| `(u64, u32, u64)` | 4.64 | 6.12 | 12.90 | 4.34 | 15.68 |
| `str`, 8 bytes | 6.64 | 6.66 | 8.51 | 6.51 | 13.82 |
| `str`, 16 bytes | 7.05 | 7.07 | 8.64 | 6.73 | 15.23 |
| `str`, 32 bytes | 7.15 | 7.60 | 10.48 | 8.66 | 17.39 |
| `str`, 64 bytes | 8.18 | 9.71 | 13.76 | 10.44 | 22.88 |
| `str`, 128 bytes | 14.75 | 13.39 | 18.84 | 12.24 | 33.98 |
| `str`, 1024 bytes | 52.70 | 67.68 | 73.01 | 45.47 | 191.36 |
| `str`, 4096 bytes | 210.65 | 236.50 | 278.45 | 156.80 | 716.95 |
| `str`, random 0 to 40 bytes | 17.59 | 12.84 | 15.66 | 11.47 | 36.27 |
| `HashMap<u64, u32>` | 24.43 | 20.93 | 25.89 | 21.83 | 44.82 |
| `HashMap<String, u32>` | 142.62 | 145.84 | 169.39 | 141.43 | 201.54 |

Best of 45 rounds. Each hash waits for the one before it, except in the last three rows. PolymurHash is the Rust crate
`polymur-hash`, which also has a proof. It takes whole strings, so here it skips the byte that Rust adds after each one.

</details>

## How it works

![Absorb, chain, finish](assets/how.png)

Each step has a known limit on collisions, and [DESIGN.md](DESIGN.md) adds them up. The proof assistant Lean has
[checked the whole argument](proof/README.md), for the real sizes and down to the bytes. The limit covers inputs chosen without
knowing the secrets. It says nothing about an attacker who can see hashes, and pairhash is not a cryptographic hash.

## Tests

![How often each output bit flips, with one step removed and as it is](assets/tests.png)

* [SMHasher3](https://gitlab.com/fwojcik/smhasher3), the default suite: 188 of 188 tests pass ([log](results/smhasher3.txt)), and the
  longer one: 252 of 252 ([log](results/smhasher3-extra.txt))
* 21 million sparse inputs from aHash's own tests, with no collision
* 161 hashes that match a separate version written in Python from the design, and 5,000 new random ones for every change
* Small versions of the main steps, checked over every possible key
* Eight bugs planted on purpose, all caught

Run them with `cargo test --release`, and the benchmark with `cd bench && cargo run --release`.

## C and C++

[c/pairhash.h](c/pairhash.h) is one header for C99 or C++11, and gives the same hashes as the Rust crate.

```c
static pairhash_table table;             // once per process
pairhash_table_init(&table, random260);  // 260 random words from the operating system
pairhash_keys keys;                      // once per map
pairhash_keys_init(&keys, random6);

uint64_t h = pairhash(&table, &keys, data, size);
```

## Go

```go
import "github.com/mrigankad/pairhash/go" // the package is called pairhash

state := pairhash.New() // once per table
h := state.String("key")
```

It gives the same hashes as Rust and C too. Go's own `hash/maphash` is about as fast on short strings and up to 1.8 times
as fast on long ones, so use this only for the proof, or for the same hashes in several languages.

## Contributing

The most useful help is checking that the Lean statements in [proof](proof/README.md) say what they should. [CONTRIBUTING.md](CONTRIBUTING.md) has the rules for changes.

Licensed under [MIT](LICENSE-MIT) or [Apache 2.0](LICENSE-APACHE).

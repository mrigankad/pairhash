# Contributing

**If you change the algorithm**

* Update the proof in `DESIGN.md` in the same pull request. A change that passes every test can still break the proof.
* Change `proof/PairhashProof/Model.lean`, and make `lake build` pass again.
* Change `reference/pairhash.py` from the new `DESIGN.md`, not from the Rust code, and write the vectors again:
  `python reference/pairhash.py > tests/vectors.txt`.
* Make the same change in `c/pairhash.h` and `go/pairhash.go`.
* Show benchmark results from before and after, and name the CPU.
* Note in the changelog that the output changed.

**If you change anything else**

* `tests/vectors.txt` must stay the same.
* No `unsafe` and no dependencies in the main crate.

Run `cargo test --release`, and `cc -O2 c/test.c -o t && ./t` for C, and `cd go && go test` for Go. For speed, `cd bench && cargo run --release`, a few times: laptops slow down when they get hot.

**Already tried for speed, and slower**

Strings whose length keeps changing are the weak spot: 12.1 ns against 9.5 for aHash on random lengths from 0 to 40 bytes.
These did not help, on a Ryzen 5 5600H:

| Change | Random lengths | 16 bytes |
|---|---|---|
| None | 12.1 | 6.4 |
| 4 to 16 bytes as four 32 bit reads, without a branch at 8 | 15.1 | 9.1 |
| 17 to 64 bytes as four pairs, without a branch at 32 | 13.6 | 6.4 |
| Both | 13.6 | 8.8 |

Putting 17 to 32 bytes inline, and packing several small integers into one key word, were slower as well.

If you can make inputs collide, please report it in private through a GitHub security advisory.

Contributions are licensed under MIT or Apache 2.0, as the crate is.

# Contributing

**If you change the algorithm**

* Update the proof in `DESIGN.md` in the same pull request. A change that passes every test can still break the proof.
* Change `reference/pairhash.py` from the new `DESIGN.md`, not from the Rust code, and write the vectors again:
  `python reference/pairhash.py > tests/vectors.txt`.
* Make the same change in `c/pairhash.h` and `go/pairhash.go`.
* Show benchmark results from before and after, and name the CPU.
* Note in the changelog that the output changed.

**If you change anything else**

* `tests/vectors.txt` must stay the same.
* No `unsafe` and no dependencies in the main crate.

Run `cargo test --release`, and `cc -O2 c/test.c -o t && ./t` for C, and `cd go && go test` for Go. For speed, `cd bench && cargo run --release`, a few times: laptops slow down when they get hot.

If you can make inputs collide, please report it in private through a GitHub security advisory.

Contributions are licensed under MIT or Apache 2.0, as the crate is.

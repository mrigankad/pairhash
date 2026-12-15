# Changelog

## 0.0.7

The first release, on crates.io and GitHub. The output is the same as in 0.0.2.

* Every change is tested with 5,000 new random inputs in Rust, C, Go and Python, and with 200 in the Lean model.

## 0.0.6

The output is the same as in 0.0.2.

* The proof is checked by Lean 4, in `proof/`, from the bytes to the final number.
* `DESIGN.md` said that the degree grows by two for every 128 key words. It is 120, as a block can end early. This
  changes nothing visible in the bound.

## 0.0.5

The output is the same as in 0.0.2.

* A version in Go, in `go/`.
* The proof: the polynomial term is half of what it was, `d / 2^126`, and the finish has a direct proof instead of only a
  citation. An exhaustive test in miniature covers the polynomial.

## 0.0.4

The output is the same as in 0.0.2.

* `Debug` no longer prints the secret keys. Before, logging a `RandomState` or anything that contains one gave them away.
* Works without the standard library: turn off the default feature `std`.
* `Table::from_random` and `RandomState::with_keys`, for keys from your own random words.
* SMHasher3's longer suite (`--extra`) passes as well, 252 of 252.

## 0.0.3

The output is the same as in 0.0.2.

* A version in C: one header, `c/pairhash.h`, which also works without 128 bit integers.
* SMHasher3's default suite passes, 188 of 188. The log is in `results/smhasher3.txt`.
* Automatic tests on x86-64, ARM64, 32 bit and big endian.

## 0.0.2

The output changed.

* Short strings take about a quarter less time: `write` is now small enough that the compiler inlines it.
* Data of more than 64 bytes is reduced to 16 by a function with its own keys.
* A reference implementation in Python, and 161 test vectors made by it.
* PolymurHash is in the benchmark.

## 0.0.1

First version. Never published.

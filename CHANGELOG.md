# Changelog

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

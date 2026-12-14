# Changelog

## 0.0.2

The output changed.

* Short strings take about a quarter less time: `write` is now small enough that the compiler inlines it.
* Data of more than 64 bytes is reduced to 16 by a function with its own keys.
* A reference implementation in Python, and 161 test vectors made by it.
* PolymurHash is in the benchmark.

## 0.0.1

First version. Never published.

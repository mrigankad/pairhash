# Design

Notation: `K[0..128]` and `L[0..128]` are secret random 64 bit words, `A0`, `A1`, `B` secret random 128 bit numbers, `r`
and `s` secret random numbers below 2^126. All are independent. Accumulator arithmetic is modulo 2^128.

## Algorithm

| Call | Added to `acc` | Key words used |
|---|---|---|
| `write_u8` to `write_u64`, `write_usize` | `x * K[i]` | 1 |
| `write_u128` | `(low + K[i]) * (high + K[i+1])` | 2 |
| `write` of n bytes | `n * K[i]`, plus one pair for every 16 bytes of its data words | 9 |

The additions to key words are modulo 2^64. The data words of a `write` are:

| n | Data words |
|---|---|
| 0 to 16 | 2, from reads which may overlap |
| 17 to 32 | the first and the last 16 bytes |
| 33 to 64 | the first 32 and the last 32 bytes |
| over 64 | the two halves of a 128 bit digest |

A `write` always uses nine key words, so the compiler knows where the next call's keys are.

**Digest.** Every 1 KiB of the data but the last (1 to 1024 bytes) is summed as pairs under `L`, and each sum becomes two
coefficients of a polynomial evaluated at `s` modulo 2^127 - 1, which starts from 1. The pairs of the last part, under `L`
again, are added to the polynomial modulo 2^128.

**Chain.** When fewer key words are left than a call needs, `acc + used * 2^64` becomes two coefficients of a polynomial
like that, at `r`, and `K` is used again from the start.

```
acc += chain + used * 2^64
lo, hi = halves of acc
hi ^= rotl(lo, 32)
hash = ((A0 + lo) * (A1 + hi) + B mod 2^128) >> 64
```

`reference/pairhash.py` is the same thing, written to be read and not to be fast.

## Collision bound

**Claim.** Take two different sequences of calls, fixed before the keys are drawn, whose first difference is in the
*value* of a call, not its kind (or where one sequence is the other followed by integers). Then for any `b` chosen
bits of the hash, they are equal with probability at most `2^-b + 2 * 2^-64 + d / 2^126`, where `d` is the degree of the
polynomials: two for every KiB of a long `write`, and two for every 120 key words (a block can end with up to 8 of its 128 unused). Without the `write`s of more than 64
bytes it is `2^-b + 2^-64 + d / 2^126`. The last term is below 2^-70 up to 2^60 bytes. So for the full hash the total is about
2^-63, or 2^-62.4 for long data.

1. *The digest.* Take two long `write`s of the same length with different data. If only the last part differs, then so do
   its words, and the NH theorem applies: the sums of two different inputs have any given difference with probability
   at most 2^-64 (Black, Halevi, Krawczyk, Krovetz, Rogaway, *UMAC*, 1999). This needs `+` and not `^` for the keys. If
   an earlier KiB differs, its sum does except with that same probability, and then the polynomials are different. Two
   polynomials of degree `d` differ by a given amount modulo the prime at no more than `d` points. The addition is modulo
   2^128, but both values are below the prime, so their difference is between -2^127 and 2^127, and only one number
   there fits a given one modulo 2^128. `s` is one of 2^126 points. So the digests are equal with probability at most
   `2^-64 + d / 2^126`.
2. *The first differing block.* If the first difference is an integer or a length, the accumulators of that block
   differ by `(x - x') * K[i] + (terms without K[i])`. For fixed other keys at most one `K[i]` gives any given sum, so
   the probability is at most 2^-64. If it is the data of two equally long `write`s, the data words differ (the reads are
   injective for a given length; for digests, by step 1) and the NH theorem applies again. The digests do not depend on
   `K`. If only the number of zero integers differs, `used` does, or the number of blocks.
3. *Chaining.* Different blocks give different polynomials (the leading 1 covers different numbers of blocks), so the
   argument of step 1 holds again, for `r`. This is why the digest has a point of its own: its polynomial must not be
   able to depend on `r`, as the coefficients have to be fixed before `r` is drawn.
4. *Finish.* `hi ^= rotl(lo, 32)` is a bijection. Call the halves after it `x, y` for one input and `x', y'`
   for the other. Say `y` and `y'` differ; the other case is the same with `A1`. The two values before the shift differ by
   `A0 * (y - y') + (terms without A0)`. As `y - y'` is not a multiple of 2^64, it is `2^v` times an odd number with
   `v < 64`. `A0` is uniform, so the difference is uniform over all numbers with its last `v` bits. Its top 64 bits are
   then uniform, also after a carry from below. `B` is uniform and independent of the difference, so the first value is
   uniform, and given the first, the top 64 bits of the second are uniform. The two hashes are therefore independent and
   uniform, and any `b` bits of them agree with probability exactly 2^-b. (This is Multilinear-HM with one pair, from
   Lemire and Kaser, *Strongly universal string hashing is fast*, 2014.)

For a map this means that the expected number of other keys in a bucket is what a random function would give, plus a
negligible term, whichever keys were chosen in advance.

**Lean has checked the whole proof**, for the full sizes and down to the bytes: see [proof](proof/README.md). The text above is
for people. No person outside the project has reviewed either yet, above all whether the Lean statements say what they should.

SMHasher3 was run with the fixed table of `with_seed`, and its seeds only choose `A0`, `A1` and `B`.

## What the bound does not cover

* **An attacker who sees hashes**, or learns about them from timing, and adapts. The bound is about inputs chosen
  without knowledge of the keys. There is no known attack, but there has been no cryptanalysis either. This is not
  a MAC and not a cryptographic hash.
* **Keys which are not uniform.** Process keys come from the standard library's `RandomState` (SipHash-1-3 with keys
  from the OS). The keys of each map are derived from them by this hash. Both are assumed to look random.
* **Independence between maps.** `K`, `L`, `r` and `s` are shared by the process, so a pair that collides in `acc` (2^-64)
  collides in every map.
* **`with_seed`**, whose keys are public.
* **Sequences that differ in the kind of call** first, such as `write_u64(5)` against `write(b"hello")`. `Hash`
  implementations do not do this for values of one type.

## Prior art

None of the parts is new. NH is from UMAC; NH or a relative plus a polynomial is the plan of UMASH, CLHASH and
HalftimeHash; PolymurHash is a proven, portable hash for short strings with 32 bytes of parameters. What is specific
here is the combination for Rust's streaming `Hasher`: one multiply per integer field, all independent, and a strongly
universal finish, so the bound holds for every subset of output bits.

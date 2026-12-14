# The proof, checked by Lean

Lean 4 checks every step of the collision bound, for the real sizes and down to the bytes. What is left for a person is
to check that it says the right thing. That takes two files:

1. `PairhashProof/Model.lean`, about 150 lines: the algorithm. `Vectors.lean` runs it, and it gives all 161 hashes in
   `tests/vectors.txt`.
2. The statements at the end of `PairhashProof/Main.lean`, with the definitions that they use:

| Name | What it says |
|---|---|
| `pairhash_bound` | For any set of pairs of hashes: the probability is that of two independent random numbers, plus `loss` |
| `pairhash_buckets` | Two inputs share one of `m` equally large buckets with probability at most `1 / m + loss` |
| `pairhash_collision` | The same for the full 64 bits |
| `pairhash_once_in_6_quintillion` | The number in the main README, for inputs of up to 2^60 bytes |
| `Comparable` (in `Calls.lean`) | Which pairs of inputs are covered |
| `Pr` (in `Prob.lean`) | Probability, by counting keys |

`loss` is `2 / 2^64`, plus a term for the polynomials which is far smaller.

**Not covered:** that the Rust, C and Go code is the same as the model (they agree on the test vectors, and on random inputs for
every change), that the keys are uniform
and independent, and everything under "What the bound does not cover" in `DESIGN.md`.

## Run it

Install [elan](https://github.com/leanprover/elan), then, in this directory (about 7 GB):

```
lake exe cache get
lake build
lake env lean --run Vectors.lean ../tests/vectors.txt
```

The build prints the axioms behind each theorem. They must be only `propext`, `Classical.choice` and `Quot.sound`, the
standard ones of Lean. `sorryAx` would mean a gap.

| File | Step in `DESIGN.md` |
|---|---|
| `Read.lean` | Reads cover every byte (1 and 2) |
| `Absorb.lean` | One integer, one NH pair (2) |
| `Polynomial.lean` | The polynomial, and that 2^127 - 1 is prime (1 and 3) |
| `Calls.lean` | Whole sequences of calls (2 and 3) |
| `Finish.lean` | The finish (4) |
| `Main.lean` | Everything together |

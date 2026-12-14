import PairhashProof.Finish
import PairhashProof.Polynomial

/-!
# The whole algorithm

Written to be read next to DESIGN.md, and it runs: `Vectors.lean` checks it against `tests/vectors.txt`.
-/

namespace Pairhash

/-- A word has 64 bits. -/
def N : ℕ := 2 ^ 64

/-- An accumulator has 128. -/
abbrev A := ZMod (N * N)

/-- 128 secret key words -/
abbrev Keys := Fin 128 → Fin N

/-- Key word `i` -/
def key (K : Keys) (i : ℕ) : ℕ := if h : i < 128 then (K ⟨i, h⟩).val else 0

/-- The calls of a `Hasher`. All integers of up to 64 bits are the same. -/
inductive Call
  | int (x : ℕ)
  | wide (low high : ℕ)
  | bytes (data : List ℕ)
  deriving DecidableEq

/-- Values have the size that they have in Rust. -/
def Call.Valid : Call → Prop
  | int x => x < N
  | wide a b => a < N ∧ b < N
  | bytes d => d.length < N ∧ ∀ x ∈ d, x < 256

/-- Key words that a call uses -/
def Call.need : Call → ℕ
  | int _ => 1
  | wide _ _ => 2
  | bytes _ => 9

/-! ## Reading bytes -/

/-- `m` bytes from position `i`, little endian -/
def le (d : List ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => d.getD i 0 + 256 * le d (i + 1) m

/-- 16 bytes as two words -/
def at16 (d : List ℕ) (i : ℕ) : ℕ × ℕ := (le d i 8, le d (i + 8) 8)

/-- Up to 64 bytes as pairs of words -/
def short (d : List ℕ) : List (ℕ × ℕ) :=
  let n := d.length
  if n = 0 then [(0, 0)]
  else if n < 4 then [(d.getD 0 0 + 256 * d.getD (n / 2) 0 + 65536 * d.getD (n - 1) 0, 0)]
  else if n < 8 then [(le d 0 4, le d (n - 4) 4)]
  else if n ≤ 16 then [(le d 0 8, le d (n - 8) 8)]
  else if n ≤ 32 then [at16 d 0, at16 d (n - 16)]
  else [at16 d 0, at16 d (n - 16), at16 d 16, at16 d (n - 32)]

/-! ## Sums -/

/-- One pair, under the key words `i` and `i + 1` -/
def pair (K : Keys) (i : ℕ) (p : ℕ × ℕ) : A :=
  (((p.1 + key K i) % N * ((p.2 + key K (i + 1)) % N) : ℕ) : A)

/-- NH: pairs under the key words from `i` -/
def nh (K : Keys) : ℕ → List (ℕ × ℕ) → A
  | _, [] => 0
  | i, p :: ps => pair K i p + nh K (i + 2) ps

/-- The halves of a sum, as coefficients -/
def halves (s : A) : List ℕ := [s.val % N, s.val / N]

/-- All sums but the last go into the polynomial, and the last is added to it. -/
def combine (r : Fin (2 ^ 126)) (sums : List A) : A :=
  ((chain (sums.dropLast.flatMap halves) ((r.val : ℕ) : ZMod P127)).val : A) + sums.getLastD 0

/-! ## The digest of more than 64 bytes -/

/-- Full blocks of 1 KiB before the last part -/
def blocks (n : ℕ) : ℕ := (n - 1) / 1024

/-- Where the pairs of each part begin. The last part ends with the last 16 bytes, which may overlap. -/
def offsets (n : ℕ) : List (List ℕ) :=
  (List.range (blocks n)).map (fun m => (List.range 64).map fun i => 1024 * m + 16 * i) ++
    [(List.range ((n - 1024 * blocks n - 1) / 16)).map (fun i => 1024 * blocks n + 16 * i) ++ [n - 16]]

def digestSums (L : Keys) (d : List ℕ) : List A :=
  (offsets d.length).map fun part => nh L 0 (part.map (at16 d))

def digest (L : Keys) (s : Fin (2 ^ 126)) (d : List ℕ) : A := combine s (digestSums L d)

/-! ## Calls -/

/-- What a call adds, with its key words from `i`. `D` is the digest. -/
def term (K : Keys) (D : List ℕ → A) (i : ℕ) : Call → A
  | .int x => ((x * key K i : ℕ) : A)
  | .wide a b => pair K i (a, b)
  | .bytes d => ((d.length * key K i : ℕ) : A) +
      nh K (i + 1) (if d.length ≤ 64 then short d else [((D d).val % N, (D d).val / N)])

/-- The sums of the blocks: `used` key words of this one are gone, and `total` is its sum so far. -/
def sums (K : Keys) (D : List ℕ → A) : ℕ → A → List Call → List A
  | used, total, [] => [total + ((used * N : ℕ) : A)]
  | used, total, c :: cs =>
    if 128 < used + c.need then (total + ((used * N : ℕ) : A)) :: sums K D c.need (term K D 0 c) cs
    else sums K D (used + c.need) (total + term K D used c) cs

/-- All the secrets -/
abbrev Secret := (Keys × Keys) × (Fin (2 ^ 126) × Fin (2 ^ 126)) × (A × A × A)

/-- The accumulator at the end -/
def accumulate (K L : Keys) (r s : Fin (2 ^ 126)) (cs : List Call) : A :=
  combine r (sums K (digest L s) 0 0 cs)

/-- `rotl(lo, 32)` -/
def rot32 (x : ℕ) : ℕ := x % 2 ^ 32 * 2 ^ 32 + x / 2 ^ 32

/-- The last step -/
def close (k : A × A × A) (acc : A) : ZMod N :=
  top ((k.1 + ((acc.val % N : ℕ) : A)) * (k.2.1 + (((acc.val / N) ^^^ rot32 (acc.val % N) : ℕ) : A)) + k.2.2)

/-- **pairhash** -/
def hash (k : Secret) (cs : List Call) : ZMod N :=
  close k.2.2 (accumulate k.1.1 k.1.2 k.2.1.1 k.2.1.2 cs)

end Pairhash

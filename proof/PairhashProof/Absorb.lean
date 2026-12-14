import Mathlib

/-!
# Step 2: integers, lengths and NH

Words are natural numbers below `N = 2 ^ w`. (Nothing here needs `N` to be a power of two.)
-/

namespace Pairhash

variable {N : ℕ}

/-- **An integer or a length**: for two different ones, at most one key word gives any difference of the products. -/
theorem mul_key_unique {x y k l : ℕ} (hx : x < N) (hy : y < N) (hk : k < N) (hl : l < N) (hxy : x ≠ y)
    (h : ((x * k : ℕ) : ZMod (N * N)) - ((y * k : ℕ) : ZMod (N * N)) =
      ((x * l : ℕ) : ZMod (N * N)) - ((y * l : ℕ) : ZMod (N * N))) : k = l := by
  have hd : ((N * N : ℕ) : ℤ) ∣ ((x : ℤ) - y) * ((k : ℤ) - l) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢
    linear_combination h
  have hb : |((x : ℤ) - y) * ((k : ℤ) - l)| < ((N * N : ℕ) : ℤ) := by
    rw [abs_mul]
    push_cast
    exact mul_lt_mul'' (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩) (abs_nonneg _) (abs_nonneg _)
  rcases mul_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd hb) with h0 | h0 <;> omega

/-- Two products whose second factors add up to `N` cannot add up to a multiple of `N * N`, except as zeros. -/
theorem bounded {c c' u v M : ℤ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hcM : c < M) (hcM' : c' < M) (hu : 0 < u) (hv : 0 < v)
    (huv : u + v = M) (h : M * M ∣ c * u + c' * v) : c = 0 ∧ c' = 0 := by
  have p1 : 0 ≤ c * u := mul_nonneg hc hu.le
  have p2 : 0 ≤ c' * v := mul_nonneg hc' hv.le
  have q1 : c * u < M * u := mul_lt_mul_of_pos_right hcM hu
  have q2 : c' * v < M * v := mul_lt_mul_of_pos_right hcM' hv
  have q : M * M = M * u + M * v := by rw [← mul_add, huv]
  have h0 : c * u + c' * v = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd h ?_
    rw [abs_of_nonneg (by omega)]
    omega
  constructor
  · rcases mul_eq_zero.1 (by omega : c * u = 0) with h | h <;> omega
  · rcases mul_eq_zero.1 (by omega : c' * v = 0) with h | h <;> omega

/-- The heart of NH (Black, Halevi, Krawczyk, Krovetz, Rogaway, 1999). Here `c` and `c'` are the first factors, which
differ, and `m`, `m'` the second data words. At most one key word `k` gives any difference of the products. -/
theorem nh_key_unique {c c' m m' k l : ℕ} (hc : c < N) (hc' : c' < N) (hm : m < N) (hm' : m' < N) (hk : k < N)
    (hl : l < N) (hcc : c ≠ c')
    (h : ((c * ((m + k) % N) : ℕ) : ZMod (N * N)) - ((c' * ((m' + k) % N) : ℕ) : ZMod (N * N)) =
      ((c * ((m + l) % N) : ℕ) : ZMod (N * N)) - ((c' * ((m' + l) % N) : ℕ) : ZMod (N * N))) : k = l := by
  by_contra hkl
  have hN : 0 < N := by omega
  -- The second factors, for both keys
  have red : ∀ a b : ℕ, a < N → b < N → (a + b) % N = a + b ∨ (a + b) % N + N = a + b := by
    intro a b ha hb
    rcases lt_or_ge (a + b) N with h | h
    · exact .inl (Nat.mod_eq_of_lt h)
    · right
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have r1 := red m k hm hk
  have r2 := red m l hm hl
  have r3 := red m' k hm' hk
  have r4 := red m' l hm' hl
  have b1 := Nat.mod_lt (m + k) hN
  have b2 := Nat.mod_lt (m + l) hN
  have b3 := Nat.mod_lt (m' + k) hN
  have b4 := Nat.mod_lt (m' + l) hN
  generalize (m + k) % N = p at *
  generalize (m + l) % N = q at *
  generalize (m' + k) % N = p' at *
  generalize (m' + l) % N = q' at *
  have hd : ((N * N : ℕ) : ℤ) ∣ (c : ℤ) * ((p : ℤ) - q) - (c' : ℤ) * ((p' : ℤ) - q') := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢
    linear_combination h
  have hpq : (p : ℤ) - q ≠ 0 := by omega
  have key : (p' : ℤ) - q' = p - q ∨ (0 < (p : ℤ) - q ∧ (p' : ℤ) - q' = p - q - N) ∨
      ((p : ℤ) - q < 0 ∧ (p' : ℤ) - q' = p - q + N) := by omega
  have c0 : (0 : ℤ) ≤ c := by positivity
  have c0' : (0 : ℤ) ≤ c' := by positivity
  have cN : (c : ℤ) < N := by exact_mod_cast hc
  have cN' : (c' : ℤ) < N := by exact_mod_cast hc'
  have hu : (p : ℤ) - q < N := by omega
  have hv : -(N : ℤ) < (p : ℤ) - q := by omega
  generalize (p : ℤ) - q = u at *
  push_cast at hd
  rcases key with e | ⟨s, e⟩ | ⟨s, e⟩ <;> rw [e] at hd
  · have hb : |((c : ℤ) - c') * u| < (N : ℤ) * N := by
      rw [abs_mul]
      exact mul_lt_mul'' (abs_lt.2 ⟨by omega, by omega⟩) (abs_lt.2 ⟨by omega, by omega⟩) (abs_nonneg _) (abs_nonneg _)
    have h0 := Int.eq_zero_of_abs_lt_dvd (by rwa [← sub_mul] at hd) hb
    rcases mul_eq_zero.1 h0 with h0 | h0 <;> omega
  · have h0 := bounded c0 c0' cN cN' s (by omega : 0 < (N : ℤ) - u) (by omega : u + (N - u) = N)
      (by convert hd using 1; ring)
    omega
  · have h0 := bounded c0 c0' cN cN' (by omega : 0 < -u) (by omega : 0 < (N : ℤ) + u) (by omega : -u + (N + u) = N)
      (by rw [← dvd_neg]; convert hd using 1; ring)
    omega

end Pairhash

import Mathlib

/-!
# Step 4: the finish is strongly universal

Words have `w` bits and accumulators `2 * w`. With `N = 2 ^ w`, numbers modulo `N * N` are the accumulators.
-/

namespace Pairhash

section Top

variable {N : ℕ}

/-- The high half of an accumulator. -/
def top (v : ZMod (N * N)) : ZMod N := ((v.val / N : ℕ) : ZMod N)

theorem top_natCast (n : ℕ) : top ((n : ℕ) : ZMod (N * N)) = ((n / N : ℕ) : ZMod N) := by
  unfold top
  rw [ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

/-- Adding `2 ^ w` adds one to the high half. -/
theorem top_add [NeZero N] (v : ZMod (N * N)) : top (v + (N : ZMod (N * N))) = top v + 1 := by
  have h : v + (N : ZMod (N * N)) = ((v.val + N : ℕ) : ZMod (N * N)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
  rw [h, top_natCast, Nat.add_div_right _ (Nat.pos_of_neZero N)]
  simp [top]

end Top

/-- A difference of two different words divides `2 ^ w` modulo `2 ^ (2 * w)`. -/
theorem exists_mul_sub_eq {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hne : x ≠ y) :
    ∃ t : ZMod (2 ^ w * 2 ^ w), t * ((y : ZMod (2 ^ w * 2 ^ w)) - x) = ((2 ^ w : ℕ) : ZMod (2 ^ w * 2 ^ w)) := by
  set d : ℤ := (y : ℤ) - x with hd
  have hd0 : d ≠ 0 := by omega
  have hdvd : Int.gcd d ((2 ^ w * 2 ^ w : ℕ) : ℤ) ∣ 2 ^ (w + w) := by
    have := Int.gcd_dvd_right d ((2 ^ w * 2 ^ w : ℕ) : ℤ)
    rw [pow_add]
    exact_mod_cast this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hjw : j ≤ w := by
    have h1 : (Int.gcd d ((2 ^ w * 2 ^ w : ℕ) : ℤ)) ∣ d.natAbs := Int.gcd_dvd_natAbs_left _ _
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hd0) h1
    rw [hj] at h2
    have h3 : d.natAbs < 2 ^ w := by omega
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h2 h3)).le
  have hb := Int.gcd_eq_gcd_ab d ((2 ^ w * 2 ^ w : ℕ) : ℤ)
  rw [hj] at hb
  refine ⟨((Int.gcdA d ((2 ^ w * 2 ^ w : ℕ) : ℤ) : ℤ) : ZMod _) * ((2 ^ (w - j) : ℕ) : ZMod _), ?_⟩
  have hc := congrArg (fun z : ℤ => (z : ZMod (2 ^ w * 2 ^ w))) hb
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
  have hdz : (d : ZMod (2 ^ w * 2 ^ w)) = (y : ZMod (2 ^ w * 2 ^ w)) - x := by
    rw [hd]; push_cast; ring
  rw [← hdz]
  calc _ = ((d : ZMod (2 ^ w * 2 ^ w)) * ((Int.gcdA d ((2 ^ w * 2 ^ w : ℕ) : ℤ) : ℤ) : ZMod _)) *
        ((2 ^ (w - j) : ℕ) : ZMod _) := by ring
    _ = _ := by
      have hp : 2 ^ j * 2 ^ (w - j) = 2 ^ w := by rw [← pow_add, Nat.add_sub_cancel' hjw]
      rw [← hc, ← Nat.cast_mul, hp]

section Finish

variable (w : ℕ)

/-- Numbers of `2 * w` bits. -/
abbrev Acc := ZMod (2 ^ w * 2 ^ w)

/-- The finishing keys `A0`, `A1`, `B`. -/
abbrev FinishKey := Acc w × Acc w × Acc w

variable {w}

/-- The finish, for an accumulator with halves `x` and `y`. -/
def finish (k : FinishKey w) (x y : ℕ) : ZMod (2 ^ w) := top ((k.1 + x) * (k.2.1 + y) + k.2.2)

/-- How many keys give the hashes `a` and `b`. -/
def count (x y x' y' : ℕ) (a b : ZMod (2 ^ w)) : ℕ :=
  (Finset.univ.filter fun k : FinishKey w => finish k x y = a ∧ finish k x' y' = b).card

theorem mem_keys (p : FinishKey w → Prop) [DecidablePred p] (k : FinishKey w) :
    k ∈ Finset.univ.filter p ↔ p k := by simp

theorem count_shift_both (x y x' y' : ℕ) (a b : ZMod (2 ^ w)) :
    count x y x' y' a b = count x y x' y' (a + 1) (b + 1) := by
  let e : FinishKey w ≃ FinishKey w :=
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight ((2 ^ w : ℕ) : Acc w)))
  refine Finset.card_equiv e fun k => (mem_keys _ _).trans (Iff.trans ?_ (mem_keys _ _).symm)
  simp only [finish, e, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, Equiv.coe_addRight, ← add_assoc, top_add, add_left_inj]

theorem count_shift_right {x y x' y' : ℕ} (hy : y < 2 ^ w) (hy' : y' < 2 ^ w) (h : y ≠ y')
    (a b : ZMod (2 ^ w)) : count x y x' y' a b = count x y x' y' a (b + 1) := by
  obtain ⟨t, ht⟩ := exists_mul_sub_eq hy hy' h
  let e : FinishKey w ≃ FinishKey w :=
    { toFun := fun k => (k.1 + t, k.2.1, k.2.2 - t * (k.2.1 + y))
      invFun := fun k => (k.1 - t, k.2.1, k.2.2 + t * (k.2.1 + y))
      left_inv := fun k => by ext <;> simp
      right_inv := fun k => by ext <;> simp }
  refine Finset.card_equiv e fun k => (mem_keys _ _).trans (Iff.trans ?_ (mem_keys _ _).symm)
  have h1 : (k.1 + t + x) * (k.2.1 + y) + (k.2.2 - t * (k.2.1 + y)) = (k.1 + x) * (k.2.1 + y) + k.2.2 := by ring
  have h2 : (k.1 + t + x') * (k.2.1 + y') + (k.2.2 - t * (k.2.1 + y)) =
      (k.1 + x') * (k.2.1 + y') + k.2.2 + ((2 ^ w : ℕ) : Acc w) := by rw [← ht]; ring
  simp only [finish, e, Equiv.coe_fn_mk, h1, h2, top_add,
    add_left_inj]

theorem count_swap (x y x' y' : ℕ) (a b : ZMod (2 ^ w)) : count x y x' y' a b = count y x y' x' a b := by
  let e : FinishKey w ≃ FinishKey w :=
    { toFun := fun k => (k.2.1, k.1, k.2.2)
      invFun := fun k => (k.2.1, k.1, k.2.2)
      left_inv := fun k => rfl
      right_inv := fun k => rfl }
  refine Finset.card_equiv e fun k => (mem_keys _ _).trans (Iff.trans ?_ (mem_keys _ _).symm)
  simp only [finish, e, Equiv.coe_fn_mk,
    mul_comm (k.1 + _) (k.2.1 + _)]

/-- **The finish is strongly universal**: for two different accumulators, every pair of hashes comes from equally
many keys. -/
theorem finish_stronglyUniversal {x y x' y' : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hx' : x' < 2 ^ w)
    (hy' : y' < 2 ^ w) (h : (x, y) ≠ (x', y')) (a b : ZMod (2 ^ w)) :
    2 ^ w * 2 ^ w * count x y x' y' a b = Fintype.card (FinishKey w) := by
  have right : ∀ a b : ZMod (2 ^ w), count x y x' y' a b = count x y x' y' a (b + 1) := by
    intro a b
    by_cases hyy : y = y'
    · have hxx : x ≠ x' := fun hxx => h (by rw [hxx, hyy])
      rw [count_swap, count_swap x y]
      exact count_shift_right hx hx' hxx a b
    · exact count_shift_right hy hy' hyy a b
  have const : ∀ (f : ZMod (2 ^ w) → ℕ), (∀ a, f a = f (a + 1)) → ∀ a, f a = f 0 := by
    intro f hf a
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hf, ih]
  have left : ∀ a b : ZMod (2 ^ w), count x y x' y' a b = count x y x' y' (a + 1) b := by
    intro a b
    rw [count_shift_both, const (count x y x' y' (a + 1)) (right _), ← const _ (right (a + 1)) b]
  have all : ∀ a' b' : ZMod (2 ^ w), count x y x' y' a' b' = count x y x' y' a b := by
    intro a' b'
    rw [const _ (right a') b', const (fun a => count x y x' y' a 0) (fun a => left a 0) a',
      const _ (right a) b, const (fun a => count x y x' y' a 0) (fun a => left a 0) a]
  have total := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (FinishKey w)))
    (t := (Finset.univ : Finset (ZMod (2 ^ w) × ZMod (2 ^ w))))
    (f := fun k => (finish k x y, finish k x' y')) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have each : ∀ p : ZMod (2 ^ w) × ZMod (2 ^ w),
      (Finset.univ.filter fun k : FinishKey w => (finish k x y, finish k x' y') = p).card =
        count x y x' y' a b := by
    rintro ⟨a', b'⟩
    rw [← all a' b']
    simp only [count, Prod.mk.injEq]
  rw [Finset.card_univ] at total
  rw [total, Finset.sum_congr rfl fun p _ => each p, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, smul_eq_mul]

end Finish

end Pairhash

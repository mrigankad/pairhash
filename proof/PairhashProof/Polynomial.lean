import Mathlib

/-!
# Steps 1 and 3: the polynomial

The chain is evaluated modulo `p = 2 ^ 127 - 1`, but its value is then added to something modulo `2 ^ 128`.
-/

namespace Pairhash

open Polynomial

/-- The prime -/
def P127 : ℕ := 2 ^ 127 - 1

instance : Fact P127.Prime := ⟨by
  have h : (mersenne 127).Prime := lucas_lehmer_sufficiency _ (by norm_num) (by norm_num)
  exact h⟩

/-- `extend`, once for every coefficient: `c` becomes `(c + a) * r`. Starts from one. -/
def chain (cs : List ℕ) (r : ZMod P127) : ZMod P127 := cs.foldl (fun c (a : ℕ) => (c + a) * r) 1

/-- The same as a polynomial in `r` -/
noncomputable def chainPoly (cs : List ℕ) : (ZMod P127)[X] :=
  cs.foldl (fun c (a : ℕ) => (c + C (a : ZMod P127)) * X) 1

theorem eval_chainPoly (cs : List ℕ) (r : ZMod P127) : (chainPoly cs).eval r = chain cs r := by
  induction cs using List.reverseRecOn with
  | nil => simp [chainPoly, chain]
  | append_singleton cs a ih =>
    simp only [chainPoly, chain, List.foldl_append, List.foldl_cons, List.foldl_nil, eval_mul, eval_add, eval_C,
      eval_X] at ih ⊢
    rw [ih]

theorem chainPoly_append (cs : List ℕ) (a : ℕ) :
    chainPoly (cs ++ [a]) = (chainPoly cs + C (a : ZMod P127)) * X := by
  simp [chainPoly]

theorem natDegree_chainPoly (cs : List ℕ) : (chainPoly cs).natDegree ≤ cs.length := by
  induction cs using List.reverseRecOn with
  | nil => simp [chainPoly]
  | append_singleton cs a ih =>
    rw [chainPoly_append, List.length_append, List.length_singleton]
    refine (natDegree_mul_le).trans (add_le_add ((natDegree_add_le _ _).trans ?_) natDegree_X_le)
    simpa using ih

/-- Different coefficients, also different numbers of them, give polynomials whose difference is not a constant. (The
first coefficient of all is the one at the start. It must not be cancelled by one that is `-1` modulo `p`, hence the
bound.) -/
theorem chainPoly_sub_ne_C {cs ds : List ℕ} (hc : ∀ a ∈ cs, a < P127 - 1) (hd : ∀ a ∈ ds, a < P127 - 1)
    (h : cs ≠ ds) (c : ZMod P127) : chainPoly cs - chainPoly ds ≠ C c := by
  -- The constant terms
  have coeff0 : ∀ (cs : List ℕ) (a : ℕ), (chainPoly (cs ++ [a])).coeff 0 = 0 := by
    intro cs a; rw [chainPoly_append]; simp
  -- Not a constant if there is a coefficient
  have nonconst : ∀ cs : List ℕ, (∀ a ∈ cs, a < P127 - 1) → cs ≠ [] → ∀ c, chainPoly cs ≠ C c := by
    intro cs
    induction cs using List.reverseRecOn with
    | nil => intro _ h; exact absurd rfl h
    | append_singleton cs a ih =>
      intro hlt _ c e
      have hz : c = 0 := by simpa [coeff0] using (congrArg (fun p => p.coeff 0) e).symm
      rw [chainPoly_append, hz, C_0, mul_eq_zero, or_iff_left X_ne_zero] at e
      have e' : chainPoly cs = C (-(a : ZMod P127)) := by rw [C_neg]; exact eq_neg_of_add_eq_zero_left e
      by_cases hnil : cs = []
      · subst hnil
        have h1 : (1 : ZMod P127) = -(a : ZMod P127) := by
          have : (C 1 : (ZMod P127)[X]) = C (-(a : ZMod P127)) := by simpa [chainPoly] using e'
          exact C_injective this
        have h2 : ((a + 1 : ℕ) : ZMod P127) = 0 := by push_cast; rw [h1]; ring
        rw [ZMod.natCast_eq_zero_iff] at h2
        have h3 := Nat.le_of_dvd (Nat.succ_pos a) h2
        have h4 := hlt a (by simp)
        omega
      · exact ih (fun b hb => hlt b (by simp [hb])) hnil _ e'
  induction cs using List.reverseRecOn generalizing ds c with
  | nil =>
    intro e
    refine nonconst ds hd (Ne.symm h) (1 - c) ?_
    have : chainPoly ds = 1 - C c := by rw [← e]; simp [chainPoly]
    rw [this, C_sub, C_1]
  | append_singleton cs a ih =>
    rcases List.eq_nil_or_concat ds with rfl | ⟨ds, b, rfl⟩
    · intro e
      refine nonconst _ hc (by simp) (c + 1) ?_
      rw [C_add, C_1, ← e]; simp [chainPoly]
    · rw [List.concat_eq_append] at *
      intro e
      have hz : c = 0 := by simpa [coeff0] using (congrArg (fun p => p.coeff 0) e).symm
      rw [chainPoly_append, chainPoly_append, hz, C_0, ← sub_mul, mul_eq_zero, or_iff_left X_ne_zero] at e
      have e' : chainPoly cs - chainPoly ds = C ((b : ZMod P127) - a) := by
        rw [C_sub]; linear_combination e
      by_cases hcd : cs = ds
      · subst hcd
        have hab : (b : ZMod P127) = a := by
          have : (C ((b : ZMod P127) - a)) = 0 := by rw [← e', sub_self]
          exact sub_eq_zero.1 (C_eq_zero.1 this)
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at hab
        · exact h (by rw [hab])
        · have := hc a (by simp); omega
        · have := hd b (by simp); omega
      · exact ih (fun x hx => hc x (by simp [hx])) (fun x hx => hd x (by simp [hx])) hcd _ e'

/-- Both values are below the prime, so one difference modulo `2 ^ 128` fits only one modulo the prime. -/
theorem sub_eq_of_val_sub_eq {a b c d : ZMod P127}
    (h : ((a.val : ℕ) : ZMod (2 ^ 64 * 2 ^ 64)) - b.val = ((c.val : ℕ) : ZMod (2 ^ 64 * 2 ^ 64)) - d.val) :
    a - b = c - d := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hc := ZMod.val_lt c
  have hd := ZMod.val_lt d
  have hdvd : ((2 ^ 64 * 2 ^ 64 : ℕ) : ℤ) ∣ ((a.val : ℤ) - b.val) - ((c.val : ℤ) - d.val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at h ⊢
    linear_combination h
  have hz : ((a.val : ℤ) - b.val) - ((c.val : ℤ) - d.val) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ?_)
    unfold P127 at *
    push_cast
    constructor <;> omega
  have := congrArg (fun z : ℤ => (z : ZMod P127)) hz
  push_cast at this
  simp only [ZMod.natCast_zmod_val] at this
  linear_combination this

/-- **The polynomial**: two chains of at most `d` coefficients, with anything added modulo `2 ^ 128`, agree at no more
than `d` points. -/
theorem chain_collisions {cs ds : List ℕ} (hc : ∀ a ∈ cs, a < 2 ^ 64) (hd : ∀ a ∈ ds, a < 2 ^ 64) (h : cs ≠ ds)
    (s t : ZMod (2 ^ 64 * 2 ^ 64)) :
    (Finset.univ.filter fun r : ZMod P127 => ((chain cs r).val : ZMod (2 ^ 64 * 2 ^ 64)) + s =
      ((chain ds r).val : ZMod (2 ^ 64 * 2 ^ 64)) + t).card ≤ max cs.length ds.length := by
  classical
  set S := Finset.univ.filter fun r : ZMod P127 => ((chain cs r).val : ZMod (2 ^ 64 * 2 ^ 64)) + s =
      ((chain ds r).val : ZMod (2 ^ 64 * 2 ^ 64)) + t
  rcases S.eq_empty_or_nonempty with h0 | ⟨r0, hr0⟩
  · simp [h0]
  have big : (2 : ℕ) ^ 64 ≤ P127 - 1 := by unfold P127; norm_num
  set q := chainPoly cs - chainPoly ds - C (chain cs r0 - chain ds r0) with hq
  have hne : q ≠ 0 := fun e => chainPoly_sub_ne_C (fun a ha => (hc a ha).trans_le big)
    (fun a ha => (hd a ha).trans_le big) h _ (sub_eq_zero.1 e)
  have hsub : S ⊆ q.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, hq]
    simp only [eval_sub, eval_C, eval_chainPoly]
    have e1 := (Finset.mem_filter.1 hr).2
    have e2 := (Finset.mem_filter.1 hr0).2
    rw [sub_eq_zero]
    exact sub_eq_of_val_sub_eq (by linear_combination e1 - e2)
  calc S.card ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
    _ ≤ q.natDegree := card_roots' _
    _ ≤ max cs.length ds.length := by
      rw [hq]
      rw [natDegree_sub_C]
      exact (natDegree_sub_le _ _).trans (max_le_max (natDegree_chainPoly cs) (natDegree_chainPoly ds))

end Pairhash

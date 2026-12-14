import PairhashProof.Model

/-!
# Probability, by counting keys
-/

namespace Pairhash

open Classical in
/-- The part of all `ω` for which `E` is true -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℚ :=
  (∑ ω, if E ω then (1 : ℚ) else 0) / Fintype.card Ω

variable {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']

theorem Pr_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : Pr E ≤ Pr F := by
  classical
  unfold Pr
  gcongr with ω _
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · rw [ite_eq_right hE]; split_ifs <;> norm_num

theorem Pr_or (E F : Ω → Prop) : Pr (fun ω => E ω ∨ F ω) ≤ Pr E + Pr F := by
  classical
  unfold Pr
  rw [← add_div, ← Finset.sum_add_distrib]
  gcongr with ω _
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

theorem Pr_nonneg (E : Ω → Prop) : 0 ≤ Pr E := by
  classical
  unfold Pr
  exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)

theorem Pr_le_iff [Nonempty Ω] {E : Ω → Prop} {ε : ℚ} [DecidablePred E] :
    Pr E ≤ ε ↔ ((Finset.univ.filter E).card : ℚ) ≤ ε * Fintype.card Ω := by
  unfold Pr
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos), Finset.card_filter]
  push_cast
  constructor <;> intro h <;> convert h using 3

/-- If it holds whatever the second part is, it holds. -/
theorem Pr_fst [Nonempty Ω] [Nonempty Ω'] {E : Ω × Ω' → Prop} {ε : ℚ} (h : ∀ b, Pr (fun a => E (a, b)) ≤ ε) :
    Pr E ≤ ε := by
  classical
  unfold Pr at *
  have p1 : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have p2 : (0 : ℚ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos p1 p2), Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _b : Ω', ε * Fintype.card Ω := Finset.sum_le_sum fun b _ => (div_le_iff₀ p1).1 (h b)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem Pr_snd [Nonempty Ω] [Nonempty Ω'] {E : Ω × Ω' → Prop} {ε : ℚ} (h : ∀ a, Pr (fun b => E (a, b)) ≤ ε) :
    Pr E ≤ ε := by
  classical
  unfold Pr at *
  have p1 : (0 : ℚ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have p2 : (0 : ℚ) < Fintype.card Ω' := by exact_mod_cast Fintype.card_pos
  rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (mul_pos p1 p2), Fintype.sum_prod_type]
  calc _ ≤ ∑ _a : Ω, ε * Fintype.card Ω' := Finset.sum_le_sum fun a _ => (div_le_iff₀ p2).1 (h a)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

instance : NeZero N := ⟨by unfold N; norm_num⟩

/-- The same keys, except perhaps for word `q` -/
def AgreeOff (q : ℕ) (K K' : Keys) : Prop := ∀ i, i ≠ q → key K i = key K' i

/-- `E` leaves at most one value for key word `q`, whatever the others are. -/
def Pins (q : ℕ) (E : Keys → Prop) : Prop := ∀ K K', AgreeOff q K K' → E K → E K' → key K q = key K' q

/-- Such a thing happens for one key in `2 ^ 64`. -/
theorem Pr_pins {q : ℕ} (hq : q < 128) {E : Keys → Prop} (h : Pins q E) : Pr E ≤ 1 / N := by
  classical
  unfold Pr
  let e := Equiv.funSplitAt (⟨q, hq⟩ : Fin 128) (Fin N)
  have p0 : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have p1 : (0 : ℚ) < Fintype.card ({j : Fin 128 // j ≠ ⟨q, hq⟩} → Fin N) := by exact_mod_cast Fintype.card_pos
  rw [← e.symm.sum_comp, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    div_le_div_iff₀ (mul_pos p0 p1) p0, Fintype.sum_prod_type_right]
  have inner : ∀ rest, (∑ v, if E (e.symm (v, rest)) then (1 : ℚ) else 0) ≤ 1 := by
    intro rest
    rw [← Finset.natCast_card_filter, ← Nat.cast_one, Nat.cast_le]
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    have ea := (Finset.mem_filter.1 ha).2
    have eb := (Finset.mem_filter.1 hb).2
    have := h _ _ ?_ ea eb
    · simpa [key, hq, e, Equiv.funSplitAt, Equiv.piSplitAt, Fin.ext_iff] using this
    · intro i hi
      unfold key
      split_ifs with h128
      · have : (⟨i, h128⟩ : Fin 128) ≠ ⟨q, hq⟩ := by simpa [Fin.ext_iff] using hi
        simp [e, Equiv.funSplitAt, Equiv.piSplitAt, this]
      · rfl
  have := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => inner rest
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  nlinarith

theorem key_lt (K : Keys) (i : ℕ) : key K i < N := by
  unfold key
  split_ifs
  · exact Fin.is_lt _
  · exact Nat.pos_of_neZero N

end Pairhash

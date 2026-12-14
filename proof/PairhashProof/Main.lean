import PairhashProof.Calls

/-!
# The limit on collisions
-/

-- This linter runs out of stack on numbers like `2 ^ 126`.
set_option linter.constructorNameAsVariable false

namespace Pairhash

/-! ## The polynomial -/

theorem halves_lt {S : List A} : ∀ a ∈ S.flatMap halves, a < 2 ^ 64 := by
  intro a ha
  obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 ha
  simp only [halves, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact Nat.mod_lt _ N_pos
  · exact val_div_lt s

theorem flatMap_halves_inj : ∀ {S T : List A}, S.flatMap halves = T.flatMap halves → S = T
  | [], [], _ => rfl
  | [], t :: T, h => by simp [halves] at h
  | s :: S, [], h => by simp [halves] at h
  | s :: S, t :: T, h => by
    simp only [List.flatMap_cons, halves, List.cons_append, List.nil_append, List.cons.injEq] at h
    rw [halves_inj h.1 h.2.1, flatMap_halves_inj h.2.2]

theorem flatMap_halves_length (S : List A) : (S.flatMap halves).length = 2 * S.length := by
  induction S with
  | nil => rfl
  | cons s S ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp [halves]; omega

/-- Different sums give the same accumulator for few points. -/
theorem combine_collisions {S T : List A} (hS : S ≠ []) (hT : T ≠ []) (h : S ≠ T) {m : ℕ} (hm : S.length ≤ m + 1)
    (hm' : T.length ≤ m + 1) : Pr (fun r => combine r S = combine r T) ≤ 2 * m / 2 ^ 126 := by
  classical
  have card : (Fintype.card (Fin (2 ^ 126)) : ℚ) = 2 ^ 126 := by rw [Fintype.card_fin]; push_cast; rfl
  rw [Pr_le_iff, card, div_mul_cancel₀ _ (by positivity)]
  by_cases hd : S.dropLast = T.dropLast
  · -- The same polynomials, so the last sums differ.
    have : (Finset.univ.filter fun r => combine r S = combine r T) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun r _ e => h ?_
      unfold combine at e
      rw [hd] at e
      have e := add_left_cancel e
      rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hS,
        List.getLast?_eq_some_getLast hT, Option.getD_some, Option.getD_some] at e
      rw [← List.dropLast_append_getLast hS, ← List.dropLast_append_getLast hT, hd, e]
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hc : (Finset.univ.filter fun r : ZMod P127 =>
        ((chain (S.dropLast.flatMap halves) r).val : A) + S.getLastD 0 =
          ((chain (T.dropLast.flatMap halves) r).val : A) + T.getLastD 0).card ≤
        max (S.dropLast.flatMap halves).length (T.dropLast.flatMap halves).length :=
      chain_collisions (halves_lt (S := S.dropLast)) (halves_lt (S := T.dropLast))
        (fun e => hd (flatMap_halves_inj e)) (S.getLastD 0) (T.getLastD 0)
    rw [flatMap_halves_length, flatMap_halves_length, List.length_dropLast, List.length_dropLast] at hc
    have inj : (Finset.univ.filter fun r : Fin (2 ^ 126) => combine r S = combine r T).card ≤
        (Finset.univ.filter fun r : ZMod P127 =>
          ((chain (S.dropLast.flatMap halves) r).val : A) + S.getLastD 0 =
          ((chain (T.dropLast.flatMap halves) r).val : A) + T.getLastD 0).card := by
      refine Finset.card_le_card_of_injOn (fun r => ((r.val : ℕ) : ZMod P127)) ?_ ?_
      · intro r hr
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2⟩)
      · intro a _ b _ e
        have big : 2 ^ 126 < P127 := by unfold P127; norm_num
        have e' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
        rw [Nat.mod_eq_of_lt (a.2.trans big), Nat.mod_eq_of_lt (b.2.trans big)] at e'
        exact Fin.ext e'
    have : (Finset.univ.filter fun r : Fin (2 ^ 126) => combine r S = combine r T).card ≤ 2 * m :=
      inj.trans (hc.trans (by omega))
    calc _ ≤ ((2 * m : ℕ) : ℚ) := Nat.cast_le.2 this
      _ = _ := by rw [Nat.cast_mul, Nat.cast_ofNat]

/-! ## The digest -/

theorem map_at16_words {d : List ℕ} (h : Bytes d) (part : List ℕ) : Words (part.map (at16 d)) := by
  intro p hp
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
  exact at16_lt h i

/-- Two different long inputs of one length have the same digest with a probability of at most this. -/
theorem digest_collisions {d e : List ℕ} (hd : Bytes d) (he : Bytes e) (hl : d.length = e.length)
    (h64 : 64 < d.length) (hne : d ≠ e) {n : ℕ} (hn : d.length ≤ n) :
    Pr (fun k : Keys × Fin (2 ^ 126) => digest k.1 k.2 d = digest k.1 k.2 e) ≤ 1 / N + 2 * (n / 1024 : ℕ) / 2 ^ 126 := by
  obtain ⟨part, hp, hpne⟩ := offsets_inj hd he hl h64 hne
  have len := offsets_length (by omega) part hp
  obtain ⟨q, -, q2, pin⟩ := nh_pins (map_at16_words hd part) (map_at16_words he part) (by simp) hpne 0
    (by simpa using len)
  have hsum : Pins q fun L => digestSums L d = digestSums L e := by
    intro K K' ha h h'
    unfold digestSums at h h'
    rw [← hl] at h h'
    have h1 := List.map_inj_left.1 h part hp
    have h2 := List.map_inj_left.1 h' part hp
    exact pin K K' ha (by rw [h1, h2, sub_self, sub_self])
  have hq : q < 128 := by simp only [List.length_map, zero_add] at q2; omega
  calc _ ≤ Pr (fun k : Keys × Fin (2 ^ 126) => digestSums k.1 d = digestSums k.1 e ∨
        (digestSums k.1 d ≠ digestSums k.1 e ∧ digest k.1 k.2 d = digest k.1 k.2 e)) :=
        Pr_mono fun k h => by tauto
    _ ≤ _ := Pr_or _ _
    _ ≤ _ := by
      refine add_le_add (Pr_fst fun _ => Pr_pins hq hsum) (Pr_snd fun L => ?_)
      by_cases hs : digestSums L d = digestSums L e
      · refine (Pr_mono (F := fun _ => False) fun _ h => h.1 hs).trans ?_
        simp only [Pr, ite_false, Finset.sum_const_zero, zero_div]
        positivity
      · refine (Pr_mono fun _ h => h.2).trans (combine_collisions ?_ ?_ hs ?_ ?_)
        · simp [digestSums, offsets]
        · simp [digestSums, offsets]
        · simp only [digestSums, offsets, List.length_map, List.length_append, List.length_range,
            List.length_singleton, blocks]
          omega
        · simp only [digestSums, offsets, List.length_map, List.length_append, List.length_range,
            List.length_singleton, blocks]
          omega

/-! ## The sums -/

/-- The digest of two calls collides, or one key word is pinned. -/
theorem comparable_pins {cs ds : List Call} (h : Comparable cs ds) (hc : ∀ c ∈ cs, c.Valid) (hd : ∀ c ∈ ds, c.Valid)
    {n : ℕ} (hn : ∀ d, Call.bytes d ∈ cs → d.length ≤ n) :
    ∃ Bad : (List ℕ → A) → Prop,
      Pr (fun k : Keys × Fin (2 ^ 126) => Bad (digest k.1 k.2)) ≤ 1 / N + 2 * (n / 1024 : ℕ) / 2 ^ 126 ∧
      ∀ D, ¬Bad D → ∃ q < 128, Pins q fun K => sums K D 0 0 cs = sums K D 0 0 ds := by
  have pos : (0 : ℚ) ≤ 1 / N + 2 * (n / 1024 : ℕ) / 2 ^ 126 := by positivity
  have never : Pr (fun _ : Keys × Fin (2 ^ 126) => False) ≤ 1 / N + 2 * (n / 1024 : ℕ) / 2 ^ 126 := by
    simpa only [Pr, ite_false, Finset.sum_const_zero, zero_div] using pos
  have ints : ∀ cs xs : List Call, xs ≠ [] → (∀ c ∈ xs, ∃ x, c = .int x) → (∀ c ∈ xs, c.Valid) →
      ∀ D, ∃ q < 128, Pins q fun K => sums K D 0 0 cs = sums K D 0 0 (cs ++ xs) := by
    intro cs xs h0 h1 h2 D
    have h3 : ∀ c ∈ xs, ∃ x, c = .int x ∧ x < N := by
      intro c hc
      obtain ⟨x, rfl⟩ := h1 c hc
      exact ⟨x, rfl, h2 _ hc⟩
    obtain ⟨q, q1, q2⟩ := prefix_pins (D := D) (cs := []) (ds := xs)
      (fun u hu t => ints_pin (t := t) xs h3 0 (.inr h0) hu) cs 0 (by norm_num) (fun _ => 0)
    rw [List.append_nil] at q2
    exact ⟨q, q1, q2⟩
  cases h with
  | longer cs h0 h1 =>
    exact ⟨fun _ => False, never, fun D _ => ints _ _ h0 h1 (fun c hc => hd c (by simp [hc])) D⟩
  | shorter cs h0 h1 =>
    refine ⟨fun _ => False, never, fun D _ => ?_⟩
    obtain ⟨q, q1, q2⟩ := ints _ _ h0 h1 (fun c hd => hc c (by simp [hd])) D
    exact ⟨q, q1, fun K K' ha e e' => q2 K K' ha e.symm e'.symm⟩
  | @value before c c' after after' hk hne =>
    have v : c.Valid := hc c (by simp)
    have v' : c'.Valid := hd c' (by simp)
    refine ⟨fun D => DigestsCollide D c c', ?_, fun D hD => ?_⟩
    · cases c <;> cases c' <;> simp only [SameKind] at hk <;> simp only [DigestsCollide]
      · exact never
      · exact never
      · rename_i d e
        by_cases hx : d ≠ e ∧ d.length = e.length ∧ 64 < d.length
        · exact (Pr_mono fun k h => h.2.2.2).trans
            (digest_collisions v.2 v'.2 hx.2.1 hx.2.2 hx.1 (hn d (by simp)))
        · exact (Pr_mono fun k h => hx ⟨h.1, h.2.1, h.2.2.1⟩).trans never
    · obtain ⟨q, q1, q2⟩ := prefix_pins (value_pins after after' hk v v' hne hD) before 0 (by norm_num) (fun _ => 0)
      exact ⟨q, q1, q2⟩

/-- Key words that a sequence needs -/
def words (cs : List Call) : ℕ := (cs.map Call.need).sum

/-- A new block begins only when at least 120 words of the last one are gone. -/
theorem sums_length (K : Keys) (D : List ℕ → A) (cs : List Call) : ∀ u t,
    120 * (sums K D u t cs).length ≤ 120 + u + words cs := by
  induction cs with
  | nil => intro u t; rw [sums, List.length_singleton]; omega
  | cons c cs ih =>
    intro u t
    have := need_le c
    simp only [sums, words, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs
    · have := ih c.need (term K D 0 c)
      rw [List.length_cons]
      omega
    · have := ih (u + c.need) (t + term K D u c)
      omega

/-! ## The finish -/

theorem rot32_lt {x : ℕ} (h : x < 2 ^ 64) : rot32 x < 2 ^ 64 := by unfold rot32; omega

theorem close_uniform {a b : A} (h : a ≠ b) (R : Finset (ZMod N × ZMod N)) :
    Pr (fun k : A × A × A => (close k a, close k b) ∈ R) ≤ R.card / N ^ 2 := by
  classical
  have la : a.val % N < 2 ^ 64 := Nat.mod_lt _ N_pos
  have lb : b.val % N < 2 ^ 64 := Nat.mod_lt _ N_pos
  have ha : a.val / N < 2 ^ 64 := val_div_lt a
  have hb : b.val / N < 2 ^ 64 := val_div_lt b
  have ne : (a.val % N, a.val / N ^^^ rot32 (a.val % N)) ≠ (b.val % N, b.val / N ^^^ rot32 (b.val % N)) := by
    intro e
    rw [Prod.mk.injEq] at e
    have e2 := e.2
    rw [e.1] at e2
    exact h (halves_inj e.1 (Nat.xor_left_injective e2))
  have one : ∀ p : ZMod N × ZMod N, (N : ℚ) ^ 2 *
      (Finset.univ.filter fun k : A × A × A => close k a = p.1 ∧ close k b = p.2).card = Fintype.card (A × A × A) := by
    intro p
    have := finish_stronglyUniversal (w := 64) la (Nat.xor_lt_two_pow ha (rot32_lt la)) lb
      (Nat.xor_lt_two_pow hb (rot32_lt lb)) ne p.1 p.2
    have this : N * N * (Finset.univ.filter fun k : A × A × A => close k a = p.1 ∧ close k b = p.2).card =
      Fintype.card (A × A × A) := this
    rw [pow_two]
    exact_mod_cast this
  have Npos : (0 : ℚ) < N := by exact_mod_cast N_pos
  rw [Pr_le_iff]
  have split : (Finset.univ.filter fun k : A × A × A => (close k a, close k b) ∈ R).card =
      ∑ p ∈ R, (Finset.univ.filter fun k : A × A × A => close k a = p.1 ∧ close k b = p.2).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k => (close k a, close k b)) (t := R)]
    · refine Finset.sum_congr rfl fun p hp => congrArg _ ?_
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
      constructor
      · exact fun h => h.2
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1, h2⟩
        rw [h1, h2]
        exact hp
    · intro k hk
      rw [Finset.mem_coe, Finset.mem_filter] at hk
      rw [Finset.mem_coe]
      exact hk.2
  rw [split, Nat.cast_sum, div_mul_eq_mul_div, le_div_iff₀ (pow_pos Npos 2), Finset.sum_mul,
    Finset.sum_congr rfl fun p _ => (mul_comm _ _).trans (one p), Finset.sum_const, nsmul_eq_mul]

/-! ## Everything -/

/-- What the steps before the finish can lose, for sequences that need at most `w` key words and have no `write` of more
than `n` bytes -/
def loss (w n : ℕ) : ℚ := 2 / 2 ^ 64 + (2 * (w / 120 : ℕ) + 2 * (n / 1024 : ℕ)) / 2 ^ 126

theorem Pr_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    Pr (fun ω => E (e ω)) = Pr E := by
  classical
  unfold Pr
  rw [Fintype.card_congr e, e.sum_comp (fun ω => if E ω then (1 : ℚ) else 0)]

/-- **The main theorem.** Take two sequences of calls, chosen before the keys are drawn. For any set `R` of pairs of
hashes, the probability that their hashes are in it is what it would be for two independent random numbers, plus
`loss`. -/
theorem pairhash_bound {cs ds : List Call} (h : Comparable cs ds) (hc : ∀ c ∈ cs, c.Valid) (hd : ∀ c ∈ ds, c.Valid)
    {w n : ℕ} (hw : words cs ≤ w) (hw' : words ds ≤ w) (hn : ∀ d, Call.bytes d ∈ cs → d.length ≤ n)
    (R : Finset (ZMod N × ZMod N)) :
    Pr (fun k : Secret => (hash k cs, hash k ds) ∈ R) ≤ R.card / 2 ^ 128 + loss w n := by
  obtain ⟨Bad, hBad, hPin⟩ := comparable_pins h hc hd hn
  let E1 : Secret → Prop := fun k => Bad (digest k.1.2 k.2.1.2)
  let E2 : Secret → Prop := fun k => ¬Bad (digest k.1.2 k.2.1.2) ∧
    sums k.1.1 (digest k.1.2 k.2.1.2) 0 0 cs = sums k.1.1 (digest k.1.2 k.2.1.2) 0 0 ds
  let E3 : Secret → Prop := fun k =>
    sums k.1.1 (digest k.1.2 k.2.1.2) 0 0 cs ≠ sums k.1.1 (digest k.1.2 k.2.1.2) 0 0 ds ∧
    accumulate k.1.1 k.1.2 k.2.1.1 k.2.1.2 cs = accumulate k.1.1 k.1.2 k.2.1.1 k.2.1.2 ds
  let E4 : Secret → Prop := fun k =>
    accumulate k.1.1 k.1.2 k.2.1.1 k.2.1.2 cs ≠ accumulate k.1.1 k.1.2 k.2.1.1 k.2.1.2 ds ∧
    (hash k cs, hash k ds) ∈ R
  have p1 : Pr E1 ≤ 1 / N + 2 * (n / 1024 : ℕ) / 2 ^ 126 := by
    let e : Secret ≃ (Keys × Fin (2 ^ 126)) × (Keys × Fin (2 ^ 126) × (A × A × A)) :=
      { toFun := fun k => ((k.1.2, k.2.1.2), (k.1.1, k.2.1.1, k.2.2))
        invFun := fun k => ((k.2.1, k.1.1), (k.2.2.1, k.1.2), k.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Pr_equiv e fun k => Bad (digest k.1.1 k.1.2)).trans_le (Pr_fst fun _ => hBad)
  have p2 : Pr E2 ≤ 1 / N := by
    let e : Secret ≃ Keys × (Keys × (Fin (2 ^ 126) × Fin (2 ^ 126)) × (A × A × A)) :=
      { toFun := fun k => (k.1.1, (k.1.2, k.2))
        invFun := fun k => ((k.1, k.2.1), k.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Pr_equiv e fun k => ¬Bad (digest k.2.1 k.2.2.1.2) ∧
      sums k.1 (digest k.2.1 k.2.2.1.2) 0 0 cs = sums k.1 (digest k.2.1 k.2.2.1.2) 0 0 ds).trans_le
        (Pr_fst fun rest => ?_)
    by_cases hb : Bad (digest rest.1 rest.2.1.2)
    · refine (Pr_mono (F := fun _ => False) fun _ h => h.1 hb).trans ?_
      simp only [Pr, ite_false, Finset.sum_const_zero, zero_div]
      positivity
    · obtain ⟨q, q1, q2⟩ := hPin _ hb
      exact (Pr_mono fun _ h => h.2).trans (Pr_pins q1 q2)
  have p3 : Pr E3 ≤ 2 * (w / 120 : ℕ) / 2 ^ 126 := by
    let e : Secret ≃ Fin (2 ^ 126) × (Keys × Keys × Fin (2 ^ 126) × (A × A × A)) :=
      { toFun := fun k => (k.2.1.1, (k.1.1, k.1.2, k.2.1.2, k.2.2))
        invFun := fun k => ((k.2.1, k.2.2.1), (k.1, k.2.2.2.1), k.2.2.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Pr_equiv e fun k =>
      sums k.2.1 (digest k.2.2.1 k.2.2.2.1) 0 0 cs ≠ sums k.2.1 (digest k.2.2.1 k.2.2.2.1) 0 0 ds ∧
      accumulate k.2.1 k.2.2.1 k.1 k.2.2.2.1 cs = accumulate k.2.1 k.2.2.1 k.1 k.2.2.2.1 ds).trans_le
        (Pr_fst fun rest => ?_)
    by_cases hs : sums rest.1 (digest rest.2.1 rest.2.2.1) 0 0 cs = sums rest.1 (digest rest.2.1 rest.2.2.1) 0 0 ds
    · refine (Pr_mono (F := fun _ => False) fun _ h => h.1 hs).trans ?_
      simp only [Pr, ite_false, Finset.sum_const_zero, zero_div]
      positivity
    · have l1 := sums_length rest.1 (digest rest.2.1 rest.2.2.1) cs 0 0
      have l2 := sums_length rest.1 (digest rest.2.1 rest.2.2.1) ds 0 0
      exact (Pr_mono fun _ h => h.2).trans
        (combine_collisions (sums_ne_nil _ _ _ _ _) (sums_ne_nil _ _ _ _ _) hs (by omega) (by omega))
  have p4 : Pr E4 ≤ R.card / N ^ 2 := by
    let e : Secret ≃ (A × A × A) × ((Keys × Keys) × (Fin (2 ^ 126) × Fin (2 ^ 126))) :=
      { toFun := fun k => (k.2.2, (k.1, k.2.1))
        invFun := fun k => (k.2.1, k.2.2, k.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine (Pr_equiv e fun k => accumulate k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2 cs ≠
      accumulate k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2 ds ∧
      (close k.1 (accumulate k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2 cs),
        close k.1 (accumulate k.2.1.1 k.2.1.2 k.2.2.1 k.2.2.2 ds)) ∈ R).trans_le (Pr_fst fun rest => ?_)
    by_cases ha : accumulate rest.1.1 rest.1.2 rest.2.1 rest.2.2 cs = accumulate rest.1.1 rest.1.2 rest.2.1 rest.2.2 ds
    · refine (Pr_mono (F := fun _ => False) fun _ h => h.1 ha).trans ?_
      simp only [Pr, ite_false, Finset.sum_const_zero, zero_div]
      positivity
    · exact (Pr_mono fun _ h => h.2).trans (close_uniform ha R)
  have all : Pr (fun k : Secret => (hash k cs, hash k ds) ∈ R) ≤ Pr E1 + (Pr E2 + (Pr E3 + Pr E4)) :=
    calc _ ≤ Pr (fun k => E1 k ∨ (E2 k ∨ (E3 k ∨ E4 k))) := Pr_mono fun k hk => by
          simp only [E1, E2, E3, E4]
          tauto
      _ ≤ _ := (Pr_or _ _).trans (add_le_add le_rfl ((Pr_or _ _).trans (add_le_add le_rfl (Pr_or _ _))))
  have hN : (N : ℚ) = 2 ^ 64 := by unfold N; push_cast; rfl
  rw [hN] at p1 p2 p4
  have e4 : ((2 : ℚ) ^ 64) ^ 2 = 2 ^ 128 := by norm_num
  rw [e4] at p4
  refine all.trans ((add_le_add p1 (add_le_add p2 (add_le_add p3 p4))).trans (le_of_eq ?_))
  unfold loss
  ring

/-- The pairs which share a bucket -/
theorem bucket_pairs {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (f : α → Fin m)
    (hf : ∀ b, m * (Finset.univ.filter fun x => f x = b).card = Fintype.card α) :
    ∃ R : Finset (α × α), (∀ a b, f a = f b → (a, b) ∈ R) ∧ m * R.card = Fintype.card α * Fintype.card α := by
  refine ⟨Finset.univ.filter fun p => f p.1 = f p.2, fun a b e => by simpa using e, ?_⟩
  have : (Finset.univ.filter fun p : α × α => f p.1 = f p.2).card =
      ∑ x : α, (Finset.univ.filter fun y => f y = f x).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun y _ => by simp only [eq_comm]
  rw [this, Finset.mul_sum, Finset.sum_congr rfl fun x _ => hf (f x), Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Collisions in a table**: if `f` sends equally many hashes to each of `m` buckets, two such sequences share a
bucket with probability at most `1 / m + loss`. -/
theorem pairhash_buckets {cs ds : List Call} (h : Comparable cs ds) (hc : ∀ c ∈ cs, c.Valid)
    (hd : ∀ c ∈ ds, c.Valid) {w n : ℕ} (hw : words cs ≤ w) (hw' : words ds ≤ w)
    (hn : ∀ d, Call.bytes d ∈ cs → d.length ≤ n) {m : ℕ} (hm : 0 < m) (f : ZMod N → Fin m)
    (hf : ∀ b, m * (Finset.univ.filter fun x => f x = b).card = Fintype.card (ZMod N)) :
    Pr (fun k : Secret => f (hash k cs) = f (hash k ds)) ≤ 1 / m + loss w n := by
  obtain ⟨R, mem, card⟩ := bucket_pairs f hf
  rw [ZMod.card] at card
  have hmq : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e : N * N = 2 ^ 128 := by unfold N; norm_num
  have hq : (m : ℚ) * R.card = 2 ^ 128 := by rw [← Nat.cast_mul, card, e, Nat.cast_pow, Nat.cast_ofNat]
  have hR : (R.card : ℚ) / 2 ^ 128 = 1 / m := by
    rw [← hq, div_eq_div_iff _ hmq, one_mul, mul_comm]
    rw [hq]
    positivity
  rw [← hR]
  exact (Pr_mono fun k hk => mem (hash k cs) (hash k ds) hk).trans (pairhash_bound h hc hd hw hw' hn R)

/-- **The full 64 bit hash** -/
theorem pairhash_collision {cs ds : List Call} (h : Comparable cs ds) (hc : ∀ c ∈ cs, c.Valid)
    (hd : ∀ c ∈ ds, c.Valid) {w n : ℕ} (hw : words cs ≤ w) (hw' : words ds ≤ w)
    (hn : ∀ d, Call.bytes d ∈ cs → d.length ≤ n) :
    Pr (fun k : Secret => hash k cs = hash k ds) ≤ 1 / 2 ^ 64 + loss w n := by
  classical
  refine (Pr_mono fun k hk => ?_).trans ((pairhash_bound h hc hd hw hw' hn
    (Finset.univ.image fun x : ZMod N => (x, x))).trans (add_le_add (le_of_eq ?_) le_rfl))
  · exact Finset.mem_image.2 ⟨hash k cs, Finset.mem_univ _, by rw [← hk]⟩
  · rw [Finset.card_image_of_injective _ fun a b e => (Prod.mk.inj e).1, Finset.card_univ, ZMod.card]
    have e : (N : ℚ) = 2 ^ 64 := by unfold N; push_cast; rfl
    rw [e]
    norm_num

/-- **The number in the README**: for inputs of up to `2 ^ 60` bytes, at most once in 6 quintillion -/
theorem pairhash_once_in_6_quintillion {cs ds : List Call} (h : Comparable cs ds) (hc : ∀ c ∈ cs, c.Valid)
    (hd : ∀ c ∈ ds, c.Valid) (hw : words cs ≤ 2 ^ 60) (hw' : words ds ≤ 2 ^ 60)
    (hn : ∀ d, Call.bytes d ∈ cs → d.length ≤ 2 ^ 60) :
    Pr (fun k : Secret => hash k cs = hash k ds) ≤ 1 / 6000000000000000000 :=
  (pairhash_collision h hc hd hw hw' hn).trans (by unfold loss; norm_num)

end Pairhash

#print axioms Pairhash.pairhash_bound
#print axioms Pairhash.pairhash_buckets
#print axioms Pairhash.pairhash_collision
#print axioms Pairhash.pairhash_once_in_6_quintillion

import PairhashProof.Absorb
import PairhashProof.Prob
import PairhashProof.Read

/-!
# Two different sequences of calls

If they end in the same sums, then one key word is pinned to one value by all the others.
-/

namespace Pairhash

theorem N_pos : 0 < N := Nat.pos_of_neZero N

/-! ## What each thing depends on -/

/-- The same keys, except perhaps for word `q`, for what uses the words from `i` to before `j` -/
theorem pair_congr {K K' : Keys} {q i : ℕ} (h : AgreeOff q K K') (hq : q < i ∨ i + 2 ≤ q) (p : ℕ × ℕ) :
    pair K i p = pair K' i p := by
  unfold pair
  rw [h i (by omega), h (i + 1) (by omega)]

theorem nh_congr {K K' : Keys} {q : ℕ} (h : AgreeOff q K K') (ps : List (ℕ × ℕ)) :
    ∀ i, q < i ∨ i + 2 * ps.length ≤ q → nh K i ps = nh K' i ps := by
  induction ps with
  | nil => intro i _; rfl
  | cons p ps ih =>
    intro i hq
    rw [List.length_cons] at hq
    rw [nh, nh, pair_congr h (by omega), ih (i + 2) (by omega)]

/-! ## NH -/

/-- Two different lists of pairs, equally long: a pinned key word, whatever else is added. -/
theorem nh_pins {ps qs : List (ℕ × ℕ)} (hp : Words ps) (hq : Words qs) (hl : ps.length = qs.length) (hne : ps ≠ qs) :
    ∀ i, i + 2 * ps.length ≤ 128 → ∃ q, i ≤ q ∧ q < i + 2 * ps.length ∧ ∀ K K', AgreeOff q K K' →
      nh K i ps - nh K i qs = nh K' i ps - nh K' i qs → key K q = key K' q := by
  induction ps generalizing qs with
  | nil =>
    intro i _
    rw [List.length_nil] at hl
    exact absurd (List.eq_nil_of_length_eq_zero hl.symm).symm hne
  | cons p ps ih =>
    intro i hi
    cases qs with
    | nil => simp at hl
    | cons p' qs =>
      rw [List.length_cons] at hi ⊢
      rw [List.length_cons, List.length_cons, Nat.add_right_cancel_iff] at hl
      by_cases hpp : p = p'
      · subst hpp
        obtain ⟨q, h1, h2, h3⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
          (fun x hx => hq x (List.mem_cons_of_mem _ hx)) hl (fun e => hne (by rw [e])) (i + 2) (by omega)
        refine ⟨q, by omega, by omega, fun K K' ha he => h3 K K' ha ?_⟩
        simp only [nh] at he
        linear_combination he
      · have w := hp p List.mem_cons_self
        have w' := hq p' List.mem_cons_self
        -- The rest does not depend on these two key words.
        have rest : ∀ q, q < i + 2 → ∀ K K', AgreeOff q K K' →
            nh K i (p :: ps) - nh K i (p' :: qs) = nh K' i (p :: ps) - nh K' i (p' :: qs) →
            pair K i p - pair K i p' = pair K' i p - pair K' i p' := by
          intro q h1 K K' ha he
          simp only [nh] at he
          rw [nh_congr ha ps (i + 2) (by omega), nh_congr ha qs (i + 2) (by omega)] at he
          linear_combination he
        -- Adding a key word keeps two words different.
        have shift : ∀ a b k : ℕ, a < N → b < N → a ≠ b → (a + k) % N ≠ (b + k) % N := by
          intro a b k h1 h2 h3 h4
          have h5 : a ≡ b [MOD N] := Nat.ModEq.add_right_cancel' k h4
          exact h3 (Nat.ModEq.eq_of_lt_of_lt h5 h1 h2)
        by_cases h1 : p.1 = p'.1
        · have h2 : p.2 ≠ p'.2 := fun h2 => hpp (Prod.ext h1 h2)
          refine ⟨i, le_rfl, by omega, fun K K' ha he => ?_⟩
          have e := rest i (by omega) K K' ha he
          unfold pair at e
          rw [ha (i + 1) (by omega)] at e
          refine nh_key_unique (Nat.mod_lt _ N_pos) (Nat.mod_lt _ N_pos) w.1 w'.1 (key_lt K i) (key_lt K' i)
            (shift _ _ (key K' (i + 1)) w.2 w'.2 h2) ?_
          rw [mul_comm ((p.2 + _) % N), mul_comm ((p'.2 + _) % N), mul_comm ((p.2 + _) % N),
            mul_comm ((p'.2 + _) % N)]
          exact e
        · refine ⟨i + 1, by omega, by omega, fun K K' ha he => ?_⟩
          have e := rest (i + 1) (by omega) K K' ha he
          unfold pair at e
          rw [ha i (by omega)] at e
          exact nh_key_unique (Nat.mod_lt _ N_pos) (Nat.mod_lt _ N_pos) w.2 w'.2 (key_lt K _) (key_lt K' _)
            (shift _ _ (key K' i) w.1 w'.1 h1) e

/-! ## One call against another -/

variable {D : List ℕ → A}

/-- The pairs of one `write` -/
def dataPairs (D : List ℕ → A) (d : List ℕ) : List (ℕ × ℕ) :=
  if d.length ≤ 64 then short d else [((D d).val % N, (D d).val / N)]

theorem dataPairs_length (d : List ℕ) : 2 * (dataPairs D d).length ≤ 8 := by
  unfold dataPairs
  split_ifs
  · exact short_length_le d
  · simp

theorem val_div_lt (a : A) : a.val / N < N := Nat.div_lt_of_lt_mul (ZMod.val_lt a)

theorem halves_inj {a b : A} (h1 : a.val % N = b.val % N) (h2 : a.val / N = b.val / N) : a = b := by
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod a.val N, ← Nat.div_add_mod b.val N, h1, h2]

theorem dataPairs_words {d : List ℕ} (h : Bytes d) : Words (dataPairs D d) := by
  unfold dataPairs
  split_ifs
  · exact short_words h
  · exact words_pair (Nat.mod_lt _ N_pos) (val_div_lt _)

theorem term_congr {K K' : Keys} {q i : ℕ} (h : AgreeOff q K K') (c : Call) (hq : q < i ∨ i + c.need ≤ q) :
    term K D i c = term K' D i c := by
  cases c with
  | int x => rw [term, term, h i (by simp only [Call.need] at hq; omega)]
  | wide a b => exact pair_congr h (by simpa [Call.need] using hq) _
  | bytes d =>
    simp only [Call.need] at hq
    have hl := dataPairs_length (D := D) d
    rw [term, term, h i (by omega)]
    exact congrArg _ (nh_congr h (dataPairs D d) (i + 1) (by omega))

theorem term_zero (K : Keys) (i : ℕ) : term K D i (.int 0) = 0 := by
  rw [term, Nat.zero_mul, Nat.cast_zero]

/-- The same method, such as `write_u64` -/
def SameKind : Call → Call → Prop
  | .int _, .int _ => True
  | .wide _ _, .wide _ _ => True
  | .bytes _, .bytes _ => True
  | _, _ => False

/-- The digests of these two calls are equal, although both are long, equally long, and different. -/
def DigestsCollide (D : List ℕ → A) : Call → Call → Prop
  | .bytes d, .bytes e => d ≠ e ∧ d.length = e.length ∧ 64 < d.length ∧ D d = D e
  | _, _ => False

theorem term_pins {c c' : Call} (hk : SameKind c c') (hv : c.Valid) (hv' : c'.Valid) (hne : c ≠ c')
    (hD : ¬DigestsCollide D c c') {i : ℕ} (hi : i + c.need ≤ 128) :
    ∃ q, i ≤ q ∧ q < i + c.need ∧ ∀ K K', AgreeOff q K K' →
      term K D i c - term K D i c' = term K' D i c - term K' D i c' → key K q = key K' q := by
  cases c <;> cases c' <;> simp only [SameKind] at hk
  case int.int x y =>
    refine ⟨i, le_rfl, by simp [Call.need], fun K K' _ he => ?_⟩
    exact mul_key_unique hv hv' (key_lt K i) (key_lt K' i) (fun e => hne (by rw [e])) he
  case wide.wide a b a' b' =>
    simp only [Call.need] at hi ⊢
    obtain ⟨q, h1, h2, h3⟩ := nh_pins (ps := [(a, b)]) (qs := [(a', b')]) (words_pair hv.1 hv.2)
      (words_pair hv'.1 hv'.2) rfl (fun e => hne (by simpa using e)) i (by simpa using hi)
    refine ⟨q, h1, by simpa using h2, fun K K' ha he => h3 K K' ha ?_⟩
    simpa [nh, term] using he
  case bytes.bytes d e =>
    simp only [Call.need] at hi ⊢
    have hde : d ≠ e := fun h => hne (by rw [h])
    by_cases hl : d.length = e.length
    · have pl : (dataPairs D d).length = (dataPairs D e).length := by
        unfold dataPairs
        rw [← hl]
        split_ifs
        · exact short_length hl
        · rfl
      have pne : dataPairs D d ≠ dataPairs D e := by
        unfold dataPairs
        rw [← hl]
        split_ifs with h64
        · exact fun h => hde (short_inj hv.2 hv'.2 hl h64 h)
        · intro h
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
          exact hD ⟨hde, hl, by omega, halves_inj h.1 h.2⟩
      have hL := dataPairs_length (D := D) d
      obtain ⟨q, h1, h2, h3⟩ := nh_pins (dataPairs_words hv.2) (dataPairs_words hv'.2) pl pne (i + 1) (by omega)
      refine ⟨q, by omega, by omega, fun K K' ha he => h3 K K' ha ?_⟩
      simp only [term, hl] at he
      simp only [dataPairs, hl]
      linear_combination he
    · refine ⟨i, le_rfl, by omega, fun K K' ha he => ?_⟩
      refine mul_key_unique hv.1 hv'.1 (key_lt K i) (key_lt K' i) hl ?_
      have e1 := nh_congr ha (dataPairs D d) (i + 1) (by omega)
      have e2 := nh_congr ha (dataPairs D e) (i + 1) (by omega)
      simp only [term] at he
      simp only [dataPairs] at e1 e2
      rw [e1, e2] at he
      linear_combination he

/-! ## Whole sequences -/

/-- The first sum is the total so far, plus something that depends only on key words not used yet. -/
theorem sums_head (D : List ℕ → A) (cs : List Call) : ∀ u, ∃ f : Keys → A,
    (∀ q K K', q < u → AgreeOff q K K' → f K = f K') ∧ ∀ K t, ∃ rest, sums K D u t cs = (t + f K) :: rest := by
  induction cs with
  | nil => exact fun u => ⟨fun _ => ((u * N : ℕ) : A), fun _ _ _ _ _ => rfl, fun K t => ⟨[], rfl⟩⟩
  | cons c cs ih =>
    intro u
    by_cases hu : 128 < u + c.need
    · refine ⟨fun _ => ((u * N : ℕ) : A), fun _ _ _ _ _ => rfl, fun K t =>
        ⟨sums K D c.need (term K D 0 c) cs, by rw [sums, ite_eq_left hu]⟩⟩
    · obtain ⟨f, h1, h2⟩ := ih (u + c.need)
      refine ⟨fun K => term K D u c + f K, fun q K K' hq ha => ?_, fun K t => ?_⟩
      · simp only
        rw [term_congr ha c (by omega), h1 q K K' (by omega) ha]
      · obtain ⟨rest, h3⟩ := h2 K (t + term K D u c)
        exact ⟨rest, by rw [sums, ite_eq_right hu, h3, add_assoc]⟩

theorem sums_ne_nil (K : Keys) (D : List ℕ → A) (u : ℕ) (t : A) (cs : List Call) : sums K D u t cs ≠ [] := by
  obtain ⟨f, -, h⟩ := sums_head D cs u
  obtain ⟨rest, h⟩ := h K t
  rw [h]
  exact List.cons_ne_nil _ _

/-- A sequence against itself followed by integers, for the block where the first one ends. `e` zeros were added. -/
theorem ints_pin {u : ℕ} {t : Keys → A} (xs : List Call) (hx : ∀ c ∈ xs, ∃ x, c = .int x ∧ x < N) :
    ∀ e, (0 < e ∨ xs ≠ []) → u + e ≤ 128 → ∃ q < 128, ∀ K K', AgreeOff q K K' →
      [t K + ((u * N : ℕ) : A)] = sums K D (u + e) (t K) xs →
      [t K' + ((u * N : ℕ) : A)] = sums K' D (u + e) (t K') xs → key K q = key K' q := by
  induction xs with
  | nil =>
    intro e he hu
    refine ⟨0, by norm_num, fun K K' _ h _ => ?_⟩
    exfalso
    have h0 : ((e * N : ℕ) : A) = 0 := by
      simp only [sums, List.cons.injEq, and_true, Nat.add_mul, Nat.cast_add] at h
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : 0 < e := by simpa using he
    have h2 := Nat.le_of_dvd (Nat.mul_pos h1 N_pos) h0
    have h3 := Nat.le_of_mul_le_mul_right h2 N_pos
    have := N_big
    omega
  | cons c xs ih =>
    intro e _ hu
    obtain ⟨x, rfl, hxN⟩ := hx _ List.mem_cons_self
    by_cases hb : 128 < u + e + (Call.int x).need
    · refine ⟨0, by norm_num, fun K K' _ h _ => ?_⟩
      exfalso
      rw [sums, ite_eq_left hb, List.cons.injEq] at h
      exact sums_ne_nil _ _ _ _ _ h.2.symm
    · simp only [sums, ite_eq_right hb]
      simp only [Call.need] at hb ⊢
      by_cases hx0 : x = 0
      · subst hx0
        obtain ⟨q, h1, h2⟩ := ih (fun c hc => hx c (List.mem_cons_of_mem _ hc)) (e + 1) (.inl (by omega)) (by omega)
        refine ⟨q, h1, fun K K' ha h h' => h2 K K' ha ?_ ?_⟩
        · rw [term_zero, add_zero] at h; exact h
        · rw [term_zero, add_zero] at h'; exact h'
      · obtain ⟨f, f1, f2⟩ := sums_head D xs (u + e + 1)
        refine ⟨u + e, by omega, fun K K' ha h h' => ?_⟩
        obtain ⟨_, r⟩ := f2 K (t K + term K D (u + e) (.int x))
        obtain ⟨_, r'⟩ := f2 K' (t K' + term K' D (u + e) (.int x))
        rw [r, List.cons.injEq] at h
        rw [r', List.cons.injEq] at h'
        have hf := f1 (u + e) K K' (by omega) ha
        refine mul_key_unique hxN N_pos (key_lt K _) (key_lt K' _) hx0 ?_
        have e1 := h.1
        have e2 := h'.1
        simp only [term] at e1 e2
        simp only [Nat.zero_mul, Nat.cast_zero]
        rw [hf] at e1
        linear_combination e2 - e1

/-- **Two sequences which the limit covers**: the first difference is in the value of a call, or one sequence is the
other followed by integers. -/
inductive Comparable : List Call → List Call → Prop
  | value (before : List Call) {c c' : Call} (after after' : List Call) :
      SameKind c c' → c ≠ c' → Comparable (before ++ c :: after) (before ++ c' :: after')
  | longer (cs : List Call) {xs : List Call} :
      xs ≠ [] → (∀ c ∈ xs, ∃ x, c = .int x) → Comparable cs (cs ++ xs)
  | shorter (cs : List Call) {xs : List Call} :
      xs ≠ [] → (∀ c ∈ xs, ∃ x, c = .int x) → Comparable (cs ++ xs) cs

theorem need_le (c : Call) : 1 ≤ c.need ∧ c.need ≤ 9 := by cases c <;> simp [Call.need]

theorem sameKind_need {c c' : Call} (h : SameKind c c') : c.need = c'.need := by
  cases c <;> cases c' <;> simp_all [SameKind, Call.need]

/-- Equal calls before do not matter. -/
theorem prefix_pins {cs ds : List Call}
    (base : ∀ u ≤ 128, ∀ t : Keys → A, ∃ q < 128, ∀ K K', AgreeOff q K K' →
      sums K D u (t K) cs = sums K D u (t K) ds → sums K' D u (t K') cs = sums K' D u (t K') ds → key K q = key K' q)
    (before : List Call) : ∀ u ≤ 128, ∀ t : Keys → A, ∃ q < 128, ∀ K K', AgreeOff q K K' →
      sums K D u (t K) (before ++ cs) = sums K D u (t K) (before ++ ds) →
      sums K' D u (t K') (before ++ cs) = sums K' D u (t K') (before ++ ds) → key K q = key K' q := by
  induction before with
  | nil => exact base
  | cons b before ih =>
    intro u hu t
    have := need_le b
    simp only [List.cons_append, sums]
    by_cases hb : 128 < u + b.need
    · obtain ⟨q, h1, h2⟩ := ih b.need (by omega) (fun K => term K D 0 b)
      refine ⟨q, h1, fun K K' ha h h' => ?_⟩
      rw [ite_eq_left hb, ite_eq_left hb, List.cons.injEq] at h h'
      exact h2 K K' ha h.2 h'.2
    · obtain ⟨q, h1, h2⟩ := ih (u + b.need) (by omega) (fun K => t K + term K D u b)
      refine ⟨q, h1, fun K K' ha h h' => ?_⟩
      rw [ite_eq_right hb, ite_eq_right hb] at h h'
      exact h2 K K' ha h h'

/-- The first difference, in a value -/
theorem value_pins {c c' : Call} (after after' : List Call) (hk : SameKind c c') (hv : c.Valid) (hv' : c'.Valid)
    (hne : c ≠ c') (hD : ¬DigestsCollide D c c') :
    ∀ u ≤ 128, ∀ t : Keys → A, ∃ q < 128, ∀ K K', AgreeOff q K K' →
      sums K D u (t K) (c :: after) = sums K D u (t K) (c' :: after') →
      sums K' D u (t K') (c :: after) = sums K' D u (t K') (c' :: after') → key K q = key K' q := by
  have hn := sameKind_need hk
  have hc := need_le c
  -- With the key words from `i`, in either block
  have main : ∀ i, i + c.need ≤ 128 → ∀ t : Keys → A, ∃ q < 128, ∀ K K', AgreeOff q K K' →
      sums K D (i + c.need) (t K + term K D i c) after = sums K D (i + c.need) (t K + term K D i c') after' →
      sums K' D (i + c.need) (t K' + term K' D i c) after = sums K' D (i + c.need) (t K' + term K' D i c') after' →
      key K q = key K' q := by
    intro i hi t
    obtain ⟨q, q1, q2, h⟩ := term_pins hk hv hv' hne hD hi
    obtain ⟨f, f1, f2⟩ := sums_head D after (i + c.need)
    obtain ⟨g, g1, g2⟩ := sums_head D after' (i + c.need)
    refine ⟨q, by omega, fun K K' ha e e' => h K K' ha ?_⟩
    obtain ⟨_, r1⟩ := f2 K (t K + term K D i c)
    obtain ⟨_, r2⟩ := g2 K (t K + term K D i c')
    obtain ⟨_, r3⟩ := f2 K' (t K' + term K' D i c)
    obtain ⟨_, r4⟩ := g2 K' (t K' + term K' D i c')
    rw [r1, r2, List.cons.injEq, f1 q K K' q2 ha, g1 q K K' q2 ha] at e
    rw [r3, r4, List.cons.injEq] at e'
    linear_combination e.1 - e'.1
  intro u hu t
  by_cases hb : 128 < u + c.need
  · obtain ⟨q, h1, h2⟩ := main 0 (by omega) (fun _ => 0)
    simp only [zero_add] at h2
    refine ⟨q, h1, fun K K' ha e e' => h2 K K' ha ?_ ?_⟩
    · rw [sums, sums, ← hn, ite_eq_left hb, ite_eq_left hb, List.cons.injEq] at e
      exact e.2
    · rw [sums, sums, ← hn, ite_eq_left hb, ite_eq_left hb, List.cons.injEq] at e'
      exact e'.2
  · obtain ⟨q, h1, h2⟩ := main u (by omega) t
    refine ⟨q, h1, fun K K' ha e e' => h2 K K' ha ?_ ?_⟩
    · rw [sums, sums, ← hn, ite_eq_right hb, ite_eq_right hb] at e
      exact e
    · rw [sums, sums, ← hn, ite_eq_right hb, ite_eq_right hb] at e'
      exact e'

end Pairhash

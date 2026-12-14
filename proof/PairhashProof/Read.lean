import PairhashProof.Model

/-!
# Reading is injective

For one length, different data gives different words.
-/

namespace Pairhash

def Bytes (d : List ℕ) : Prop := ∀ x ∈ d, x < 256

theorem Bytes.get {d : List ℕ} (h : Bytes d) (i : ℕ) : d.getD i 0 < 256 := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge i d.length with hi | hi
  · simpa [hi] using h _ (List.getElem_mem hi)
  · simp [hi]

theorem le_lt {d : List ℕ} (h : Bytes d) (i m : ℕ) : le d i m < 256 ^ m := by
  induction m generalizing i with
  | zero => simp [le]
  | succ m ih =>
    have h1 := h.get i
    have h2 := ih (i + 1)
    rw [le, pow_succ]
    omega

theorem le_inj {d e : List ℕ} (hd : Bytes d) (he : Bytes e) {i m : ℕ} (h : le d i m = le e i m) :
    ∀ j, i ≤ j → j < i + m → d.getD j 0 = e.getD j 0 := by
  induction m generalizing i with
  | zero => intro j h1 h2; omega
  | succ m ih =>
    rw [le, le] at h
    have h1 := hd.get i
    have h2 := he.get i
    intro j hj hj'
    rcases eq_or_lt_of_le hj with rfl | hj
    · omega
    · exact ih (i := i + 1) (by omega) j (by omega) (by omega)

theorem at16_inj {d e : List ℕ} (hd : Bytes d) (he : Bytes e) {i : ℕ} (h : at16 d i = at16 e i) :
    ∀ j, i ≤ j → j < i + 16 → d.getD j 0 = e.getD j 0 := by
  intro j h1 h2
  rw [at16, at16, Prod.mk.injEq] at h
  rcases lt_or_ge j (i + 8) with h3 | h3
  · exact le_inj hd he h.1 j h1 h3
  · exact le_inj hd he h.2 j h3 (by omega)

theorem ext_getD {d e : List ℕ} (hl : d.length = e.length) (h : ∀ j < d.length, d.getD j 0 = e.getD j 0) :
    d = e := by
  refine List.ext_getElem hl fun j h1 h2 => ?_
  simpa [List.getD_eq_getElem?_getD, h1, h2] using h j h1

/-- Words, not only numbers -/
def Words (ps : List (ℕ × ℕ)) : Prop := ∀ p ∈ ps, p.1 < N ∧ p.2 < N

theorem at16_lt {d : List ℕ} (h : Bytes d) (i : ℕ) : (at16 d i).1 < N ∧ (at16 d i).2 < N := by
  have e : (256 : ℕ) ^ 8 = N := by unfold N; norm_num
  constructor <;> rw [← e] <;> exact le_lt h _ 8

theorem words_pair {a b : ℕ} (ha : a < N) (hb : b < N) : Words [(a, b)] := by
  intro p hp
  rw [List.mem_singleton] at hp
  rw [hp]
  exact ⟨ha, hb⟩

theorem words_cons {p : ℕ × ℕ} {ps : List (ℕ × ℕ)} (h : p.1 < N ∧ p.2 < N) (hs : Words ps) : Words (p :: ps) := by
  intro q hq
  rcases List.mem_cons.1 hq with e | e
  · rw [e]; exact h
  · exact hs q e

theorem le8_lt {d : List ℕ} (h : Bytes d) (i : ℕ) : le d i 8 < N := (at16_lt h i).1

theorem le4_lt {d : List ℕ} (h : Bytes d) (i : ℕ) : le d i 4 < N :=
  (le_lt h i 4).trans (by unfold N; norm_num)

theorem N_big : 16777216 < N := by unfold N; norm_num

theorem short_words {d : List ℕ} (h : Bytes d) : Words (short d) := by
  have nil : Words [] := fun _ hp => absurd hp List.not_mem_nil
  have a := at16_lt h
  unfold short
  simp only
  split_ifs
  · exact words_pair (by have := N_big; omega) (by have := N_big; omega)
  · have g1 := h.get 0
    have g2 := h.get (d.length / 2)
    have g3 := h.get (d.length - 1)
    have := N_big
    exact words_pair (by omega) (by omega)
  · exact words_pair (le4_lt h _) (le4_lt h _)
  · exact words_pair (le8_lt h _) (le8_lt h _)
  · exact words_cons (a _) (words_cons (a _) nil)
  · exact words_cons (a _) (words_cons (a _) (words_cons (a _) (words_cons (a _) nil)))

theorem short_length {d e : List ℕ} (hl : d.length = e.length) : (short d).length = (short e).length := by
  have key : ∀ d : List ℕ, (short d).length = if d.length ≤ 16 then 1 else if d.length ≤ 32 then 2 else 4 := by
    intro d
    unfold short
    simp only
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  rw [key, key, hl]

theorem short_length_le (d : List ℕ) : 2 * (short d).length ≤ 8 := by
  unfold short
  simp only
  split_ifs <;> simp

/-- **Up to 64 bytes**: no two inputs of one length give the same words. -/
theorem short_inj {d e : List ℕ} (hd : Bytes d) (he : Bytes e) (hl : d.length = e.length) (h64 : d.length ≤ 64)
    (h : short d = short e) : d = e := by
  refine ext_getD hl fun j hj => ?_
  unfold short at h
  simp only [← hl] at h
  split_ifs at h with h1 h2 h3 h4 h5
  · omega
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    have a0 := hd.get 0
    have a1 := hd.get (d.length / 2)
    have a2 := hd.get (d.length - 1)
    have b0 := he.get 0
    have b1 := he.get (d.length / 2)
    have b2 := he.get (d.length - 1)
    have c : j = 0 ∨ j = d.length / 2 ∨ j = d.length - 1 := by omega
    rcases c with c | c | c <;> rw [c] <;> omega
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    rcases lt_or_ge j 4 with c | c
    · exact le_inj hd he h.1 j (by omega) (by omega)
    · exact le_inj hd he h.2 j (by omega) (by omega)
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    rcases lt_or_ge j 8 with c | c
    · exact le_inj hd he h.1 j (by omega) (by omega)
    · exact le_inj hd he h.2 j (by omega) (by omega)
  · simp only [List.cons.injEq, and_true] at h
    rcases lt_or_ge j 16 with c | c
    · exact at16_inj hd he h.1 j (by omega) (by omega)
    · exact at16_inj hd he h.2 j (by omega) (by omega)
  · simp only [List.cons.injEq, and_true] at h
    obtain ⟨p0, p1, p2, p3⟩ := h
    have c : j < 16 ∨ (16 ≤ j ∧ j < 32) ∨ (d.length - 32 ≤ j ∧ j < d.length - 16) ∨ d.length - 16 ≤ j := by omega
    rcases c with c | c | c | c
    · exact at16_inj hd he p0 j (by omega) (by omega)
    · exact at16_inj hd he p2 j (by omega) (by omega)
    · exact at16_inj hd he p3 j (by omega) (by omega)
    · exact at16_inj hd he p1 j (by omega) (by omega)

/-- **The digest reads every byte**: different data of one length differs in some pair of some part. -/
theorem offsets_inj {d e : List ℕ} (hd : Bytes d) (he : Bytes e) (hl : d.length = e.length) (h64 : 64 < d.length)
    (hne : d ≠ e) : ∃ part ∈ offsets d.length, part.map (at16 d) ≠ part.map (at16 e) := by
  by_contra hall
  push Not at hall
  refine hne (ext_getD hl fun j hj => ?_)
  -- It is enough to find an offset which covers `j`.
  have cover : ∀ part ∈ offsets d.length, ∀ i ∈ part, i ≤ j → j < i + 16 → d.getD j 0 = e.getD j 0 := by
    intro part hp i hi h1 h2
    exact at16_inj hd he (List.map_inj_left.1 (hall part hp) i hi) j h1 h2
  set n := d.length with hn
  have hB : 1024 * blocks n ≤ n - 1 ∧ n - 1 < 1024 * blocks n + 1024 := by unfold blocks; omega
  generalize hb : blocks n = B at *
  rcases lt_or_ge j (1024 * B) with h1 | h1
  · refine cover ((List.range 64).map fun i => 1024 * (j / 1024) + 16 * i) ?_
      (1024 * (j / 1024) + 16 * (j % 1024 / 16)) ?_ (by omega) (by omega)
    · rw [offsets, hb]
      refine List.mem_append_left _ (List.mem_map.2 ⟨j / 1024, List.mem_range.2 (by omega), rfl⟩)
    · exact List.mem_map.2 ⟨j % 1024 / 16, List.mem_range.2 (by omega), rfl⟩
  · have hlast : ((List.range ((n - 1024 * B - 1) / 16)).map (fun i => 1024 * B + 16 * i) ++ [n - 16]) ∈
        offsets n := by rw [offsets, hb]; simp
    rcases lt_or_ge j (n - 16) with h2 | h2
    · refine cover _ hlast (1024 * B + 16 * ((j - 1024 * B) / 16)) ?_ (by omega) (by omega)
      exact List.mem_append_left _ (List.mem_map.2 ⟨(j - 1024 * B) / 16, List.mem_range.2 (by omega), rfl⟩)
    · exact cover _ hlast (n - 16) (by simp) (by omega) (by omega)

/-- A part has at most 64 pairs, so there are enough key words. -/
theorem offsets_length {n : ℕ} (hn : 0 < n) : ∀ part ∈ offsets n, 2 * part.length ≤ 128 := by
  intro part hp
  rw [offsets, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
    simp
  · rw [List.mem_singleton] at hp
    subst hp
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton]
    unfold blocks
    omega

end Pairhash

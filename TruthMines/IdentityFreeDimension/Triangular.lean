import TruthMines.IdentityFreeDimension.Basic

/-!
# Unitriangularity of the canonical words

For a tree `T` let `ann T s p` be its canonical annotation.  If another tree `ŵ` with the same
annotated leaves admits a bijective labelling inducing the same letters, then either the multiset
of subtree sizes of `ŵ` is strictly larger (measured by `psi M`), or `ŵ` equals `ann T s p` up to
commutativity (`ann_unique`).  The canonical tree itself admits exactly one such labelling
(`sc_ann`).
-/

namespace TruthMines.IdentityFreeDimension

open Finset

variable {α β : Type*}

theorem cntGE_tmap (m : ℕ) (f : β → ℕ) (t : FreeMagma β) :
    cntGE m (tmap f t) = Multiset.countP (fun c => m ≤ f c) (leaves t) := by
  induction t using FreeMagma.rec with
  | of a =>
    simp only [tmap, cntGE, leaves]
    rw [← Multiset.cons_zero, Multiset.countP_cons]
    simp
  | mul x y ihx ihy => simp only [tmap, cntGE, leaves, ihx, ihy, Multiset.countP_add]

theorem pow_le_psi (M : ℕ) {u : FreeMagma α} (hu : 0 < ni u) : M ^ (ni u + 1) ≤ psi M u := by
  cases u with
  | of a => simp [ni] at hu
  | mul x y =>
    simp only [psi, ni]
    have : ni x + ni y + 1 + 1 = ni x + ni y + 2 := by ring
    rw [this]; omega

theorem psi_lt_of_big {M a b : ℕ} (hM : a + b + 2 ≤ M) (hab : a ≤ b) {X Y u : FreeMagma α}
    (hX : ni X = a) (hY : ni Y = b) (hu : b < ni u) : psi M X + psi M Y < psi M u := by
  have hM1 : 1 ≤ M := by omega
  have h1 := psi_le hM1 X
  have h2 := psi_le hM1 Y
  rw [hX] at h1; rw [hY] at h2
  have h3 : M ^ (b + 2) ≤ psi M u :=
    (Nat.pow_le_pow_right hM1 (by omega)).trans (pow_le_psi M (by omega))
  have h4 : a * M ^ (a + 1) ≤ a * M ^ (b + 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
  have hpos : 0 < M ^ (b + 1) := pow_pos (by omega) _
  have h5 : (a + b) * M ^ (b + 1) < M * M ^ (b + 1) :=
    mul_lt_mul_of_pos_right (by omega) hpos
  have h6 : M * M ^ (b + 1) = M ^ (b + 2) := by ring
  have h7 : (a + b) * M ^ (b + 1) = a * M ^ (b + 1) + b * M ^ (b + 1) := by ring
  omega

theorem pair_cases {γ : Type*} {c1 c2 d1 d2 : γ}
    (h : ({c1} : Multiset γ) + {c2} = {d1} + {d2}) :
    (c1 = d1 ∧ c2 = d2) ∨ (c1 = d2 ∧ c2 = d1) := by
  have h1 : c1 ∈ ({d1} : Multiset γ) + {d2} := by rw [← h]; simp
  rw [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at h1
  rcases h1 with rfl | rfl
  · left
    exact ⟨rfl, Multiset.singleton_inj.mp (add_left_cancel h)⟩
  · right
    rw [add_comm ({d1} : Multiset γ)] at h
    exact ⟨rfl, Multiset.singleton_inj.mp (add_left_cancel h)⟩

/-- Cardinality bookkeeping for a bijective labelling of a node. -/
theorem bij_of_parts {x y : FreeMagma ℕ} {K A B : Finset ℕ} {l : ℕ}
    (hx : sc x A l ≠ 0) (hy : sc y B l ≠ 0) (hU : A ∪ B ∪ {l} = K)
    (hc : K.card = ni x + ni y + 1) :
    Disjoint A B ∧ l ∉ A ∧ l ∉ B ∧ A.card = ni x ∧ B.card = ni y ∧
      (∀ q ∈ A, l < q) ∧ (∀ q ∈ B, l < q) := by
  have h1 := Finset.card_union_le (A ∪ B) {l}
  have h2 := Finset.card_union_le A B
  have h3 := sc_ne_zero_card_le hx
  have h4 := sc_ne_zero_card_le hy
  rw [hU, Finset.card_singleton] at h1
  have hd : Disjoint A B := Finset.card_union_eq_card_add_card.mp (by omega)
  have hd' : Disjoint (A ∪ B) {l} := by
    apply Finset.card_union_eq_card_add_card.mp
    rw [hU, Finset.card_singleton]; omega
  have hlAB : l ∉ A ∪ B := Finset.disjoint_singleton_right.mp hd'
  have hlA : l ∉ A := fun h => hlAB (Finset.mem_union_left _ h)
  have hlB : l ∉ B := fun h => hlAB (Finset.mem_union_right _ h)
  refine ⟨hd, hlA, hlB, by omega, by omega, ?_, ?_⟩
  · intro q hq
    exact lt_of_le_of_ne (sc_ne_zero_le hx q hq) fun e => hlA (e ▸ hq)
  · intro q hq
    exact lt_of_le_of_ne (sc_ne_zero_le hy q hq) fun e => hlB (e ▸ hq)

/-! ### Letters of the two children of a canonical node -/

theorem ann_first_lt (A : FreeMagma α) (s : ℕ) :
    ∀ c ∈ leaves (ann A (s + 1) s), c.2 < s + 1 + ni A := by
  intro c hc
  rcases ann_snd_mem A (s + 1) s c hc with h | h <;> omega

theorem ann_first_ge {A : FreeMagma α} (s : ℕ) (hA : 0 < ni A) :
    ∀ c ∈ leaves (ann A (s + 1) s), s + 1 ≤ c.2 := by
  intro c hc
  rcases ann_snd_mem A (s + 1) s c hc with h | h <;> omega

theorem ann_second_ge {B : FreeMagma α} (m s : ℕ) (hB : 0 < ni B) :
    ∀ c ∈ leaves (ann B m s), m ≤ c.2 := by
  intro c hc
  rcases ann_snd_mem B m s c hc with h | h <;> omega

theorem ann_second_lt {B : FreeMagma α} (m s : ℕ) (hB : ni B = 0) (hs : s < m) :
    ∀ c ∈ leaves (ann B m s), c.2 < m := by
  intro c hc
  rcases ann_snd_mem B m s c hc with h | h <;> omega

/-! ### The top block is not split -/

theorem top_block {A B : FreeMagma α} {s : ℕ} {u1 u2 : FreeMagma (α × ℕ)} {A' B' : Finset ℕ}
    (hl : leaves u1 + leaves u2
      = leaves (ann A (s + 1) s) + leaves (ann B (s + 1 + ni A) s))
    (hs1 : sc (tmap Prod.snd u1) A' s ≠ 0) (hs2 : sc (tmap Prod.snd u2) B' s ≠ 0)
    (hc1 : A'.card = ni u1) (hc2 : B'.card = ni u2)
    (hd : Disjoint A' B') (hU : A' ∪ B' = Ico (s + 1) (s + 1 + ni A + ni B)) :
    A'.filter (s + 1 + ni A ≤ ·) = ∅ ∨ B'.filter (s + 1 + ni A ≤ ·) = ∅ := by
  set m := s + 1 + ni A with hm
  have hcnt : cntGE m (tmap Prod.snd u1) + cntGE m (tmap Prod.snd u2)
      = cntGE m (tmap Prod.snd (ann A (s + 1) s))
        + cntGE m (tmap Prod.snd (ann B m s)) := by
    simp only [cntGE_tmap, ← Multiset.countP_add, hl]
  have hA0 : cntGE m (tmap Prod.snd (ann A (s + 1) s)) = 0 := by
    rw [cntGE_tmap, Multiset.countP_eq_zero]
    exact fun c hc => not_le.mpr (ann_first_lt A s c hc)
  have hB0 : cntGE m (tmap Prod.snd (ann B m s)) ≤ if ni B = 0 then 0 else ni B + 1 := by
    by_cases hB : ni B = 0
    · have : cntGE m (tmap Prod.snd (ann B m s)) = 0 := by
        rw [cntGE_tmap, Multiset.countP_eq_zero]
        exact fun c hc => not_le.mpr (ann_second_lt m s hB (by omega) c hc)
      simp [hB, this]
    · have := cntGE_le m (tmap Prod.snd (ann B m s))
      rw [ni_tmap, ni_ann] at this
      simpa [hB] using this
  have h1 := sc_ne_zero_cntGE m hs1 (by rw [ni_tmap]; exact hc1)
  have h2 := sc_ne_zero_cntGE m hs2 (by rw [ni_tmap]; exact hc2)
  have hfilt : (A' ∪ B').filter (m ≤ ·) = Ico m (m + ni B) := by
    rw [hU]
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have hcard : (A'.filter (m ≤ ·)).card + (B'.filter (m ≤ ·)).card = ni B := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd),
      ← Finset.filter_union, hfilt, Nat.card_Ico]
    omega
  by_contra hcon
  rw [not_or] at hcon
  have hn1 : (A'.filter (m ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcon.1
  have hn2 : (B'.filter (m ≤ ·)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hcon.2
  simp only [hn1, hn2, ite_true] at h1 h2
  split_ifs at hB0 <;> omega

/-! ### Splitting the leaves according to the top block -/

theorem leaves_split {A B : FreeMagma α} {s : ℕ} (hb : 0 < ni B)
    {uA uB : FreeMagma (α × ℕ)} {A' : Finset ℕ}
    (hl : leaves uA + leaves uB
      = leaves (ann A (s + 1) s) + leaves (ann B (s + 1 + ni A) s))
    (hsA : sc (tmap Prod.snd uA) A' s ≠ 0)
    (hA' : ∀ q ∈ A', q < s + 1 + ni A)
    (hsB : sc (tmap Prod.snd uB) (Ico (s + 1 + ni A) (s + 1 + ni A + ni B)) s ≠ 0)
    (hcB : ni uB = ni B) :
    leaves uA = leaves (ann A (s + 1) s) ∧ leaves uB = leaves (ann B (s + 1 + ni A) s) := by
  set m := s + 1 + ni A with hm
  have hA1 : ∀ c ∈ leaves uA, ¬ m ≤ c.2 := by
    intro c hc
    have : c.2 ∈ leaves (tmap Prod.snd uA) := by
      rw [leaves_tmap]; exact Multiset.mem_map_of_mem _ hc
    have := sc_ne_zero_letters hsA _ this
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · omega
    · have := hA' _ h; omega
  have hB1 : ∀ c ∈ leaves uB, m ≤ c.2 := by
    intro c hc
    cases uB with
    | of d => simp [ni] at hcB; omega
    | mul x y =>
      have : c.2 ∈ leaves (FreeMagma.mul (tmap Prod.snd x) (tmap Prod.snd y)) := by
        have h' : c.2 ∈ leaves (tmap Prod.snd (FreeMagma.mul x y)) := by
          rw [leaves_tmap]; exact Multiset.mem_map_of_mem _ hc
        exact h'
      have := sc_mul_ne_zero_letters hsB _ this
      rw [Finset.mem_Ico] at this
      exact this.1
  have hA2 : ∀ c ∈ leaves (ann A (s + 1) s), ¬ m ≤ c.2 :=
    fun c hc => not_le.mpr (ann_first_lt A s c hc)
  have hB2 : ∀ c ∈ leaves (ann B m s), m ≤ c.2 := ann_second_ge m s hb
  have hfil := congrArg (Multiset.filter (fun c : α × ℕ => m ≤ c.2)) hl
  rw [Multiset.filter_add, Multiset.filter_add, Multiset.filter_eq_nil.mpr hA1,
    Multiset.filter_eq_self.mpr hB1, Multiset.filter_eq_nil.mpr hA2,
    Multiset.filter_eq_self.mpr hB2, zero_add, zero_add] at hfil
  refine ⟨?_, hfil⟩
  rw [hfil] at hl
  exact add_right_cancel hl

/-- The aligned half of the case distinction. -/
theorem child_cases_aux {A B : FreeMagma α} {s : ℕ} (hb : 0 < ni B)
    {u1 u2 : FreeMagma (α × ℕ)} {A' B' : Finset ℕ}
    (hl : leaves u1 + leaves u2
      = leaves (ann A (s + 1) s) + leaves (ann B (s + 1 + ni A) s))
    (hs1 : sc (tmap Prod.snd u1) A' s ≠ 0) (hs2 : sc (tmap Prod.snd u2) B' s ≠ 0)
    (hc2 : B'.card = ni u2)
    (hU : A' ∪ B' = Ico (s + 1) (s + 1 + ni A + ni B))
    (hf : A'.filter (s + 1 + ni A ≤ ·) = ∅) :
    (A' = Ico (s + 1) (s + 1 + ni A) ∧ B' = Ico (s + 1 + ni A) (s + 1 + ni A + ni B) ∧
      leaves u1 = leaves (ann A (s + 1) s) ∧ leaves u2 = leaves (ann B (s + 1 + ni A) s)) ∨
    ni B < ni u2 := by
  set m := s + 1 + ni A with hm
  have hA'lt : ∀ q ∈ A', q < m := by
    intro q hq
    by_contra hcon
    have : q ∈ A'.filter (m ≤ ·) := Finset.mem_filter.mpr ⟨hq, not_lt.mp hcon⟩
    rw [hf] at this
    exact absurd this (Finset.notMem_empty _)
  have hIB : Ico m (m + ni B) ⊆ B' := by
    intro q hq
    rw [Finset.mem_Ico] at hq
    have hq' : q ∈ A' ∪ B' := by rw [hU, Finset.mem_Ico]; omega
    rcases Finset.mem_union.mp hq' with h | h
    · have := hA'lt q h; omega
    · exact h
  by_cases hbig : ni B < ni u2
  · exact Or.inr hbig
  · left
    have hB'eq : Ico m (m + ni B) = B' :=
      Finset.eq_of_subset_of_card_le hIB (by rw [Nat.card_Ico, hc2]; omega)
    have hA'eq : A' = Ico (s + 1) m := by
      ext q
      constructor
      · intro hq
        have h1 := hA'lt q hq
        have h2 : q ∈ A' ∪ B' := Finset.mem_union_left _ hq
        rw [hU, Finset.mem_Ico] at h2
        rw [Finset.mem_Ico]; omega
      · intro hq
        rw [Finset.mem_Ico] at hq
        have hq' : q ∈ A' ∪ B' := by rw [hU, Finset.mem_Ico]; omega
        rcases Finset.mem_union.mp hq' with h | h
        · exact h
        · rw [← hB'eq, Finset.mem_Ico] at h; omega
    have hni : ni u2 = ni B := by
      have := congrArg Finset.card hB'eq
      rw [Nat.card_Ico, hc2] at this
      omega
    have hs2' : sc (tmap Prod.snd u2) (Ico m (m + ni B)) s ≠ 0 := by rw [hB'eq]; exact hs2
    obtain ⟨e1, e2⟩ := leaves_split hb hl hs1 hA'lt hs2' hni
    exact ⟨hA'eq, hB'eq.symm, e1, e2⟩

/-- The two children of a bijectively labelled competitor either match the two canonical
children (in one of the two orders) or one of them is larger than the larger canonical child. -/
theorem child_cases {A B : FreeMagma α} {s : ℕ} (hb : 0 < ni B)
    {u1 u2 : FreeMagma (α × ℕ)} {A' B' : Finset ℕ}
    (hl : leaves u1 + leaves u2
      = leaves (ann A (s + 1) s) + leaves (ann B (s + 1 + ni A) s))
    (hs1 : sc (tmap Prod.snd u1) A' s ≠ 0) (hs2 : sc (tmap Prod.snd u2) B' s ≠ 0)
    (hc1 : A'.card = ni u1) (hc2 : B'.card = ni u2)
    (hd : Disjoint A' B') (hU : A' ∪ B' = Ico (s + 1) (s + 1 + ni A + ni B)) :
    (A' = Ico (s + 1) (s + 1 + ni A) ∧ B' = Ico (s + 1 + ni A) (s + 1 + ni A + ni B) ∧
      leaves u1 = leaves (ann A (s + 1) s) ∧ leaves u2 = leaves (ann B (s + 1 + ni A) s)) ∨
    (B' = Ico (s + 1) (s + 1 + ni A) ∧ A' = Ico (s + 1 + ni A) (s + 1 + ni A + ni B) ∧
      leaves u2 = leaves (ann A (s + 1) s) ∧ leaves u1 = leaves (ann B (s + 1 + ni A) s)) ∨
    ni B < ni u1 ∨ ni B < ni u2 := by
  rcases top_block hl hs1 hs2 hc1 hc2 hd hU with hf | hf
  · rcases child_cases_aux hb hl hs1 hs2 hc2 hU hf with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rw [add_comm (leaves u1)] at hl
    rw [Finset.union_comm] at hU
    rcases child_cases_aux hb hl hs2 hs1 hc1 hU hf with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

/-! ### Competitors of the canonical word -/

/-- One step of `ann_unique`, for the two children in canonical order. -/
theorem ann_unique_step (M : ℕ) (A B : FreeMagma α) (s : ℕ) (hAB : ni A ≤ ni B)
    (hM : ni A + ni B + 2 ≤ M)
    (ihA : ∀ ŵ : FreeMagma (α × ℕ), leaves ŵ = leaves (ann A (s + 1) s) →
      sc (tmap Prod.snd ŵ) (Ico (s + 1) (s + 1 + ni A)) s ≠ 0 →
      psi M (ann A (s + 1) s) < psi M ŵ ∨ CommRel ŵ (ann A (s + 1) s))
    (ihB : ∀ ŵ : FreeMagma (α × ℕ), leaves ŵ = leaves (ann B (s + 1 + ni A) s) →
      sc (tmap Prod.snd ŵ) (Ico (s + 1 + ni A) (s + 1 + ni A + ni B)) s ≠ 0 →
      psi M (ann B (s + 1 + ni A) s) < psi M ŵ ∨ CommRel ŵ (ann B (s + 1 + ni A) s))
    (q : ℕ) (w1 w2 : FreeMagma (α × ℕ))
    (hl : leaves w1 + leaves w2
      = leaves (ann A (s + 1) s) + leaves (ann B (s + 1 + ni A) s))
    (hs : sc (FreeMagma.mul (tmap Prod.snd w1) (tmap Prod.snd w2))
      (Ico s (s + (ni A + ni B + 1))) q ≠ 0) :
    psi M (FreeMagma.mul (ann A (s + 1) s) (ann B (s + 1 + ni A) s))
        < psi M (FreeMagma.mul w1 w2) ∨
      CommRel (FreeMagma.mul w1 w2)
        (FreeMagma.mul (ann A (s + 1) s) (ann B (s + 1 + ni A) s)) := by
  have hni : ni w1 + ni w2 = ni A + ni B := by
    have := congrArg Multiset.card hl
    simp only [Multiset.card_add, card_leaves, ni_ann] at this
    omega
  have hcK : (Ico s (s + (ni A + ni B + 1))).card
      = ni (tmap Prod.snd w1) + ni (tmap Prod.snd w2) + 1 := by
    rw [Nat.card_Ico, ni_tmap, ni_tmap]; omega
  obtain ⟨l, A', B', hlK, _, hU, hd, hlA, hlB, hcA, hcB, hx, hy, hAlt, hBlt⟩ :=
    sc_mul_ne_zero_bij hs hcK
  rw [ni_tmap] at hcA hcB
  have hls : l = s := by
    rw [Finset.mem_Ico] at hlK
    have hsK : s ∈ A' ∪ B' ∪ {l} := by rw [hU, Finset.mem_Ico]; omega
    simp only [Finset.mem_union, Finset.mem_singleton] at hsK
    rcases hsK with (h | h) | h
    · have := hAlt s h; omega
    · have := hBlt s h; omega
    · exact h.symm
  subst hls
  have hU' : A' ∪ B' = Ico (l + 1) (l + 1 + ni A + ni B) := by
    ext r
    constructor
    · intro hr
      have hrK : r ∈ A' ∪ B' ∪ {l} := Finset.mem_union_left _ hr
      rw [hU, Finset.mem_Ico] at hrK
      have : l < r := by
        rcases Finset.mem_union.mp hr with h | h
        · exact hAlt r h
        · exact hBlt r h
      rw [Finset.mem_Ico]; omega
    · intro hr
      rw [Finset.mem_Ico] at hr
      have hrK : r ∈ A' ∪ B' ∪ {l} := by rw [hU, Finset.mem_Ico]; omega
      simp only [Finset.mem_union, Finset.mem_singleton] at hrK
      rcases hrK with h | h
      · exact Finset.mem_union.mpr h
      · omega
  have hexp : ni w1 + ni w2 + 2 = ni (ann A (l + 1) l) + ni (ann B (l + 1 + ni A) l) + 2 := by
    rw [ni_ann, ni_ann]; omega
  by_cases hb : ni B = 0
  · -- both canonical children are leaves
    right
    have ha : ni A = 0 := by omega
    have h1 : ni w1 = 0 := by omega
    have h2 : ni w2 = 0 := by omega
    cases A with
    | mul _ _ => simp [ni] at ha
    | of a0 =>
    cases B with
    | mul _ _ => simp [ni] at hb
    | of b0 =>
    cases w1 with
    | mul _ _ => simp [ni] at h1
    | of c1 =>
    cases w2 with
    | mul _ _ => simp [ni] at h2
    | of c2 =>
    simp only [ann, leaves] at hl ⊢
    rcases pair_cases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]; exact CommRel.refl _
    · rw [e1, e2]; exact CommRel.swap _ _
  · have hb' : 0 < ni B := Nat.pos_of_ne_zero hb
    rcases child_cases hb' hl hx hy hcA hcB hd hU' with
      ⟨eA, eB, l1, l2⟩ | ⟨eB, eA, l2, l1⟩ | hbig | hbig
    · -- aligned
      rw [eA] at hx; rw [eB] at hy
      rcases ihA w1 l1 hx with hA | hA <;> rcases ihB w2 l2 hy with hB | hB
      · left; simp only [psi]; rw [hexp]; omega
      · left; have := hB.psi_eq M; simp only [psi]; rw [hexp]; omega
      · left; have := hA.psi_eq M; simp only [psi]; rw [hexp]; omega
      · right; exact CommRel.mul hA hB
    · -- crossed
      rw [eA] at hx; rw [eB] at hy
      rcases ihA w2 l2 hy with hA | hA <;> rcases ihB w1 l1 hx with hB | hB
      · left; simp only [psi]; rw [hexp]; omega
      · left; have := hB.psi_eq M; simp only [psi]; rw [hexp]; omega
      · left; have := hA.psi_eq M; simp only [psi]; rw [hexp]; omega
      · right; exact (CommRel.swap w1 w2).trans (CommRel.mul hA hB)
    · left
      have := psi_lt_of_big hM hAB (ni_ann A (l + 1) l) (ni_ann B (l + 1 + ni A) l) hbig
      simp only [psi]; rw [hexp]; omega
    · left
      have := psi_lt_of_big hM hAB (ni_ann A (l + 1) l) (ni_ann B (l + 1 + ni A) l) hbig
      simp only [psi]; rw [hexp]; omega

/-- **Competitors are larger.**  A tree with the same annotated leaves as the canonical
annotation of `T` that admits a bijective labelling inducing these letters either has a strictly
larger potential or equals the canonical annotation up to commutativity. -/
theorem ann_unique (M : ℕ) (T : FreeMagma α) : ∀ (s p q : ℕ), ni T + 1 ≤ M →
    ∀ ŵ : FreeMagma (α × ℕ), leaves ŵ = leaves (ann T s p) →
      sc (tmap Prod.snd ŵ) (Ico s (s + ni T)) q ≠ 0 →
      psi M (ann T s p) < psi M ŵ ∨ CommRel ŵ (ann T s p) := by
  induction T using FreeMagma.rec with
  | of a =>
    intro s p q _ ŵ hl _
    right
    have hw : ŵ = FreeMagma.of (a, p) := eq_of_of_leaves (by simpa [ann, leaves] using hl)
    rw [hw]
    exact CommRel.refl _
  | mul x y ihx ihy =>
    intro s p q hM ŵ hl hs
    simp only [ni] at hM hs
    cases ŵ with
    | of c =>
      have := congrArg Multiset.card hl
      rw [card_leaves, card_leaves, ni_ann] at this
      simp [ni] at this
    | mul w1 w2 =>
      by_cases hxy : ni x ≤ ni y
      · have e : ann (FreeMagma.mul x y) s p
            = FreeMagma.mul (ann x (s + 1) s) (ann y (s + 1 + ni x) s) := by
          simp only [ann, hxy, ↓reduceIte]
        rw [e] at hl ⊢
        exact ann_unique_step M x y s hxy (by omega)
          (fun ŵ h1 h2 => ihx (s + 1) s s (by omega) ŵ h1 h2)
          (fun ŵ h1 h2 => ihy (s + 1 + ni x) s s (by omega) ŵ h1 h2)
          q w1 w2 hl hs
      · have hyx : ni y ≤ ni x := by omega
        have e : ann (FreeMagma.mul x y) s p
            = FreeMagma.mul (ann x (s + 1 + ni y) s) (ann y (s + 1) s) := by
          simp only [ann, hxy, ↓reduceIte]
        rw [e] at hl ⊢
        have hl' : leaves w1 + leaves w2
            = leaves (ann y (s + 1) s) + leaves (ann x (s + 1 + ni y) s) := by
          simp only [leaves] at hl; rw [hl, add_comm]
        have hs' : sc (FreeMagma.mul (tmap Prod.snd w1) (tmap Prod.snd w2))
            (Ico s (s + (ni y + ni x + 1))) q ≠ 0 := by
          rw [add_comm (ni y) (ni x)]; exact hs
        rcases ann_unique_step M y x s hyx (by omega)
          (fun ŵ h1 h2 => ihy (s + 1) s s (by omega) ŵ h1 h2)
          (fun ŵ h1 h2 => ihx (s + 1 + ni y) s s (by omega) ŵ h1 h2)
          q w1 w2 hl' hs' with h | h
        · left
          rw [(CommRel.swap (ann x (s + 1 + ni y) s) (ann y (s + 1) s)).psi_eq M]
          exact h
        · right
          exact h.trans (CommRel.swap _ _)

/-! ### The canonical tree has exactly one labelling -/

theorem Ico_decomp (s a b : ℕ) :
    Ico (s + 1) (s + 1 + a) ∪ Ico (s + 1 + a) (s + 1 + a + b) ∪ {s} = Ico s (s + (a + b + 1)) := by
  ext r
  simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
  omega

/-- One step of `sc_ann`, for the two children in canonical order. -/
theorem sc_ann_step (A B : FreeMagma α) (s q : ℕ) (hq : q ≤ s) (hAB : ni A ≤ ni B)
    (hA : sc (tmap Prod.snd (ann A (s + 1) s)) (Ico (s + 1) (s + 1 + ni A)) s = 1)
    (hB : sc (tmap Prod.snd (ann B (s + 1 + ni A) s))
      (Ico (s + 1 + ni A) (s + 1 + ni A + ni B)) s = 1) :
    sc (FreeMagma.mul (tmap Prod.snd (ann A (s + 1) s))
        (tmap Prod.snd (ann B (s + 1 + ni A) s)))
      (Ico s (s + (ni A + ni B + 1))) q = 1 := by
  set K := Ico s (s + (ni A + ni B + 1)) with hK
  set IA := Ico (s + 1) (s + 1 + ni A) with hIA
  set IB := Ico (s + 1 + ni A) (s + 1 + ni A + ni B) with hIB
  set tA := tmap Prod.snd (ann A (s + 1) s) with htA
  set tB := tmap Prod.snd (ann B (s + 1 + ni A) s) with htB
  have hdec : IA ∪ IB ∪ {s} = K := Ico_decomp s (ni A) (ni B)
  have hcK : K.card = ni tA + ni tB + 1 := by
    rw [hK, Nat.card_Ico, htA, htB, ni_tmap, ni_tmap, ni_ann, ni_ann]; omega
  -- the only contributing pair of label sets
  have key : ∀ A' B' : Finset ℕ, A' ∪ B' ∪ {s} = K → sc tA A' s ≠ 0 → sc tB B' s ≠ 0 →
      A' = IA ∧ B' = IB := by
    intro A' B' hU hx hy
    obtain ⟨hd, hsA, hsB, hcA, hcB, hAlt, hBlt⟩ := bij_of_parts hx hy hU hcK
    rw [htA, ni_tmap, ni_ann] at hcA
    rw [htB, ni_tmap, ni_ann] at hcB
    have hU' : A' ∪ B' = Ico (s + 1) (s + 1 + ni A + ni B) := by
      ext r
      constructor
      · intro hr
        have hrK : r ∈ A' ∪ B' ∪ {s} := Finset.mem_union_left _ hr
        rw [hU, hK, Finset.mem_Ico] at hrK
        have : s < r := by
          rcases Finset.mem_union.mp hr with h | h
          · exact hAlt r h
          · exact hBlt r h
        rw [Finset.mem_Ico]; omega
      · intro hr
        rw [Finset.mem_Ico] at hr
        have hrK : r ∈ A' ∪ B' ∪ {s} := by rw [hU, hK, Finset.mem_Ico]; omega
        simp only [Finset.mem_union, Finset.mem_singleton] at hrK
        rcases hrK with h | h
        · exact Finset.mem_union.mpr h
        · omega
    by_cases hb : ni B = 0
    · have ha : ni A = 0 := by omega
      rw [ha] at hcA; rw [hb] at hcB
      have e1 : A' = ∅ := Finset.card_eq_zero.mp hcA
      have e2 : B' = ∅ := Finset.card_eq_zero.mp hcB
      rw [e1, e2, hIA, hIB, ha, hb]
      simp
    · have hb' : 0 < ni B := Nat.pos_of_ne_zero hb
      have hcA' : A'.card = ni (ann A (s + 1) s) := by rw [ni_ann]; exact hcA
      have hcB' : B'.card = ni (ann B (s + 1 + ni A) s) := by rw [ni_ann]; exact hcB
      rcases child_cases hb' rfl hx hy hcA' hcB' hd hU' with
        ⟨eA, eB, _, _⟩ | ⟨_, eA, l2, _⟩ | hbig | hbig
      · exact ⟨eA, eB⟩
      · exfalso
        have hab : ni A = ni B := by
          have := congrArg Finset.card eA
          rw [Nat.card_Ico, hcA] at this
          omega
        have hpos : 0 < Multiset.card (leaves (ann B (s + 1 + ni A) s)) := by
          rw [card_leaves]; omega
        obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        have h1 := ann_second_ge (s + 1 + ni A) s hb' c hc
        rw [l2] at hc
        have h2 := ann_first_lt A s c hc
        omega
      · rw [ni_ann] at hbig; omega
      · rw [ni_ann] at hbig; omega
  have hsK : s ∈ K.filter (q ≤ ·) := by
    rw [Finset.mem_filter, hK, Finset.mem_Ico]; omega
  have hIAK : IA ∈ K.powerset := by
    rw [Finset.mem_powerset, ← hdec]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hIBK : IB ∈ K.powerset := by
    rw [Finset.mem_powerset, ← hdec]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  simp only [sc]
  rw [Finset.sum_eq_single_of_mem s hsK]
  · rw [Finset.sum_eq_single_of_mem IA hIAK]
    · rw [Finset.sum_eq_single_of_mem IB hIBK]
      · rw [hA, hB]; simp [hdec]
      · intro B' _ hB'
        by_contra hne
        split_ifs at hne with hU
        · exact hB' (key IA B' hU (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).2
        · exact hne rfl
    · intro A' _ hA'
      apply Finset.sum_eq_zero
      intro B' _
      by_contra hne
      split_ifs at hne with hU
      · exact hA' (key A' B' hU (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)).1
      · exact hne rfl
  · intro l hl hls
    rw [Finset.mem_filter, hK, Finset.mem_Ico] at hl
    apply Finset.sum_eq_zero
    intro A' _
    apply Finset.sum_eq_zero
    intro B' _
    by_contra hne
    split_ifs at hne with hU
    · have hsU : s ∈ A' ∪ B' ∪ {l} := by rw [hU, hK, Finset.mem_Ico]; omega
      simp only [Finset.mem_union, Finset.mem_singleton] at hsU
      rcases hsU with (h | h) | h
      · have := sc_ne_zero_le (left_ne_zero_of_mul hne) s h; omega
      · have := sc_ne_zero_le (right_ne_zero_of_mul hne) s h; omega
      · exact hls h.symm
    · exact hne rfl

/-- **The canonical labelling is the only one.** -/
theorem sc_ann (T : FreeMagma α) : ∀ (s p q : ℕ), (ni T = 0 → p = q) → (0 < ni T → q ≤ s) →
    sc (tmap Prod.snd (ann T s p)) (Ico s (s + ni T)) q = 1 := by
  induction T using FreeMagma.rec with
  | of a =>
    intro s p q h _
    simp [ann, tmap, sc, ni, h rfl]
  | mul x y ihx ihy =>
    intro s p q _ h
    have hq : q ≤ s := h (by simp [ni])
    simp only [ni]
    by_cases hxy : ni x ≤ ni y
    · have e : tmap Prod.snd (ann (FreeMagma.mul x y) s p)
          = FreeMagma.mul (tmap Prod.snd (ann x (s + 1) s))
            (tmap Prod.snd (ann y (s + 1 + ni x) s)) := by
        simp only [ann, hxy, ↓reduceIte, tmap]
      rw [e]
      exact sc_ann_step x y s q hq hxy
        (ihx (s + 1) s s (fun _ => rfl) (fun _ => by omega))
        (ihy (s + 1 + ni x) s s (fun _ => rfl) (fun _ => by omega))
    · have hyx : ni y ≤ ni x := by omega
      have e : tmap Prod.snd (ann (FreeMagma.mul x y) s p)
          = FreeMagma.mul (tmap Prod.snd (ann x (s + 1 + ni y) s))
            (tmap Prod.snd (ann y (s + 1) s)) := by
        simp only [ann, hxy, ↓reduceIte, tmap]
      rw [e, sc_commRel (CommRel.swap _ _), add_comm (ni x) (ni y)]
      exact sc_ann_step y x s q hq hyx
        (ihy (s + 1) s s (fun _ => rfl) (fun _ => by omega))
        (ihx (s + 1 + ni y) s s (fun _ => rfl) (fun _ => by omega))

end TruthMines.IdentityFreeDimension

module

public import TruthMines.Results.IdentityFreeDimension.Defs

@[expose] public section

/-!
# Basic facts about trees, annotations and exact-image counts
-/

namespace TruthMines.Results.IdentityFreeDimension

open Finset

variable {α β γ : Type*}

/-! ### Leaves, sizes, relabelling -/

theorem card_leaves (t : FreeMagma α) : Multiset.card (leaves t) = ni t + 1 := by
  induction t using FreeMagma.rec with
  | of a => simp [leaves, ni]
  | mul x y ihx ihy => simp only [leaves, ni, Multiset.card_add, ihx, ihy]; omega

theorem leaves_tmap (f : α → β) (t : FreeMagma α) : leaves (tmap f t) = (leaves t).map f := by
  induction t using FreeMagma.rec with
  | of a => simp [leaves, tmap]
  | mul x y ihx ihy => simp only [leaves, tmap, ihx, ihy, Multiset.map_add]

theorem ni_tmap (f : α → β) (t : FreeMagma α) : ni (tmap f t) = ni t := by
  induction t using FreeMagma.rec with
  | of a => rfl
  | mul x y ihx ihy => simp only [ni, tmap, ihx, ihy]

theorem psi_tmap (M : ℕ) (f : α → β) (t : FreeMagma α) : psi M (tmap f t) = psi M t := by
  induction t using FreeMagma.rec with
  | of a => rfl
  | mul x y ihx ihy => simp only [psi, tmap, ihx, ihy, ni_tmap]

theorem tmap_tmap (f : α → β) (g : β → γ) (t : FreeMagma α) :
    tmap g (tmap f t) = tmap (g ∘ f) t := by
  induction t using FreeMagma.rec with
  | of a => rfl
  | mul x y ihx ihy => simp only [tmap, ihx, ihy]

theorem tmap_congr {f g : α → β} {t : FreeMagma α} (h : ∀ a ∈ leaves t, f a = g a) :
    tmap f t = tmap g t := by
  induction t using FreeMagma.rec with
  | of a => simp only [tmap]; rw [h a (by simp [leaves])]
  | mul x y ihx ihy =>
    simp only [tmap]
    rw [ihx fun a ha => h a (by simp [leaves, ha]), ihy fun a ha => h a (by simp [leaves, ha])]

theorem tmap_id' {f : α → α} {t : FreeMagma α} (h : ∀ a ∈ leaves t, f a = a) : tmap f t = t := by
  induction t using FreeMagma.rec with
  | of a => simp only [tmap]; rw [h a (by simp [leaves])]
  | mul x y ihx ihy =>
    simp only [tmap]
    rw [ihx fun a ha => h a (by simp [leaves, ha]), ihy fun a ha => h a (by simp [leaves, ha])]

theorem eq_of_of_leaves {t : FreeMagma α} {a : α} (h : leaves t = {a}) : t = FreeMagma.of a := by
  cases t with
  | of b =>
    have : b = a := by simpa [leaves] using h
    rw [this]
  | mul x y =>
    have := congrArg Multiset.card h
    rw [card_leaves] at this
    simp [ni] at this

theorem cntGE_eq (m : ℕ) (t : FreeMagma ℕ) :
    cntGE m t = Multiset.countP (fun a => m ≤ a) (leaves t) := by
  induction t using FreeMagma.rec with
  | of a =>
    simp only [cntGE, leaves]
    rw [← Multiset.cons_zero, Multiset.countP_cons]
    simp
  | mul x y ihx ihy => simp only [cntGE, leaves, ihx, ihy, Multiset.countP_add]

theorem cntGE_eq_card {m : ℕ} {t : FreeMagma ℕ} (h : ∀ a ∈ leaves t, m ≤ a) :
    cntGE m t = ni t + 1 := by
  rw [cntGE_eq, ← card_leaves, Multiset.countP_eq_card]
  exact h

theorem cntGE_le (m : ℕ) (t : FreeMagma ℕ) : cntGE m t ≤ ni t + 1 := by
  rw [cntGE_eq, ← card_leaves]
  exact Multiset.countP_le_card _ _

/-! ### The potential -/

theorem psi_le {M : ℕ} (hM : 1 ≤ M) (t : FreeMagma α) : psi M t ≤ ni t * M ^ (ni t + 1) := by
  induction t using FreeMagma.rec with
  | of a => simp [psi, ni]
  | mul x y ihx ihy =>
    simp only [psi, ni]
    have h1 : M ^ (ni x + 1) ≤ M ^ (ni x + ni y + 1 + 1) :=
      Nat.pow_le_pow_right hM (by omega)
    have h2 : M ^ (ni y + 1) ≤ M ^ (ni x + ni y + 1 + 1) :=
      Nat.pow_le_pow_right hM (by omega)
    have h3 : ni x * M ^ (ni x + 1) ≤ ni x * M ^ (ni x + ni y + 1 + 1) :=
      Nat.mul_le_mul_left _ h1
    have h4 : ni y * M ^ (ni y + 1) ≤ ni y * M ^ (ni x + ni y + 1 + 1) :=
      Nat.mul_le_mul_left _ h2
    have h5 : (ni x + ni y + 1) * M ^ (ni x + ni y + 1 + 1)
        = M ^ (ni x + ni y + 2) + ni x * M ^ (ni x + ni y + 1 + 1)
          + ni y * M ^ (ni x + ni y + 1 + 1) := by ring
    omega

/-! ### The commutativity congruence -/

theorem CommRel.leaves_eq {t u : FreeMagma α} (h : CommRel t u) : leaves t = leaves u := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y => simp only [leaves, add_comm]
  | mul _ _ ih1 ih2 => simp only [leaves, ih1, ih2]

theorem CommRel.ni_eq {t u : FreeMagma α} (h : CommRel t u) : ni t = ni u := by
  have := congrArg Multiset.card h.leaves_eq
  rw [card_leaves, card_leaves] at this
  omega

theorem CommRel.psi_eq (M : ℕ) {t u : FreeMagma α} (h : CommRel t u) : psi M t = psi M u := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y => simp only [psi]; rw [add_comm (ni x) (ni y)]; omega
  | mul h1 h2 ih1 ih2 => simp only [psi, ih1, ih2, h1.ni_eq, h2.ni_eq]

theorem CommRel.tmap (f : α → β) {t u : FreeMagma α} (h : CommRel t u) :
    CommRel (tmap f t) (tmap f u) := by
  induction h with
  | refl t => exact CommRel.refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y => exact CommRel.swap _ _
  | mul _ _ ih1 ih2 => exact CommRel.mul ih1 ih2

/-- Evaluation in a commutative magma is constant on classes. -/
theorem CommRel.lift_eq {A : Type*} [CommMagma A] (f : α → A) {t u : FreeMagma α}
    (h : CommRel t u) : FreeMagma.lift f t = FreeMagma.lift f u := by
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap x y =>
    show FreeMagma.lift f (x * y) = FreeMagma.lift f (y * x)
    rw [map_mul, map_mul, mul_comm]
  | @mul x x' y y' _ _ ih1 ih2 =>
    show FreeMagma.lift f (x * y) = FreeMagma.lift f (x' * y')
    rw [map_mul, map_mul, ih1, ih2]

/-! ### The canonical annotation -/

theorem ni_ann (t : FreeMagma α) (s p : ℕ) : ni (ann t s p) = ni t := by
  induction t using FreeMagma.rec generalizing s p with
  | of a => rfl
  | mul x y ihx ihy =>
    simp only [ann]
    split_ifs <;> simp only [ni, ihx, ihy]

theorem psi_ann (M : ℕ) (t : FreeMagma α) (s p : ℕ) : psi M (ann t s p) = psi M t := by
  induction t using FreeMagma.rec generalizing s p with
  | of a => rfl
  | mul x y ihx ihy =>
    simp only [ann]
    split_ifs <;> simp only [psi, ihx, ihy, ni_ann]

theorem tmap_fst_ann (t : FreeMagma α) (s p : ℕ) : tmap Prod.fst (ann t s p) = t := by
  induction t using FreeMagma.rec generalizing s p with
  | of a => rfl
  | mul x y ihx ihy =>
    simp only [ann]
    split_ifs <;> simp only [tmap, ihx, ihy]

/-- Letters of the canonical annotation. -/
theorem ann_snd_mem (t : FreeMagma α) (s p : ℕ) :
    ∀ c ∈ leaves (ann t s p), (c.2 = p ∧ ni t = 0) ∨ (s ≤ c.2 ∧ c.2 < s + ni t) := by
  induction t using FreeMagma.rec generalizing s p with
  | of a =>
    intro c hc
    simp only [ann, leaves, Multiset.mem_singleton] at hc
    left; subst hc; exact ⟨rfl, rfl⟩
  | mul x y ihx ihy =>
    intro c hc
    right
    simp only [ann] at hc
    split_ifs at hc with hxy
    · simp only [leaves, Multiset.mem_add] at hc
      simp only [ni]
      rcases hc with hc | hc
      · rcases ihx (s + 1) s c hc with h | h <;> omega
      · rcases ihy (s + 1 + ni x) s c hc with h | h <;> omega
    · simp only [leaves, Multiset.mem_add] at hc
      simp only [ni]
      rcases hc with hc | hc
      · rcases ihx (s + 1 + ni y) s c hc with h | h <;> omega
      · rcases ihy (s + 1) s c hc with h | h <;> omega

/-! ### Exact-image counts -/

theorem sc_mul_ne_zero {x y : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ}
    (h : sc (FreeMagma.mul x y) K ρ ≠ 0) :
    ∃ l A B, l ∈ K ∧ ρ ≤ l ∧ A ∪ B ∪ {l} = K ∧ sc x A l ≠ 0 ∧ sc y B l ≠ 0 := by
  simp only [sc] at h
  obtain ⟨l, hl, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨A, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨B, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  rw [Finset.mem_filter] at hl
  split_ifs at h3 with hU
  · exact ⟨l, A, B, hl.1, hl.2, hU, left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩
  · exact absurd rfl h3

theorem sc_of_ne_zero {a : ℕ} {K : Finset ℕ} {ρ : ℕ} (h : sc (FreeMagma.of a) K ρ ≠ 0) :
    K = ∅ ∧ a = ρ := by
  simp only [sc] at h
  by_contra hc
  exact h (ite_eq_right_iff.mpr fun h' => absurd h' hc)

theorem sc_ne_zero_le {t : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ} (h : sc t K ρ ≠ 0) :
    ∀ q ∈ K, ρ ≤ q := by
  induction t using FreeMagma.rec generalizing K ρ with
  | of a => rw [(sc_of_ne_zero h).1]; simp
  | mul x y ihx ihy =>
    obtain ⟨l, A, B, _, hρ, hU, hx, hy⟩ := sc_mul_ne_zero h
    intro q hq
    rw [← hU] at hq
    simp only [Finset.mem_union, Finset.mem_singleton] at hq
    rcases hq with (hq | hq) | hq
    · exact hρ.trans (ihx hx q hq)
    · exact hρ.trans (ihy hy q hq)
    · rw [hq]; exact hρ

theorem sc_ne_zero_card_le {t : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ} (h : sc t K ρ ≠ 0) :
    K.card ≤ ni t := by
  induction t using FreeMagma.rec generalizing K ρ with
  | of a => rw [(sc_of_ne_zero h).1]; simp
  | mul x y ihx ihy =>
    obtain ⟨l, A, B, _, _, hU, hx, hy⟩ := sc_mul_ne_zero h
    have h1 := Finset.card_union_le (A ∪ B) {l}
    have h2 := Finset.card_union_le A B
    have h3 := ihx hx
    have h4 := ihy hy
    rw [hU, Finset.card_singleton] at h1
    simp only [ni]
    omega

theorem sc_ne_zero_letters {t : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ} (h : sc t K ρ ≠ 0) :
    ∀ a ∈ leaves t, a ∈ insert ρ K := by
  induction t using FreeMagma.rec generalizing K ρ with
  | of a =>
    intro b hb
    simp only [leaves, Multiset.mem_singleton] at hb
    rw [hb, (sc_of_ne_zero h).2]
    exact Finset.mem_insert_self _ _
  | mul x y ihx ihy =>
    obtain ⟨l, A, B, _, _, hU, hx, hy⟩ := sc_mul_ne_zero h
    intro a ha
    simp only [leaves, Multiset.mem_add] at ha
    apply Finset.mem_insert_of_mem
    rw [← hU]
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases ha with ha | ha
    · have := ihx hx a ha
      rw [Finset.mem_insert] at this
      tauto
    · have := ihy hy a ha
      rw [Finset.mem_insert] at this
      tauto

theorem sc_mul_ne_zero_letters {x y : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ}
    (h : sc (FreeMagma.mul x y) K ρ ≠ 0) : ∀ a ∈ leaves (FreeMagma.mul x y), a ∈ K := by
  obtain ⟨l, A, B, _, _, hU, hx, hy⟩ := sc_mul_ne_zero h
  intro a ha
  simp only [leaves, Multiset.mem_add] at ha
  rw [← hU]
  simp only [Finset.mem_union, Finset.mem_singleton]
  rcases ha with ha | ha
  · have := sc_ne_zero_letters hx a ha
    rw [Finset.mem_insert] at this
    tauto
  · have := sc_ne_zero_letters hy a ha
    rw [Finset.mem_insert] at this
    tauto

/-- Cardinality bookkeeping for a bijective labelling of a node: when the number of labels equals
the number of internal nodes, the label sets of the two children and the root label partition
`K`. -/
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

/-- A bijective labelling of a product node, decomposed at the root. -/
theorem sc_mul_ne_zero_bij {x y : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ}
    (h : sc (FreeMagma.mul x y) K ρ ≠ 0) (hc : K.card = ni x + ni y + 1) :
    ∃ l A B, l ∈ K ∧ ρ ≤ l ∧ A ∪ B ∪ {l} = K ∧ Disjoint A B ∧ l ∉ A ∧ l ∉ B ∧
      A.card = ni x ∧ B.card = ni y ∧ sc x A l ≠ 0 ∧ sc y B l ≠ 0 ∧
      (∀ q ∈ A, l < q) ∧ (∀ q ∈ B, l < q) := by
  obtain ⟨l, A, B, hl, hρ, hU, hx, hy⟩ := sc_mul_ne_zero h
  obtain ⟨hd, hlA, hlB, hcA, hcB, hAlt, hBlt⟩ := bij_of_parts hx hy hU hc
  exact ⟨l, A, B, hl, hρ, hU, hd, hlA, hlB, hcA, hcB, hx, hy, hAlt, hBlt⟩

theorem sc_commRel {t u : FreeMagma ℕ} (h : CommRel t u) (K : Finset ℕ) (ρ : ℕ) :
    sc t K ρ = sc u K ρ := by
  induction h generalizing K ρ with
  | refl t => rfl
  | symm _ ih => exact (ih K ρ).symm
  | trans _ _ ih1 ih2 => exact (ih1 K ρ).trans (ih2 K ρ)
  | swap x y =>
    simp only [sc]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.union_comm A B, mul_comm]
  | mul _ _ ih1 ih2 => simp only [sc, ih1, ih2]

/-- Leaves whose letter is at least `m` outnumber the labels that are at least `m`. -/
theorem sc_ne_zero_cntGE (m : ℕ) {t : FreeMagma ℕ} {K : Finset ℕ} {ρ : ℕ}
    (h : sc t K ρ ≠ 0) (hc : K.card = ni t) :
    (K.filter (m ≤ ·)).card + (if (K.filter (m ≤ ·)).Nonempty then 1 else 0) ≤ cntGE m t := by
  induction t using FreeMagma.rec generalizing K ρ with
  | of a => rw [(sc_of_ne_zero h).1]; simp
  | mul x y ihx ihy =>
    simp only [ni] at hc
    obtain ⟨l, A, B, hl, _, hU, hd, hlA, hlB, hcA, hcB, hx, hy, hA, hB⟩ :=
      sc_mul_ne_zero_bij h hc
    by_cases hml : m ≤ l
    · have hall : ∀ a ∈ leaves (FreeMagma.mul x y), m ≤ a := by
        intro a ha
        have haK := sc_mul_ne_zero_letters h a ha
        rw [← hU] at haK
        simp only [Finset.mem_union, Finset.mem_singleton] at haK
        rcases haK with (haK | haK) | haK
        · exact hml.trans (hA a haK).le
        · exact hml.trans (hB a haK).le
        · rw [haK]; exact hml
      rw [cntGE_eq_card hall]
      have hle : (K.filter (m ≤ ·)).card ≤ K.card := Finset.card_filter_le _ _
      simp only [ni]
      split_ifs <;> omega
    · have hKf : K.filter (m ≤ ·) = A.filter (m ≤ ·) ∪ B.filter (m ≤ ·) := by
        rw [← hU]
        ext q
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨(hq | hq) | hq, hmq⟩
          · exact Or.inl ⟨hq, hmq⟩
          · exact Or.inr ⟨hq, hmq⟩
          · exact absurd (hq ▸ hmq) hml
        · rintro (⟨hq, hmq⟩ | ⟨hq, hmq⟩)
          · exact ⟨Or.inl (Or.inl hq), hmq⟩
          · exact ⟨Or.inl (Or.inr hq), hmq⟩
      have hdf : Disjoint (A.filter (m ≤ ·)) (B.filter (m ≤ ·)) :=
        Finset.disjoint_filter_filter hd
      have hcard : (K.filter (m ≤ ·)).card
          = (A.filter (m ≤ ·)).card + (B.filter (m ≤ ·)).card := by
        rw [hKf, Finset.card_union_of_disjoint hdf]
      have h1 := ihx hx hcA
      have h2 := ihy hy hcB
      have hne : (K.filter (m ≤ ·)).Nonempty →
          (A.filter (m ≤ ·)).Nonempty ∨ (B.filter (m ≤ ·)).Nonempty := by
        rw [hKf]; exact Finset.union_nonempty.mp
      simp only [cntGE]
      have e1 : (if (K.filter (m ≤ ·)).Nonempty then 1 else 0)
          ≤ (if (A.filter (m ≤ ·)).Nonempty then 1 else 0)
            + (if (B.filter (m ≤ ·)).Nonempty then 1 else 0) := by
        by_cases hK : (K.filter (m ≤ ·)).Nonempty
        · rcases hne hK with hne | hne <;> simp [hK, hne]
        · simp [hK]
      generalize (if (K.filter (m ≤ ·)).Nonempty then 1 else 0) = iK at *
      generalize (if (A.filter (m ≤ ·)).Nonempty then 1 else 0) = iA at *
      generalize (if (B.filter (m ≤ ·)).Nonempty then 1 else 0) = iB at *
      omega

end TruthMines.Results.IdentityFreeDimension

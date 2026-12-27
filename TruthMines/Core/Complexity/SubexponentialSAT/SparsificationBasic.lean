module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! The weak-sunflower branching underlying the Impagliazzo–Paturi–Zane
sparsification theorem (JCSS 63 (2001), Theorem 1). The universe is an
arbitrary finite set of literals, so the same operations apply to
ordinary k-CNF formulas and to set cover. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

variable {X : Type*} [DecidableEq X]

abbrev ClauseFamily (X : Type*) := Finset (Finset X)

/-- A family with no clause subsumed by a different clause. -/
def IsAntichain (F : ClauseFamily X) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, a ⊆ b → a = b

/-- All assignments satisfying all of the clauses, represented by their
set of true literals. -/
def Covers (F : ClauseFamily X) (T : Finset X) : Prop :=
  ∀ s ∈ F, ∃ x ∈ s, x ∈ T

/-- Remove every non-minimal clause. -/
noncomputable def prune (F : ClauseFamily X) : ClauseFamily X :=
  F.filter fun s => ¬∃ t ∈ F, t ⊂ s

lemma prune_subset (F : ClauseFamily X) : prune F ⊆ F := filter_subset _ _

theorem prune_antichain (F : ClauseFamily X) : IsAntichain (prune F) := by
  intro a ha b hb hab
  by_contra hne
  exact (mem_filter.mp hb).2 ⟨a, (mem_filter.mp ha).1, ⟨hab, fun hba => hne (Subset.antisymm hab hba)⟩⟩

/-- Every original clause contains one of the retained minimal clauses. -/
theorem exists_pruned_subset {F : ClauseFamily X} {s : Finset X} (hs : s ∈ F) :
    ∃ t ∈ prune F, t ⊆ s := by
  classical
  let G := F.filter fun t => t ⊆ s
  obtain ⟨t, ht, hm⟩ := G.exists_min_image Finset.card ⟨s, mem_filter.mpr ⟨hs, Subset.refl _⟩⟩
  have ht' := mem_filter.mp ht
  refine ⟨t, mem_filter.mpr ⟨ht'.1, ?_⟩, ht'.2⟩
  rintro ⟨u, hu, hus⟩
  exact (Finset.card_lt_card hus).not_ge
    (hm u (mem_filter.mpr ⟨hu, hus.le.trans ht'.2⟩))

theorem covers_prune_iff (F : ClauseFamily X) (T : Finset X) :
    Covers (prune F) T ↔ Covers F T := by
  constructor
  · intro h s hs
    obtain ⟨t, ht, hts⟩ := exists_pruned_subset hs
    obtain ⟨x, hx, hxT⟩ := h t ht
    exact ⟨x, hts hx, hxT⟩
  · intro h s hs
    exact h s (prune_subset F hs)

/-- Supersets of at least one clause. A branch strengthens this upward
closure, and pruning leaves it unchanged. -/
noncomputable def upwardClosure [Fintype X] (F : ClauseFamily X) : ClauseFamily X :=
  univ.filter fun s => ∃ t ∈ F, t ⊆ s

theorem upwardClosure_prune [Fintype X] (F : ClauseFamily X) :
    upwardClosure (prune F) = upwardClosure F := by
  ext s
  simp only [upwardClosure, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, hts⟩
    exact ⟨t, prune_subset F ht, hts⟩
  · rintro ⟨t, ht, hts⟩
    obtain ⟨u, hu, hut⟩ := exists_pruned_subset ht
    exact ⟨u, hu, hut.trans hts⟩

theorem upwardClosure_mono [Fintype X] {F G : ClauseFamily X} (h : F ⊆ G) :
    upwardClosure F ⊆ upwardClosure G := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ _, ⟨t, h ht, hts⟩⟩

/-- Candidate flower: all j-element clauses containing the nonempty
heart H, whose removal gives petals of size i. The heart need not be
their exact intersection, since extending a common heart would only
trigger an earlier petal size. -/
noncomputable def flowerClauses (F : ClauseFamily X) (j : ℕ) (H : Finset X) : ClauseFamily X :=
  F.filter fun s => s.card = j ∧ H ⊆ s

structure Flower (F : ClauseFamily X) (threshold : ℕ → ℕ) where
  heart : Finset X
  j : ℕ
  i : ℕ
  heart_nonempty : heart.Nonempty
  petal_pos : 0 < i
  size_eq : j = heart.card + i
  many : threshold i ≤ (flowerClauses F j heart).card

variable {F : ClauseFamily X} {threshold : ℕ → ℕ}

/-- Remove the common heart from all clauses in the chosen flower. -/
noncomputable def Flower.petals (w : Flower F threshold) : ClauseFamily X :=
  (flowerClauses F w.j w.heart).image (fun s => s \ w.heart)

lemma Flower.petal_source (w : Flower F threshold) {p : Finset X} (hp : p ∈ w.petals) :
    ∃ s ∈ F, w.heart ⊆ s ∧ s.card = w.j ∧ p = s \ w.heart := by
  obtain ⟨s, hs, hsp⟩ := mem_image.mp hp
  have hh := mem_filter.mp hs
  exact ⟨s, hh.1, hh.2.2, hh.2.1, hsp.symm⟩

theorem Flower.petal_card (w : Flower F threshold) {p : Finset X} (hp : p ∈ w.petals) :
    p.card = w.i := by
  obtain ⟨s, hs, hH, hc, rfl⟩ := w.petal_source hp
  rw [card_sdiff_of_subset hH, hc, w.size_eq]
  omega

theorem Flower.petal_disjoint (w : Flower F threshold) {p : Finset X} (hp : p ∈ w.petals) :
    Disjoint p w.heart := by
  obtain ⟨s, hs, hH, hc, rfl⟩ := w.petal_source hp
  exact Finset.sdiff_disjoint

theorem Flower.petals_card (w : Flower F threshold) :
    w.petals.card = (flowerClauses F w.j w.heart).card := by
  unfold Flower.petals
  apply Finset.card_image_of_injOn
  intro s hs t ht he
  have hH₁ := (mem_filter.mp hs).2.2
  have hH₂ := (mem_filter.mp ht).2.2
  change s \ w.heart = t \ w.heart at he
  rw [← Finset.union_sdiff_of_subset hH₁, ← Finset.union_sdiff_of_subset hH₂, he]

theorem Flower.petal_many (w : Flower F threshold) : threshold w.i ≤ w.petals.card :=
  w.petals_card ▸ w.many

/-- A heart is a proper subset of some original clause, provided the
chosen threshold is positive. -/
theorem Flower.heart_source (w : Flower F threshold) (hpos : 0 < threshold w.i) :
    ∃ s ∈ F, w.heart ⊂ s := by
  obtain ⟨s, hs⟩ := card_pos.mp (lt_of_lt_of_le hpos w.many)
  have hh := mem_filter.mp hs
  refine ⟨s, hh.1, ⟨hh.2.2, ?_⟩⟩
  intro h
  have he := Subset.antisymm hh.2.2 h
  have hcard := congrArg Finset.card he
  have hs := hh.2.1
  have hw := w.size_eq
  have hp := w.petal_pos
  omega

theorem Flower.petal_proper_source (w : Flower F threshold) {p : Finset X} (hp : p ∈ w.petals) :
    ∃ s ∈ F, p ⊂ s := by
  obtain ⟨s, hs, hH, hc, he⟩ := w.petal_source hp
  refine ⟨s, hs, ⟨he ▸ sdiff_subset, ?_⟩⟩
  intro hh
  have hcard := Finset.card_le_card hh
  rw [hc, w.petal_card hp, w.size_eq] at hcard
  have := w.heart_nonempty.card_pos
  omega

/-- The two ordinary decision branches and their intersection, used
with a minus sign for exact counting. -/
inductive FlowerBranch
  | heart
  | petals
  | both
  deriving DecidableEq

noncomputable def Flower.added (w : Flower F threshold) : FlowerBranch → ClauseFamily X
  | .heart => {w.heart}
  | .petals => w.petals
  | .both => insert w.heart w.petals

/-- Branch with genuinely strengthened clauses, then prune supersets. -/
noncomputable def Flower.child (w : Flower F threshold) (b : FlowerBranch) : ClauseFamily X :=
  prune (F ∪ w.added b)

theorem Flower.added_proper_source (w : Flower F threshold) (hpos : 0 < threshold w.i)
    (b : FlowerBranch) {a : Finset X} (ha : a ∈ w.added b) : ∃ s ∈ F, a ⊂ s := by
  cases b with
  | heart =>
      have he : a = w.heart := by simpa [Flower.added] using ha
      subst a
      exact w.heart_source hpos
  | petals => exact w.petal_proper_source ha
  | both =>
      rcases mem_insert.mp ha with rfl | hh
      · exact w.heart_source hpos
      · exact w.petal_proper_source hh

theorem Flower.added_nonempty_clause (w : Flower F threshold) (b : FlowerBranch)
    {a : Finset X} (ha : a ∈ w.added b) : a.Nonempty := by
  have hp (p : Finset X) (hp : p ∈ w.petals) : p.Nonempty :=
    card_pos.mp (w.petal_card hp ▸ w.petal_pos)
  cases b with
  | heart =>
      have he : a = w.heart := by simpa [Flower.added] using ha
      exact he ▸ w.heart_nonempty
  | petals => exact hp a ha
  | both =>
      rcases mem_insert.mp ha with rfl | hp'
      · exact w.heart_nonempty
      · exact hp a hp'

theorem Flower.added_antichain (w : Flower F threshold) (b : FlowerBranch) :
    IsAntichain (w.added b) := by
  have hpp (a b : Finset X) (ha : a ∈ w.petals) (hb : b ∈ w.petals) (hab : a ⊆ b) :
      a = b := Finset.eq_of_subset_of_card_le hab (by rw [w.petal_card ha, w.petal_card hb])
  have hhp (a : Finset X) (ha : a ∈ w.petals) : ¬w.heart ⊆ a := by
    intro h
    obtain ⟨x, hx⟩ := w.heart_nonempty
    exact Finset.disjoint_left.mp (w.petal_disjoint ha) (h hx) hx
  have hph (a : Finset X) (ha : a ∈ w.petals) : ¬a ⊆ w.heart := by
    intro h
    obtain ⟨x, hx⟩ := card_pos.mp (w.petal_card ha ▸ w.petal_pos)
    exact Finset.disjoint_left.mp (w.petal_disjoint ha) hx (h hx)
  intro a ha b' hb hab
  cases b with
  | heart =>
      simp [Flower.added] at ha hb
      rw [ha, hb]
  | petals => exact hpp a b' ha hb hab
  | both =>
      rcases mem_insert.mp ha with rfl | ha
      · rcases mem_insert.mp hb with rfl | hb
        · rfl
        · exact (hhp b' hb hab).elim
      · rcases mem_insert.mp hb with rfl | hb
        · exact (hph a ha hab).elim
        · exact hpp a b' ha hb hab

/-- Each new clause is genuinely new relative to the current antichain,
and hence none of the old clauses can subsume it. -/
theorem Flower.added_not_subsumed (w : Flower F threshold) (hF : IsAntichain F)
    (hpos : 0 < threshold w.i) (b : FlowerBranch) {a : Finset X} (ha : a ∈ w.added b) :
    ¬∃ s ∈ F, s ⊆ a := by
  rintro ⟨t, ht, hta⟩
  obtain ⟨s, hs, has⟩ := w.added_proper_source hpos b ha
  have he := hF t ht s hs (hta.trans has.le)
  exact has.2 (he ▸ hta)

/-- New clauses survive pruning. This is also true of the intersection
branch, because the nonempty heart is disjoint from every petal. -/
theorem Flower.added_subset_child (w : Flower F threshold) (hF : IsAntichain F)
    (hpos : 0 < threshold w.i) (b : FlowerBranch) :
    w.added b ⊆ w.child b := by
  intro a ha
  refine mem_filter.mpr ⟨mem_union_right _ ha, ?_⟩
  rintro ⟨s, hs, hsa⟩
  rcases mem_union.mp hs with hs | hs
  · exact w.added_not_subsumed hF hpos b ha ⟨s, hs, hsa.le⟩
  · have he := w.added_antichain b s hs a ha hsa.le
    exact hsa.2 (he ▸ Subset.refl _)

/-- Every branch adds a new point to the upward closure when the
threshold is positive. This provides a finite recursion measure. -/
theorem Flower.upwardClosure_ssubset [Fintype X] (w : Flower F threshold)
    (hF : IsAntichain F) (hpos : 0 < threshold w.i) (b : FlowerBranch) :
    upwardClosure F ⊂ upwardClosure (w.child b) := by
  have hsub : upwardClosure F ⊆ upwardClosure (w.child b) := by
    rw [Flower.child, upwardClosure_prune]
    exact upwardClosure_mono subset_union_left
  refine ⟨hsub, ?_⟩
  intro hrev
  have hn : (w.added b).Nonempty := by
    cases b with
    | heart | both => simp [Flower.added]
    | petals => exact card_pos.mp (lt_of_lt_of_le hpos w.petal_many)
  obtain ⟨a, ha⟩ := hn
  have hac : a ∈ upwardClosure (w.child b) :=
    mem_filter.mpr ⟨mem_univ _, ⟨a, w.added_subset_child hF hpos b ha, Subset.refl _⟩⟩
  exact w.added_not_subsumed hF hpos b ha (mem_filter.mp (hrev hac)).2

/-- One of the heart and petal branches accepts every accepted input,
and each branch is a restriction of the original family. -/
theorem Flower.covers_branch_iff (w : Flower F threshold) (T : Finset X) :
    Covers F T ↔ Covers (w.child .heart) T ∨ Covers (w.child .petals) T := by
  simp only [Flower.child, covers_prune_iff, Flower.added]
  constructor
  · intro h
    by_cases hh : ∃ x ∈ w.heart, x ∈ T
    · apply Or.inl
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact h a ha
      · have he : a = w.heart := mem_singleton.mp ha
        simpa [he] using hh
    · apply Or.inr
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact h a ha
      · obtain ⟨s, hs, hH, hc, he⟩ := w.petal_source ha
        obtain ⟨x, hx, hxT⟩ := h s hs
        refine ⟨x, ?_, hxT⟩
        rw [he]
        exact mem_sdiff.mpr ⟨hx, fun hxH => hh ⟨x, hxH, hxT⟩⟩
  · rintro (h | h) s hs
    · exact h s (mem_union_left _ hs)
    · exact h s (mem_union_left _ hs)

/-- The third branch is precisely the intersection of the first two.
This permits signed inclusion-exclusion for exact counting, without
assuming that the two decision branches are disjoint. -/
theorem Flower.covers_both_iff (w : Flower F threshold) (T : Finset X) :
    Covers (w.child .both) T ↔ Covers (w.child .heart) T ∧ Covers (w.child .petals) T := by
  simp only [Flower.child, covers_prune_iff, Flower.added]
  unfold Covers
  constructor
  · intro h
    constructor
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · exact h s (mem_union_left _ hs)
      · have he := mem_singleton.mp hs
        subst s
        exact h _ (mem_union_right _ (mem_insert_self _ _))
    · intro s hs
      rcases mem_union.mp hs with hs | hs
      · exact h s (mem_union_left _ hs)
      · exact h s (mem_union_right _ (mem_insert_of_mem hs))
  · rintro ⟨h1, h2⟩ s hs
    rcases mem_union.mp hs with hs | hs
    · exact h1 s (mem_union_left _ hs)
    · rcases mem_insert.mp hs with rfl | hs
      · exact h1 _ (mem_union_right _ (mem_singleton_self _))
      · exact h2 s (mem_union_right _ hs)

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

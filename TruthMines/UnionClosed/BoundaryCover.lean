import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Cover
import Mathlib.Order.Irreducible

/-!
# Boundary-Cover Injection and Lattice Formulation of Frankl's Union-Closed Sets Conjecture

In the lattice-theoretic formulation of Frankl's union-closed sets conjecture (Poonen 1992;
Abe–Nakano 2000; Reinhold 2000; Czédli–Schmidt 2008; Bruhn–Schaudt 2015), a finite lattice `L`
with `2 ≤ |L|` satisfies Frankl's bound if there exists a join-irreducible element `j ∈ J(L)`
(`SupIrred j`) whose principal upper filter `↑j = {x ∈ L : j ≤ x}` has size at most `|L| / 2`.

Classical lattice proofs (Abe–Nakano 2000; Reinhold 2000) look for a join-irreducible `j` in the
pointwise cover-complement subset
`D(L) = {j ∈ L : ∀ x ≥ j, ∃ y ⋖ x, ¬ j ≤ y}`.
However, `J(L) ∩ D(L)` can be empty even in finite join-distributive (antimatroid) upper
semimodular lattices (see `certificates/frankl-union-closed`).

This module proves the strictly more general **Global Boundary-Cover Injection Theorem**:
for *any* element `j : L`, the bottom-endpoint projection `(y, x) ↦ y` on the boundary covering
edges `∂(↑j) = {(y, x) ∈ L × L : y ⋖ x ∧ j ≤ x ∧ ¬ j ≤ y}` is globally injective into
`L \ ↑j` (with inverse recovery `x = y ⊔ j`). Consequently,
`|∂(↑j)| ≤ |L| - |↑j|`,
so the *averaged* boundary-cover inequality `|↑j| ≤ |∂(↑j)|` (requiring at least one boundary
lower cover *on average* across `x ∈ ↑j`, rather than pointwise for every `x ∈ ↑j`) suffices to
establish `2 * |↑j| ≤ |L|`, and any positive-weight inequality
`∑ j ∈ J(L), w j * |↑j| ≤ ∑ j ∈ J(L), w j * |∂(↑j)|` yields a join-irreducible `j ∈ J(L)` with
`2 * |↑j| ≤ |L|`. We also formalize the exact dual-order-ideal embedding `ℱ(L)` into union-closed
set families.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosed

open scoped BigOperators Classical

/-- Along any boundary covering edge `y ⋖ x` with `j ≤ x` and `¬ j ≤ y`, joining `y` with `j`
recovers `x` uniquely. -/
lemma sup_eq_of_covBy_of_le_of_not_le {L : Type*} [SemilatticeSup L] {j y x : L}
    (hcov : y ⋖ x) (hjx : j ≤ x) (hjy : ¬ j ≤ y) : y ⊔ j = x := by
  rcases hcov.eq_or_eq le_sup_left (sup_le hcov.le hjx) with h | h
  · exfalso
    apply hjy
    calc
      j ≤ y ⊔ j := le_sup_right
      _ = y := h
  · exact h

section BoundaryInjection

variable {L : Type*} [SemilatticeSup L] [Fintype L]

/-- The principal upper filter `↑j = {x ∈ L : j ≤ x}` as a `Finset`. -/
noncomputable def upperFilter (j : L) : Finset L :=
  Finset.univ.filter (fun x => j ≤ x)

/-- The complement `L \ ↑j = {y ∈ L : ¬ j ≤ y}` as a `Finset`. -/
noncomputable def complUpperFilter (j : L) : Finset L :=
  Finset.univ.filter (fun y => ¬ j ≤ y)

/-- The boundary covering edges `∂(↑j) = {(y, x) ∈ L × L : y ⋖ x ∧ j ≤ x ∧ ¬ j ≤ y}`. -/
noncomputable def boundaryCovers (j : L) : Finset (L × L) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 ⋖ p.2 ∧ j ≤ p.2 ∧ ¬ j ≤ p.1)

/-- The set `J(L)` of join-irreducible elements (`SupIrred`) of `L` as a `Finset`. -/
noncomputable def supIrredFinset (L : Type*) [SemilatticeSup L] [Fintype L] : Finset L :=
  Finset.univ.filter SupIrred

@[simp]
lemma mem_upperFilter {j x : L} : x ∈ upperFilter j ↔ j ≤ x := by
  simp [upperFilter]

@[simp]
lemma mem_complUpperFilter {j y : L} : y ∈ complUpperFilter j ↔ ¬ j ≤ y := by
  simp [complUpperFilter]

@[simp]
lemma mem_boundaryCovers {j : L} {p : L × L} :
    p ∈ boundaryCovers j ↔ p.1 ⋖ p.2 ∧ j ≤ p.2 ∧ ¬ j ≤ p.1 := by
  simp [boundaryCovers]

@[simp]
lemma mem_supIrredFinset {j : L} : j ∈ supIrredFinset L ↔ SupIrred j := by
  simp [supIrredFinset]

lemma card_upperFilter_add_card_complUpperFilter (j : L) :
    (upperFilter j).card + (complUpperFilter j).card = Fintype.card L := by
  unfold upperFilter complUpperFilter
  rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- Global injectivity of the bottom-endpoint projection `(y, x) ↦ y` on `∂(↑j)`. -/
lemma fst_injOn_boundaryCovers (j : L) :
    Set.InjOn Prod.fst (boundaryCovers j : Set (L × L)) := by
  intro p₁ hp₁ p₂ hp₂ hfst
  rw [Finset.mem_coe, mem_boundaryCovers] at hp₁ hp₂
  have h1 : p₁.1 ⊔ j = p₁.2 := sup_eq_of_covBy_of_le_of_not_le hp₁.1 hp₁.2.1 hp₁.2.2
  have h2 : p₂.1 ⊔ j = p₂.2 := sup_eq_of_covBy_of_le_of_not_le hp₂.1 hp₂.2.1 hp₂.2.2
  ext
  · exact hfst
  · rw [← h1, ← h2, hfst]

/-- Global Boundary-Cover Inequality: `|∂(↑j)| ≤ |L \ ↑j|`. -/
theorem card_boundaryCovers_le_complUpperFilter (j : L) :
    (boundaryCovers j).card ≤ (complUpperFilter j).card := by
  calc
    (boundaryCovers j).card = ((boundaryCovers j).image Prod.fst).card :=
      (Finset.card_image_of_injOn (fst_injOn_boundaryCovers j)).symm
    _ ≤ (complUpperFilter j).card := by
      apply Finset.card_le_card
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      rw [mem_complUpperFilter]
      exact (mem_boundaryCovers.mp hp).2.2

theorem card_boundaryCovers_add_card_upperFilter_le (j : L) :
    (boundaryCovers j).card + (upperFilter j).card ≤ Fintype.card L := by
  have h := Nat.add_le_add_right (card_boundaryCovers_le_complUpperFilter j) (upperFilter j).card
  rw [Nat.add_comm (complUpperFilter j).card, card_upperFilter_add_card_complUpperFilter] at h
  exact h

/-- **Averaged Boundary-Cover Criterion**: if `|↑j| ≤ |∂(↑j)|`, then `2 * |↑j| ≤ |L|`. -/
theorem two_mul_card_upperFilter_le_of_le_boundaryCovers {j : L}
    (h : (upperFilter j).card ≤ (boundaryCovers j).card) :
    2 * (upperFilter j).card ≤ Fintype.card L := by
  have hsum := card_boundaryCovers_add_card_upperFilter_le j
  omega

/-- Classical pointwise `D(L)` criterion (Abe–Nakano 2000; Reinhold 2000) recovered as the
special case where every fiber of `∂(↑j) → ↑j` is nonempty. -/
lemma card_upperFilter_le_boundaryCovers_of_forall_exists_covBy {j : L}
    (h : ∀ x : L, j ≤ x → ∃ y : L, y ⋖ x ∧ ¬ j ≤ y) :
    (upperFilter j).card ≤ (boundaryCovers j).card := by
  choose f hf using fun (x : {x : L // x ∈ upperFilter j}) =>
    h x.1 (mem_upperFilter.mp x.2)
  let g : L → L × L := fun x =>
    if hx : x ∈ upperFilter j then (f ⟨x, hx⟩, x) else (x, x)
  have hg_snd : ∀ x : L, (g x).2 = x := by
    intro x
    dsimp [g]
    split_ifs <;> rfl
  have hg_inj : Set.InjOn g (upperFilter j : Set L) := by
    intro x₁ _ x₂ _ heq
    have := congrArg Prod.snd heq
    rwa [hg_snd x₁, hg_snd x₂] at this
  have hg_sub : (upperFilter j).image g ⊆ boundaryCovers j := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    simp only [g, hx, ↓reduceDIte, mem_boundaryCovers]
    exact ⟨(hf ⟨x, hx⟩).1, mem_upperFilter.mp hx, (hf ⟨x, hx⟩).2⟩
  calc
    (upperFilter j).card = ((upperFilter j).image g).card :=
      (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ (boundaryCovers j).card := Finset.card_le_card hg_sub

theorem two_mul_card_upperFilter_le_of_forall_exists_covBy {j : L}
    (h : ∀ x : L, j ≤ x → ∃ y : L, y ⋖ x ∧ ¬ j ≤ y) :
    2 * (upperFilter j).card ≤ Fintype.card L :=
  two_mul_card_upperFilter_le_of_le_boundaryCovers
    (card_upperFilter_le_boundaryCovers_of_forall_exists_covBy h)

/-- **Weighted Double-Counting Criterion**: if a nonnegative weight `w` on `J(L)` with positive
support satisfies `∑ j ∈ J(L), w j * |↑j| ≤ ∑ j ∈ J(L), w j * |∂(↑j)|`, then some join-irreducible
`j ∈ J(L)` satisfies `2 * |↑j| ≤ |L|`. -/
theorem exists_supIrred_two_mul_card_upperFilter_le_of_weighted_sum
    (w : L → ℝ)
    (hw_nonneg : ∀ j ∈ supIrredFinset L, 0 ≤ w j)
    (hw_pos : ∃ j ∈ supIrredFinset L, 0 < w j)
    (hsum :
      ∑ j ∈ supIrredFinset L, w j * ((upperFilter j).card : ℝ) ≤
        ∑ j ∈ supIrredFinset L, w j * ((boundaryCovers j).card : ℝ)) :
    ∃ j : L, SupIrred j ∧ 2 * (upperFilter j).card ≤ Fintype.card L := by
  by_contra hcontra
  push Not at hcontra
  have hstrict_or_zero :
      ∀ j ∈ supIrredFinset L,
        w j * ((boundaryCovers j).card : ℝ) ≤ w j * ((upperFilter j).card : ℝ) := by
    intro j hj
    have hj_irred : SupIrred j := mem_supIrredFinset.mp hj
    have hlt_2 : Fintype.card L < 2 * (upperFilter j).card := hcontra j hj_irred
    have hbd_lt : (boundaryCovers j).card < (upperFilter j).card := by
      by_contra hge
      have hle : (upperFilter j).card ≤ (boundaryCovers j).card := Nat.le_of_not_lt hge
      have := two_mul_card_upperFilter_le_of_le_boundaryCovers hle
      omega
    have hbd_le_real : ((boundaryCovers j).card : ℝ) ≤ ((upperFilter j).card : ℝ) := by
      exact_mod_cast le_of_lt hbd_lt
    exact mul_le_mul_of_nonneg_left hbd_le_real (hw_nonneg j hj)
  rcases hw_pos with ⟨j₀, hj₀_mem, hj₀_pos⟩
  have hj₀_irred : SupIrred j₀ := mem_supIrredFinset.mp hj₀_mem
  have hbd₀_lt : (boundaryCovers j₀).card < (upperFilter j₀).card := by
    by_contra hge
    have := two_mul_card_upperFilter_le_of_le_boundaryCovers (Nat.le_of_not_lt hge)
    have := hcontra j₀ hj₀_irred
    omega
  have hj₀_strict :
      w j₀ * ((boundaryCovers j₀).card : ℝ) < w j₀ * ((upperFilter j₀).card : ℝ) := by
    apply mul_lt_mul_of_pos_left _ hj₀_pos
    exact_mod_cast hbd₀_lt
  have hsum_lt :
      ∑ j ∈ supIrredFinset L, w j * ((boundaryCovers j).card : ℝ) <
        ∑ j ∈ supIrredFinset L, w j * ((upperFilter j).card : ℝ) :=
    Finset.sum_lt_sum hstrict_or_zero ⟨j₀, hj₀_mem, hj₀_strict⟩
  exact not_lt_of_ge hsum hsum_lt

end BoundaryInjection

/-! ### Finite Join-Irreducible Representation and Dual-Order-Ideal Union-Closed Family -/

section LatticeToUnionClosed

variable {L : Type*} [Lattice L] [OrderBot L] [Fintype L]

/-- Every element `x` of a finite lattice with `⊥` is the join of the join-irreducible elements
below `x`. -/
lemma sup_supIrred_le_eq (x : L) :
    ((supIrredFinset L).filter (fun j => j ≤ x)).sup id = x := by
  let downCard : L → ℕ := fun z => (Finset.univ.filter (fun u : L => u ≤ z)).card
  suffices ∀ n : ℕ, ∀ z : L, downCard z = n →
      ((supIrredFinset L).filter (fun j => j ≤ z)).sup id = z by
    exact this (downCard x) x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hzn
    by_cases hzbot : z = ⊥
    · subst hzbot
      have hempty : (supIrredFinset L).filter (fun j : L => j ≤ ⊥) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hle
        have hj_irred : SupIrred j := mem_supIrredFinset.mp hj
        apply hj_irred.1
        rw [le_bot_iff.mp hle]
        exact isMin_bot
      rw [hempty]
      simp
    · by_cases hzirr : SupIrred z
      · apply le_antisymm
        · exact Finset.sup_le (fun j hj => (Finset.mem_filter.mp hj).2)
        · have hzmem : z ∈ (supIrredFinset L).filter (fun j => j ≤ z) := by
            rw [Finset.mem_filter, mem_supIrredFinset]
            exact ⟨hzirr, le_rfl⟩
          exact Finset.le_sup (f := id) hzmem
      · have hnotmin : ¬ IsMin z := by
          intro hmin
          exact hzbot (le_bot_iff.mp (hmin bot_le))
        have hnot : ¬ ∀ ⦃b c : L⦄, b ⊔ c = z → b = z ∨ c = z := fun hall => hzirr ⟨hnotmin, hall⟩
        push Not at hnot
        rcases hnot with ⟨b, c, hbc, hbz, hcz⟩
        have hblt : b < z := lt_of_le_of_ne (hbc ▸ le_sup_left) hbz
        have hclt : c < z := lt_of_le_of_ne (hbc ▸ le_sup_right) hcz
        have hb_card : downCard b < n := by
          rw [← hzn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu => ?_, ?_⟩
          · rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, le_trans hu.2 hblt.le⟩
          · intro heq
            have hzm : z ∈ Finset.univ.filter (fun u : L => u ≤ z) := by simp
            rw [← heq, Finset.mem_filter] at hzm
            exact not_le_of_gt hblt hzm.2
        have hc_card : downCard c < n := by
          rw [← hzn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun u hu => ?_, ?_⟩
          · rw [Finset.mem_filter] at hu ⊢
            exact ⟨hu.1, le_trans hu.2 hclt.le⟩
          · intro heq
            have hzm : z ∈ Finset.univ.filter (fun u : L => u ≤ z) := by simp
            rw [← heq, Finset.mem_filter] at hzm
            exact not_le_of_gt hclt hzm.2
        have ihb := ih (downCard b) hb_card b rfl
        have ihc := ih (downCard c) hc_card c rfl
        apply le_antisymm
        · exact Finset.sup_le (fun j hj => (Finset.mem_filter.mp hj).2)
        · calc
            z = b ⊔ c := hbc.symm
            _ = ((supIrredFinset L).filter (fun j => j ≤ b)).sup id ⊔
                ((supIrredFinset L).filter (fun j => j ≤ c)).sup id := by
              rw [ihb, ihc]
            _ ≤ ((supIrredFinset L).filter (fun j => j ≤ z)).sup id := by
              apply sup_le
              · apply Finset.sup_mono
                intro j hj
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, le_trans hj.2 hblt.le⟩
              · apply Finset.sup_mono
                intro j hj
                rw [Finset.mem_filter] at hj ⊢
                exact ⟨hj.1, le_trans hj.2 hclt.le⟩

/-- The dual-order-ideal representation `T(x) = {j ∈ J(L) : ¬ j ≤ x}` of an element `x ∈ L`. -/
noncomputable def dualOrderIdeal (x : L) : Finset L :=
  (supIrredFinset L).filter (fun j => ¬ j ≤ x)

lemma dualOrderIdeal_injective : Function.Injective (dualOrderIdeal (L := L)) := by
  intro x y hxy
  have hfilter_eq :
      (supIrredFinset L).filter (fun j => j ≤ x) =
        (supIrredFinset L).filter (fun j => j ≤ y) := by
    ext j
    simp only [Finset.mem_filter, mem_supIrredFinset]
    constructor <;> intro ⟨hj, hle⟩
    · refine ⟨hj, ?_⟩
      by_contra hnot
      have hjmem : j ∈ dualOrderIdeal y := by
        simp [dualOrderIdeal, hj, hnot]
      rw [← hxy] at hjmem
      simp [dualOrderIdeal] at hjmem
      exact hjmem.2 hle
    · refine ⟨hj, ?_⟩
      by_contra hnot
      have hjmem : j ∈ dualOrderIdeal x := by
        simp [dualOrderIdeal, hj, hnot]
      rw [hxy] at hjmem
      simp [dualOrderIdeal] at hjmem
      exact hjmem.2 hle
  calc
    x = ((supIrredFinset L).filter (fun j => j ≤ x)).sup id := (sup_supIrred_le_eq x).symm
    _ = ((supIrredFinset L).filter (fun j => j ≤ y)).sup id := by rw [hfilter_eq]
    _ = y := sup_supIrred_le_eq y

omit [OrderBot L] in
lemma dualOrderIdeal_inf (x y : L) :
    dualOrderIdeal (x ⊓ y) = dualOrderIdeal x ∪ dualOrderIdeal y := by
  ext j
  simp only [dualOrderIdeal, Finset.mem_union, Finset.mem_filter, le_inf_iff, not_and_or]
  tauto

/-- The canonical union-closed set family `ℱ(L) = {T(x) : x ∈ L} ⊆ 2^{J(L)}` associated with a
finite lattice `L`. -/
noncomputable def dualOrderIdealFamily (L : Type*) [Lattice L] [OrderBot L] [Fintype L] :
    Finset (Finset L) :=
  Finset.univ.image (dualOrderIdeal (L := L))

theorem isUnionClosed_dualOrderIdealFamily :
    ∀ A ∈ dualOrderIdealFamily L, ∀ B ∈ dualOrderIdealFamily L,
      A ∪ B ∈ dualOrderIdealFamily L := by
  intro A hA B hB
  rcases Finset.mem_image.mp hA with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨y, _, rfl⟩
  rw [← dualOrderIdeal_inf]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (x ⊓ y))

theorem card_dualOrderIdealFamily :
    (dualOrderIdealFamily L).card = Fintype.card L := by
  unfold dualOrderIdealFamily
  rw [Finset.card_image_of_injective _ dualOrderIdeal_injective, Finset.card_univ]

/-- Equivalence between `2 * |↑j| ≤ |L|` on `L` and element `j` appearing in at least half of
the sets of `ℱ(L)`. -/
theorem frankl_dualOrderIdealFamily_iff {j : L} (hj : SupIrred j) :
    ((dualOrderIdealFamily L).card ≤
        2 * ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card) ↔
      2 * (upperFilter j).card ≤ Fintype.card L := by
  have himg :
      (dualOrderIdealFamily L).filter (fun A => j ∈ A) =
        (complUpperFilter j).image (dualOrderIdeal (L := L)) := by
    ext A
    simp only [dualOrderIdealFamily, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and, mem_complUpperFilter]
    constructor
    · rintro ⟨⟨x, rfl⟩, hjmem⟩
      refine ⟨x, ?_, rfl⟩
      simp only [dualOrderIdeal, Finset.mem_filter] at hjmem
      exact hjmem.2
    · rintro ⟨x, hnotle, rfl⟩
      refine ⟨⟨x, rfl⟩, ?_⟩
      simp only [dualOrderIdeal, Finset.mem_filter, mem_supIrredFinset]
      exact ⟨hj, hnotle⟩
  have hcard_freq :
      ((dualOrderIdealFamily L).filter (fun A => j ∈ A)).card = (complUpperFilter j).card := by
    rw [himg, Finset.card_image_of_injective _ dualOrderIdeal_injective]
  rw [card_dualOrderIdealFamily, hcard_freq]
  have hpart := card_upperFilter_add_card_complUpperFilter j
  omega

end LatticeToUnionClosed

end TruthMines.UnionClosed

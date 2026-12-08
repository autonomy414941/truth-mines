import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Alternating Counts in Ultra-Formal Reeb Pseudo-Rotations

Let `Q(n)` (`maxAlternatingCount n`) be the largest number of alternating labels `|Y| = q` in an
ultra-formal pseudo-rotation `(X, Y)` with `|X| = n` non-alternating labels, in the sense of
E. Çineli, V. L. Ginzburg, and B. Z. Gürel, *On the Hofer–Zehnder conjecture for Reeb flows
without symmetry* (`arXiv:2611.17542v1`, Definition 5.1, Theorems 5.2, 5.4, 5.5, and Remark 6.4).

We prove in Lean 4 + Mathlib (`v4.35.0`) both sides of the linear growth law `Q(n) = Θ(n)`:
1. **Two-row linear construction (`exists_twoRow_ultraFormalPseudoRotation`,
   `exists_normalized_rankTwo_ultraFormalPseudoRotation`)**:
   Every pair of integers `q ≥ 1`, `n ≥ 11 * q + 4` occurs as an ultra-formal pseudo-rotation
   `(X, Y)` (satisfying axioms `(I)`, `(P)`, and normalized condition `(N)` of Theorem 5.2),
   already in rational rank two (`rationalRank X Y = 2`), with all matching multipliers in `{1, 2}`.
   Together with `q = 0` (`exists_zero_alternating`), this answers Remark 6.4 of
   Çineli–Ginzburg–Gürel by replacing their exponential bound `2 * ((q + 1) ^ q - 1)` (`q ≥ 3`)
   with the linear bound `11 * q + 4`.
2. **Sharp general upper bound (`ultraFormalPseudoRotation_card_le`, Theorem 5.4 of
   Çineli–Ginzburg–Gürel)**:
   Every ultra-formal pseudo-rotation `(X, Y)` satisfies `Y.card ≤ X.card - 3` (and
   `Y.card + 3 ≤ X.card` whenever `1 ≤ Y.card`).
3. **Two-sided linear sandwich (`maxAlternatingCount_bounds`)**:
   For every `n ≥ 4`,
   `(n - 4) / 11 ≤ maxAlternatingCount n ∧ maxAlternatingCount n ≤ n - 3`.
-/

set_option autoImplicit false

namespace TruthMines.LinearAlternatingPseudoRotations

open scoped BigOperators

/-! ## Section 1: Ultra-Formal Pseudo-Rotations, Scaling & Normalization -/

/-- The partner set `𝒲_z = ((X ∪ Y) \ {z}) ∪ {-y / 2 | y ∈ Y \ {z}}` from Section 5.1 of
Çineli–Ginzburg–Gürel (`arXiv:2611.17542v1`). -/
noncomputable def partnerSet (X Y : Finset ℝ) (z : ℝ) : Finset ℝ :=
  ((X ∪ Y).erase z) ∪ ((Y.erase z).image (fun y => -y / 2))

private lemma neg_half_inj : Function.Injective (fun y : ℝ => -y / 2) := by
  intro a b h
  linarith

/-- For disjoint sets `X, Y` of positive reals, `𝒲_z` has exact size `|X| + 2|Y| - 1` when `z ∈ X`
and `|X| + 2|Y| - 2` when `z ∈ Y` (confirming zero multiset collapse in Definition 5.1). -/
theorem partnerSet_card_of_mem_left {X Y : Finset ℝ}
    (hdisj : Disjoint X Y) (hpos : ∀ u ∈ X ∪ Y, 0 < u) {z : ℝ} (hz : z ∈ X) :
    (partnerSet X Y z).card = X.card + 2 * Y.card - 1 := by
  have hzU : z ∈ X ∪ Y := Finset.mem_union_left Y hz
  have hzY : z ∉ Y := Finset.disjoint_left.mp hdisj hz
  have hdisjW : Disjoint ((X ∪ Y).erase z) ((Y.erase z).image (fun y => -y / 2)) := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    rcases Finset.mem_image.mp hw2 with ⟨y, hy, rfl⟩
    have hw_pos : 0 < -y / 2 := hpos _ (Finset.mem_of_mem_erase hw1)
    have hy_pos : 0 < y := hpos _ (Finset.mem_union_right X (Finset.mem_of_mem_erase hy))
    linarith
  rw [partnerSet, Finset.card_union_of_disjoint hdisjW,
    Finset.card_image_of_injective _ neg_half_inj,
    Finset.erase_eq_of_notMem hzY, Finset.card_erase_of_mem hzU,
    Finset.card_union_of_disjoint hdisj]
  have hXpos : 1 ≤ X.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

theorem partnerSet_card_of_mem_right {X Y : Finset ℝ}
    (hdisj : Disjoint X Y) (hpos : ∀ u ∈ X ∪ Y, 0 < u) {z : ℝ} (hz : z ∈ Y) :
    (partnerSet X Y z).card = X.card + 2 * Y.card - 2 := by
  have hzU : z ∈ X ∪ Y := Finset.mem_union_right X hz
  have hdisjW : Disjoint ((X ∪ Y).erase z) ((Y.erase z).image (fun y => -y / 2)) := by
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    rcases Finset.mem_image.mp hw2 with ⟨y, hy, rfl⟩
    have hw_pos : 0 < -y / 2 := hpos _ (Finset.mem_of_mem_erase hw1)
    have hy_pos : 0 < y := hpos _ (Finset.mem_union_right X (Finset.mem_of_mem_erase hy))
    linarith
  rw [partnerSet, Finset.card_union_of_disjoint hdisjW,
    Finset.card_image_of_injective _ neg_half_inj,
    Finset.card_erase_of_mem hzU, Finset.card_erase_of_mem hz,
    Finset.card_union_of_disjoint hdisj]
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨z, hz⟩
  omega

/-- A `2`-element subset `P ⊆ W` is `z`-matched if the sum of its two elements lies in `ℤ · z`. -/
def IsMatchedPair (W : Finset ℝ) (z : ℝ) (P : Finset ℝ) : Prop :=
  P ⊆ W ∧ P.card = 2 ∧ ∃ m : ℤ, (∑ w ∈ P, w) = (m : ℝ) * z

/-- Stronger `z`-matching predicate recording that the integer multiplier lies in `{1, 2}`. -/
def IsUnitOrDoubleMatchedPair (W : Finset ℝ) (z : ℝ) (P : Finset ℝ) : Prop :=
  P ⊆ W ∧ P.card = 2 ∧ ((∑ w ∈ P, w) = z ∨ (∑ w ∈ P, w) = 2 * z)

lemma IsUnitOrDoubleMatchedPair.toIsMatchedPair {W : Finset ℝ} {z : ℝ} {P : Finset ℝ}
    (h : IsUnitOrDoubleMatchedPair W z P) : IsMatchedPair W z P := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with h1 | h2
  · exact ⟨1, by simpa using h1⟩
  · exact ⟨2, by norm_num; exact h2⟩

/-- Condition `(P)` at target `z`: `𝒲_z` contains `q` pairwise disjoint `z`-matched pairs. -/
def HasMatchedPairs (X Y : Finset ℝ) (z : ℝ) (q : ℕ) : Prop :=
  ∃ M : Finset (Finset ℝ),
    (∀ P ∈ M, IsMatchedPair (partnerSet X Y z) z P) ∧
    (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
    M.card = q

/-- Equivalence between having `q` disjoint `z`-matched pairs and having at least `q`. -/
lemma hasMatchedPairs_iff_exists_ge (X Y : Finset ℝ) (z : ℝ) (q : ℕ) :
    HasMatchedPairs X Y z q ↔
      ∃ M : Finset (Finset ℝ),
        (∀ P ∈ M, IsMatchedPair (partnerSet X Y z) z P) ∧
        (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
        q ≤ M.card := by
  constructor
  · rintro ⟨M, hP, hD, hC⟩
    exact ⟨M, hP, hD, by omega⟩
  · rintro ⟨M, hP, hD, hle⟩
    obtain ⟨M', hsub, hcard⟩ := Finset.exists_subset_card_eq hle
    exact ⟨M', fun P hPM' => hP P (hsub hPM'), hD.subset (Finset.coe_subset.mpr hsub), hcard⟩

/-- **Definition 5.1 (Çineli–Ginzburg–Gürel, `arXiv:2611.17542v1`)**:
A pair `(X, Y)` of disjoint finite sets of positive real numbers is an *ultra-formal
pseudo-rotation* if all distinct elements of `X ∪ Y` have irrational ratios `(I)` and for every
`z ∈ X ∪ Y`, `𝒲_z` contains at least `|Y|` pairwise disjoint `z`-matched pairs `(P)`. -/
def IsUltraFormalPseudoRotation (X Y : Finset ℝ) : Prop :=
  Disjoint X Y ∧
  (∀ u ∈ X ∪ Y, 0 < u) ∧
  (∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, u ≠ v → Irrational (u / v)) ∧
  (∀ z ∈ X ∪ Y, HasMatchedPairs X Y z Y.card)

/-- Normalization condition `(N)` of Çineli–Ginzburg–Gürel Theorem 5.2 (`arXiv:2611.17542v1`):
`∑_{x ∈ X} x + (1/2) ∑_{y ∈ Y} y = 1/2`. -/
def IsNormalized (X Y : Finset ℝ) : Prop :=
  (∑ x ∈ X, x) + (1 / 2 : ℝ) * (∑ y ∈ Y, y) = 1 / 2

/-- The `ℚ`-linear rank (`dim_ℚ span_ℚ (X ∪ Y)`) of an ultra-formal pseudo-rotation. -/
noncomputable def rationalRank (X Y : Finset ℝ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ ((X ∪ Y : Finset ℝ) : Set ℝ))

/-- Positive scalar dilation of a finite label set. -/
noncomputable def scaleLabels (c : ℝ) (S : Finset ℝ) : Finset ℝ :=
  S.image (fun u => c * u)

private lemma mul_left_inj_of_pos {c : ℝ} (hc : 0 < c) :
    Function.Injective (fun u : ℝ => c * u) :=
  mul_right_injective₀ (ne_of_gt hc)

private lemma scaleLabels_card {c : ℝ} (hc : 0 < c) (S : Finset ℝ) :
    (scaleLabels c S).card = S.card :=
  Finset.card_image_of_injective S (mul_left_inj_of_pos hc)

private lemma scaleLabels_union (c : ℝ) (A B : Finset ℝ) :
    scaleLabels c (A ∪ B) = scaleLabels c A ∪ scaleLabels c B :=
  Finset.image_union _ _

private lemma scaleLabels_erase {c : ℝ} (hc : 0 < c) (S : Finset ℝ) (z : ℝ) :
    scaleLabels c (S.erase z) = (scaleLabels c S).erase (c * z) := by
  dsimp [scaleLabels]
  exact Finset.image_erase (mul_left_inj_of_pos hc) S z

private lemma partnerSet_scaleLabels {c : ℝ} (hc : 0 < c) (X Y : Finset ℝ) (z : ℝ) :
    partnerSet (scaleLabels c X) (scaleLabels c Y) (c * z) =
      scaleLabels c (partnerSet X Y z) := by
  ext w
  simp only [partnerSet, scaleLabels, Finset.mem_union, Finset.mem_image]
  have hinj := mul_left_inj_of_pos hc
  constructor
  · rintro (hw1 | ⟨y', hy', rfl⟩)
    · rw [← Finset.image_union, ← Finset.image_erase hinj] at hw1
      rcases Finset.mem_image.mp hw1 with ⟨u, hu, rfl⟩
      exact ⟨u, Or.inl hu, rfl⟩
    · rw [← Finset.image_erase hinj] at hy'
      rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
      refine ⟨-y / 2, Or.inr ⟨y, hy, rfl⟩, ?_⟩
      ring
  · rintro ⟨u, hu | ⟨y, hy, rfl⟩, rfl⟩
    · left
      rw [← Finset.image_union, ← Finset.image_erase hinj]
      exact Finset.mem_image_of_mem _ hu
    · right
      refine ⟨c * y, ?_, by ring⟩
      rw [← Finset.image_erase hinj]
      exact Finset.mem_image_of_mem _ hy

/-- Common positive scaling preserves `IsUltraFormalPseudoRotation`. -/
theorem IsUltraFormalPseudoRotation.scale {X Y : Finset ℝ}
    (h : IsUltraFormalPseudoRotation X Y) {c : ℝ} (hc : 0 < c) :
    IsUltraFormalPseudoRotation (scaleLabels c X) (scaleLabels c Y) := by
  rcases h with ⟨hdisj, hpos, hirr, hpair⟩
  have hinj := mul_left_inj_of_pos hc
  have hc_ne : c ≠ 0 := ne_of_gt hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun w hwX hwY => ?_
    rcases Finset.mem_image.mp hwX with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hwY with ⟨y, hy, hxy⟩
    exact Finset.disjoint_left.mp hdisj hx (hinj hxy ▸ hy)
  · intro w hw
    rw [← scaleLabels_union] at hw
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    exact mul_pos hc (hpos u hu)
  · intro w₁ hw₁ w₂ hw₂ hne
    rw [← scaleLabels_union] at hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, hu₂, rfl⟩
    have hu_ne : u₁ ≠ u₂ := fun heq => hne (heq ▸ rfl)
    have hdiv : (c * u₁) / (c * u₂) = u₁ / u₂ := mul_div_mul_left u₁ u₂ hc_ne
    rw [hdiv]
    exact hirr u₁ hu₁ u₂ hu₂ hu_ne
  · intro wz hwz
    rw [← scaleLabels_union] at hwz
    rcases Finset.mem_image.mp hwz with ⟨z, hz, rfl⟩
    obtain ⟨M, hMP, hMD, hMC⟩ := hpair z hz
    let scalePair : Finset ℝ → Finset ℝ := scaleLabels c
    have hPairInj : Function.Injective scalePair := by
      intro P₁ P₂ hEq
      ext u
      have := Finset.ext_iff.mp hEq (c * u)
      simpa [scalePair, scaleLabels, hinj.eq_iff] using this
    refine ⟨M.image scalePair, ?_, ?_, ?_⟩
    · intro P' hP'
      rcases Finset.mem_image.mp hP' with ⟨P, hPM, rfl⟩
      rcases hMP P hPM with ⟨hPsub, hPcard, m, hPsum⟩
      rw [partnerSet_scaleLabels hc]
      refine ⟨Finset.image_subset_image hPsub,
        (scaleLabels_card hc P).trans hPcard, m, ?_⟩
      dsimp [scalePair, scaleLabels]
      rw [Finset.sum_image (fun a _ b _ hab => hinj hab), ← Finset.mul_sum, hPsum]
      ring
    · intro P₁' hP₁' P₂' hP₂' hne'
      rcases Finset.mem_coe.mp hP₁' |> Finset.mem_image.mp with ⟨P₁, hP₁, rfl⟩
      rcases Finset.mem_coe.mp hP₂' |> Finset.mem_image.mp with ⟨P₂, hP₂, rfl⟩
      have hne : P₁ ≠ P₂ := fun h => hne' (h ▸ rfl)
      have hd := hMD hP₁ hP₂ hne
      refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
      rcases Finset.mem_image.mp hw1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨u₂, hu₂, heq⟩
      exact Finset.disjoint_left.mp hd hu₁ (hinj heq ▸ hu₂)
    · rw [Finset.card_image_of_injective M hPairInj, hMC, scaleLabels_card hc Y]

/-- Positive real scaling `c > 0` preserves `rationalRank`. -/
theorem rationalRank_scaleLabels {c : ℝ} (hc : 0 < c) (X Y : Finset ℝ) :
    rationalRank (scaleLabels c X) (scaleLabels c Y) = rationalRank X Y := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  let S : Set ℝ := ((X ∪ Y : Finset ℝ) : Set ℝ)
  let S' : Set ℝ := (((scaleLabels c X ∪ scaleLabels c Y : Finset ℝ)) : Set ℝ)
  have hS' : S' = (fun u : ℝ => c * u) '' S := by
    dsimp [S', S]
    rw [← scaleLabels_union]
    simp [scaleLabels, Finset.coe_image]
  let mulMap : ℝ →ₗ[ℚ] ℝ :=
    { toFun := fun x => c * x
      map_add' := fun x y => mul_add c x y
      map_smul' := fun q x => by simp [Rat.smul_def]; ring }
  let invMap : ℝ →ₗ[ℚ] ℝ :=
    { toFun := fun x => c⁻¹ * x
      map_add' := fun x y => mul_add c⁻¹ x y
      map_smul' := fun q x => by simp [Rat.smul_def]; ring }
  have hSub : Submodule.span ℚ S' = (Submodule.span ℚ S).map mulMap := by
    rw [hS', LinearMap.map_span]
    rfl
  let equiv : Submodule.span ℚ S ≃ₗ[ℚ] Submodule.span ℚ S' :=
    LinearEquiv.ofLinearMap
      (mulMap.restrict (p := Submodule.span ℚ S) (q := Submodule.span ℚ S') fun x hx => by
        rw [hSub]; exact ⟨x, hx, rfl⟩)
      (invMap.restrict (p := Submodule.span ℚ S') (q := Submodule.span ℚ S) fun y hy => by
        rw [hSub] at hy
        rcases hy with ⟨x, hx, rfl⟩
        change c⁻¹ * (c * x) ∈ Submodule.span ℚ S
        rwa [inv_mul_cancel_left₀ hc_ne])
      (by ext y; change c * (c⁻¹ * y.1) = y.1; exact mul_inv_cancel_left₀ hc_ne y.1)
      (by ext x; change c⁻¹ * (c * x.1) = x.1; exact inv_mul_cancel_left₀ hc_ne x.1)
  exact equiv.symm.finrank_eq

/-- Every nonempty ultra-formal pseudo-rotation rescales to one satisfying Condition `(N)` with
identical cardinalities and rational rank. -/
theorem IsUltraFormalPseudoRotation.exists_normalized {X Y : Finset ℝ}
    (h : IsUltraFormalPseudoRotation X Y) (hne : (X ∪ Y).Nonempty) :
    ∃ X' Y' : Finset ℝ,
      IsUltraFormalPseudoRotation X' Y' ∧
      IsNormalized X' Y' ∧
      X'.card = X.card ∧
      Y'.card = Y.card ∧
      rationalRank X' Y' = rationalRank X Y := by
  have hpos := h.2.1
  let ρ : ℝ := (∑ x ∈ X, x) + (1 / 2 : ℝ) * (∑ y ∈ Y, y)
  have hρ_pos : 0 < ρ := by
    rcases hne with ⟨u, hu⟩
    rcases Finset.mem_union.mp hu with huX | huY
    · have hXpos : 0 < ∑ x ∈ X, x :=
        Finset.sum_pos' (fun x hx => le_of_lt (hpos x (Finset.mem_union_left Y hx)))
          ⟨u, huX, hpos u (Finset.mem_union_left Y huX)⟩
      have hYnn : 0 ≤ ∑ y ∈ Y, y :=
        Finset.sum_nonneg fun y hy => le_of_lt (hpos y (Finset.mem_union_right X hy))
      dsimp [ρ]; linarith
    · have hXnn : 0 ≤ ∑ x ∈ X, x :=
        Finset.sum_nonneg fun x hx => le_of_lt (hpos x (Finset.mem_union_left Y hx))
      have hYpos : 0 < ∑ y ∈ Y, y :=
        Finset.sum_pos' (fun y hy => le_of_lt (hpos y (Finset.mem_union_right X hy)))
          ⟨u, huY, hpos u (Finset.mem_union_right X huY)⟩
      dsimp [ρ]; linarith
  let c : ℝ := 1 / (2 * ρ)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hinj := mul_left_inj_of_pos hc_pos
  refine ⟨scaleLabels c X, scaleLabels c Y, h.scale hc_pos, ?_,
    scaleLabels_card hc_pos X, scaleLabels_card hc_pos Y,
    rationalRank_scaleLabels hc_pos X Y⟩
  dsimp [IsNormalized, scaleLabels]
  rw [Finset.sum_image (fun a _ b _ hab => hinj hab),
    Finset.sum_image (fun a _ b _ hab => hinj hab),
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hlin : c * (∑ x ∈ X, x) + 1 / 2 * (c * (∑ y ∈ Y, y)) = c * ρ := by
    dsimp [ρ]; ring
  rw [hlin]
  dsimp [c]
  field_simp [hρ_ne]

/-! ## Section 2: General Upper Bound `|Y| ≤ |X| - 3` (Çineli–Ginzburg–Gürel Theorem 5.4) -/

/-- Explicit rational number strictly exceeding every member of a finite set `bad : Finset ℚ`. -/
private lemma exists_rat_notMem (bad : Finset ℚ) : ∃ t : ℚ, t ≠ 0 ∧ t ∉ bad := by
  let M : ℕ := bad.sup (fun q => q.num.natAbs) + 1
  let t : ℚ := (M : ℚ)
  have ht_pos : (0 : ℚ) < t := by
    dsimp [t, M]
    exact_mod_cast Nat.succ_pos _
  refine ⟨t, ne_of_gt ht_pos, fun hmem => ?_⟩
  have hsup : t.num.natAbs ≤ bad.sup (fun q => q.num.natAbs) :=
    Finset.le_sup (f := fun q : ℚ => q.num.natAbs) hmem
  have ht_num : t.num = (M : ℤ) := Rat.num_natCast M
  have habs : t.num.natAbs = M := by rw [ht_num, Int.natAbs_natCast]
  dsimp [M] at habs
  omega

/-- Any finite collection of nonzero vectors in `Fin d → ℚ` admits a `ℚ`-linear functional
taking nonzero values on every member of the collection. -/
private lemma exists_dual_ne_zero_fin (d : ℕ) (S : Finset (Fin d → ℚ))
    (hS : ∀ v ∈ S, v ≠ 0) :
    ∃ φ : (Fin d → ℚ) →ₗ[ℚ] ℚ, ∀ v ∈ S, φ v ≠ 0 := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    exact ⟨0, fun v hv => False.elim (Finset.notMem_empty v hv)⟩
  · intro v T _ ih hins
    obtain ⟨φ, hφ⟩ := ih (fun u hu => hins u (Finset.mem_insert_of_mem hu))
    by_cases hφv : φ v = 0
    · have hv0 : v ≠ 0 := hins v (Finset.mem_insert_self v T)
      have hex_i : ∃ i : Fin d, v i ≠ 0 := by
        by_contra hall
        apply hv0
        ext i
        by_contra hvi
        exact hall ⟨i, hvi⟩
      obtain ⟨i, hvi⟩ := hex_i
      let ψ : (Fin d → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i
      have hψv : ψ v ≠ 0 := hvi
      let bad : Finset ℚ := T.image (fun u => -(φ u) / (ψ u))
      obtain ⟨t, ht0, ht_not⟩ := exists_rat_notMem bad
      refine ⟨φ + t • ψ, fun u hu => ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp hu with rfl | huT
      · rw [hφv, zero_add]
        exact mul_ne_zero ht0 hψv
      · intro hzero
        have hφu : φ u ≠ 0 := hφ u huT
        have hψu : ψ u ≠ 0 := by
          intro h0
          rw [h0, mul_zero, add_zero] at hzero
          exact hφu hzero
        have ht_eq : t = -(φ u) / (ψ u) := by
          rw [eq_div_iff hψu]
          linarith
        exact ht_not (Finset.mem_image.mpr ⟨u, huT, ht_eq.symm⟩)
    · refine ⟨φ, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huT
      · exact hφv
      · exact hφ u huT

/-- For any finite set `U` of positive reals with pairwise irrational ratios `(I)`, there exists a
total `ℚ`-linear map `f : ℝ →ₗ[ℚ] ℝ` whose slope `u ↦ f u / u` is injective on `U`. -/
private lemma exists_qlinear_distinct_slopes (U : Finset ℝ)
    (hpos : ∀ u ∈ U, 0 < u)
    (hirr : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Irrational (u / v)) :
    ∃ f : ℝ →ₗ[ℚ] ℝ, ∀ x ∈ U, ∀ y ∈ U, f x / x = f y / y → x = y := by
  classical
  let V := Submodule.span ℚ ((U : Finset ℝ) : Set ℝ)
  have hfin : Module.Finite ℚ V :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span U.finite_toSet)
  let d := Module.finrank ℚ V
  let b : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  let toVec : ℝ → (Fin d → ℚ) := fun u =>
    if hu : u ∈ V then fun i => b.repr ⟨u, hu⟩ i else 0
  let S : Finset (Fin d → ℚ) := U.image toVec
  have hS_nz : ∀ w ∈ S, w ≠ 0 := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨u, huU, rfl⟩
    have huV : u ∈ V := Submodule.subset_span (Finset.mem_coe.mpr huU)
    have hu0 : (⟨u, huV⟩ : V) ≠ 0 := by
      intro h0
      have : u = 0 := congr_arg Subtype.val h0
      linarith [hpos u huU]
    intro hw0
    apply hu0
    apply b.repr.injective
    ext i
    have hi := congr_fun hw0 i
    simpa [toVec, huV] using hi
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero_fin d S hS_nz
  let coordMap : V →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun v i => b.repr v i
      map_add' := fun v₁ v₂ => by ext i; simp
      map_smul' := fun q v => by ext i; simp }
  let fRat : V →ₗ[ℚ] ℚ := φ.comp coordMap
  let ratToReal : ℚ →ₗ[ℚ] ℝ :=
    { toFun := fun q => (q : ℝ)
      map_add' := fun q₁ q₂ => Rat.cast_add q₁ q₂
      map_smul' := fun q₁ q₂ => by simp [Rat.smul_def] }
  let fSub : V →ₗ[ℚ] ℝ := ratToReal.comp fRat
  obtain ⟨f, hf_ext⟩ := fSub.exists_extend
  have hf_on_V : ∀ (u : ℝ) (hu : u ∈ V), f u = ((fRat ⟨u, hu⟩ : ℚ) : ℝ) := by
    intro u hu
    have := LinearMap.congr_fun hf_ext ⟨u, hu⟩
    simpa [fSub, ratToReal] using this
  refine ⟨f, fun x hxU y hyU hslope => ?_⟩
  by_contra hne
  have hxV : x ∈ V := Submodule.subset_span (Finset.mem_coe.mpr hxU)
  have hyV : y ∈ V := Submodule.subset_span (Finset.mem_coe.mpr hyU)
  have hx_vec : coordMap ⟨x, hxV⟩ = toVec x := by ext i; simp [coordMap, toVec, hxV]
  have hy_vec : coordMap ⟨y, hyV⟩ = toVec y := by ext i; simp [coordMap, toVec, hyV]
  have hfx_nz : fRat ⟨x, hxV⟩ ≠ 0 := by
    change φ (coordMap ⟨x, hxV⟩) ≠ 0
    rw [hx_vec]
    exact hφ (toVec x) (Finset.mem_image_of_mem toVec hxU)
  have hfy_nz : fRat ⟨y, hyV⟩ ≠ 0 := by
    change φ (coordMap ⟨y, hyV⟩) ≠ 0
    rw [hy_vec]
    exact hφ (toVec y) (Finset.mem_image_of_mem toVec hyU)
  rw [hf_on_V x hxV, hf_on_V y hyV] at hslope
  have hx_pos : 0 < x := hpos x hxU
  have hy_pos : 0 < y := hpos y hyU
  have hfyR_nz : ((fRat ⟨y, hyV⟩ : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hfy_nz
  have hrat : x / y = ((fRat ⟨x, hxV⟩ / fRat ⟨y, hyV⟩ : ℚ) : ℝ) := by
    rw [Rat.cast_div]
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    rw [div_eq_div_iff hx_ne hy_ne] at hslope
    rw [div_eq_div_iff hy_ne hfyR_nz]
    linarith
  exact hirr x hxU y hyU hne ⟨fRat ⟨x, hxV⟩ / fRat ⟨y, hyV⟩, hrat.symm⟩

private lemma sum_pair_eq {P : Finset ℝ} (hcard : P.card = 2) :
    ∃ a b : ℝ, a ≠ b ∧ P = {a, b} ∧ (∑ w ∈ P, w) = a + b := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  exact ⟨a, b, hab, rfl, Finset.sum_pair hab⟩

private lemma qlinear_map_neg_half (g : ℝ →ₗ[ℚ] ℝ) (y : ℝ) :
    g (-y / 2) = -(g y) / 2 := by
  have h : -y / 2 = (-1 / 2 : ℚ) • y := by rw [Rat.smul_def]; push_cast; ring
  rw [h, LinearMap.map_smul, Rat.smul_def]
  push_cast; ring

private lemma qlinear_map_int_mul (g : ℝ →ₗ[ℚ] ℝ) (m : ℤ) (w : ℝ) :
    g ((m : ℝ) * w) = (m : ℝ) * g w := by
  have h : (m : ℝ) * w = (m : ℚ) • w := by rw [Rat.smul_def]; push_cast; rfl
  rw [h, LinearMap.map_smul, Rat.smul_def]
  push_cast; rfl

/-- **Lemma 6.1 (Çineli–Ginzburg–Gürel, `arXiv:2611.17542v1`)**:
Let `(X, Y)` be an ultra-formal pseudo-rotation with `q = |Y| ≥ 1`, `U = X ∪ Y`, and
`g : ℝ →ₗ[ℚ] ℝ` satisfy `g ≥ 0` on `U` and `g > 0` on `Y`. Let `w ∈ U` be the smallest element
attaining `max_{u ∈ U} g(u)`. Then at least `2q` distinct elements of `U \ {w}` are exact summands
of `w` (`w - a ∈ U \ {w}`). -/
private lemma cgg_lemma_6_1 {X Y : Finset ℝ}
    (huf : IsUltraFormalPseudoRotation X Y) (hq : 1 ≤ Y.card)
    (g : ℝ →ₗ[ℚ] ℝ)
    (hg_nonneg : ∀ u ∈ X ∪ Y, 0 ≤ g u)
    (hg_posY : ∀ y ∈ Y, 0 < g y) :
    ∃ w ∈ X ∪ Y,
      (∀ u ∈ X ∪ Y, g u ≤ g w) ∧
      (∀ u ∈ X ∪ Y, g u = g w → w ≤ u) ∧
      0 < g w ∧
      2 * Y.card ≤ (((X ∪ Y).erase w).filter (fun a => w - a ∈ (X ∪ Y).erase w)).card := by
  classical
  rcases huf with ⟨_, hpos, hirr, hpair⟩
  let U : Finset ℝ := X ∪ Y
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hq
  have hU_ne : U.Nonempty := ⟨y₀, Finset.mem_union_right X hy₀⟩
  let gvals : Finset ℝ := U.image g
  let Mval : ℝ := gvals.max' (hU_ne.image g)
  let maxSet : Finset ℝ := U.filter (fun u => g u = Mval)
  have hmax_ne : maxSet.Nonempty := by
    have hmem : Mval ∈ gvals := Finset.max'_mem gvals (hU_ne.image g)
    rcases Finset.mem_image.mp hmem with ⟨u, huU, hgu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨huU, hgu⟩⟩
  let w : ℝ := maxSet.min' hmax_ne
  have hw_mem_max : w ∈ maxSet := Finset.min'_mem maxSet hmax_ne
  have hwU : w ∈ U := (Finset.mem_filter.mp hw_mem_max).1
  have hgw : g w = Mval := (Finset.mem_filter.mp hw_mem_max).2
  have hle_M : ∀ u ∈ U, g u ≤ g w := by
    intro u hu
    rw [hgw]
    exact Finset.le_max' gvals (g u) (Finset.mem_image_of_mem g hu)
  have hw_min : ∀ u ∈ U, g u = g w → w ≤ u := by
    intro u hu hgu
    rw [hgw] at hgu
    exact Finset.min'_le maxSet u (Finset.mem_filter.mpr ⟨hu, hgu⟩)
  have hM_pos : 0 < g w :=
    lt_of_lt_of_le (hg_posY y₀ hy₀) (hle_M y₀ (Finset.mem_union_right X hy₀))
  have hpair_exact : ∀ P : Finset ℝ, IsMatchedPair (partnerSet X Y w) w P →
      ∀ x ∈ P, x ∈ U.erase w ∧ w - x ∈ U.erase w := by
    intro P ⟨hPsub, hPcard, m, hPsum⟩
    obtain ⟨a, b, _, rfl, hsum2⟩ := sum_pair_eq hPcard
    rw [hsum2] at hPsum
    have haW : a ∈ partnerSet X Y w := hPsub (Finset.mem_insert_self a {b})
    have hbW : b ∈ partnerSet X Y w :=
      hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hg_sum : g a + g b = (m : ℝ) * g w := by
      have hmap := congr_arg g hPsum
      rwa [LinearMap.map_add, qlinear_map_int_mul] at hmap
    have hmem_cases : ∀ x ∈ partnerSet X Y w,
        (x ∈ U.erase w ∧ 0 ≤ g x ∧ g x ≤ g w) ∨
        (∃ y ∈ Y.erase w, x = -y / 2 ∧ -g w / 2 ≤ g x ∧ g x < 0) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · left
        have hxU : x ∈ U := Finset.mem_of_mem_erase hx1
        exact ⟨hx1, hg_nonneg x hxU, hle_M x hxU⟩
      · right
        rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
        have hyY : y ∈ Y := Finset.mem_of_mem_erase hy
        have hgy_pos : 0 < g y := hg_posY y hyY
        have hgy_le : g y ≤ g w := hle_M y (Finset.mem_union_right X hyY)
        have hnh := qlinear_map_neg_half g y
        exact ⟨y, hy, rfl, by linarith, by linarith⟩
    have hab_pos : a ∈ U.erase w ∧ b ∈ U.erase w := by
      rcases hmem_cases a haW with ⟨haU, ha0, haM⟩ | ⟨ya, hya, rfl, haLo, haHi⟩ <;>
      rcases hmem_cases b hbW with ⟨hbU, hb0, hbM⟩ | ⟨yb, hyb, rfl, hbLo, hbHi⟩
      · exact ⟨haU, hbU⟩
      · exfalso
        have hm_lt1 : (m : ℝ) < 1 :=
          lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * g w < 1 * g w) (le_of_lt hM_pos)
        have hm_gt_neg1 : (-1 : ℝ) < (m : ℝ) :=
          lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * g w < (m : ℝ) * g w) (le_of_lt hM_pos)
        have hm0 : m = 0 := by
          have h1 : m < 1 := by exact_mod_cast hm_lt1
          have h2 : -1 < m := by exact_mod_cast hm_gt_neg1
          omega
        rw [hm0, Int.cast_zero, zero_mul] at hPsum
        have hybU : yb ∈ U := Finset.mem_union_right X (Finset.mem_of_mem_erase hyb)
        have haU' : a ∈ U := Finset.mem_of_mem_erase haU
        have hyb_pos : 0 < yb := hpos yb hybU
        have ha_eq : a = yb / 2 := by linarith
        refine hirr a haU' yb hybU (by linarith) ⟨1 / 2, ?_⟩
        rw [ha_eq]; push_cast; field_simp [ne_of_gt hyb_pos]
      · exfalso
        have hm_lt1 : (m : ℝ) < 1 :=
          lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * g w < 1 * g w) (le_of_lt hM_pos)
        have hm_gt_neg1 : (-1 : ℝ) < (m : ℝ) :=
          lt_of_mul_lt_mul_right (by linarith : (-1 : ℝ) * g w < (m : ℝ) * g w) (le_of_lt hM_pos)
        have hm0 : m = 0 := by
          have h1 : m < 1 := by exact_mod_cast hm_lt1
          have h2 : -1 < m := by exact_mod_cast hm_gt_neg1
          omega
        rw [hm0, Int.cast_zero, zero_mul] at hPsum
        have hyaU : ya ∈ U := Finset.mem_union_right X (Finset.mem_of_mem_erase hya)
        have hbU' : b ∈ U := Finset.mem_of_mem_erase hbU
        have hya_pos : 0 < ya := hpos ya hyaU
        have hb_eq : b = ya / 2 := by linarith
        refine hirr b hbU' ya hyaU (by linarith) ⟨1 / 2, ?_⟩
        rw [hb_eq]; push_cast; field_simp [ne_of_gt hya_pos]
      · exfalso
        have hm_lt0 : (m : ℝ) < 0 :=
          lt_of_mul_lt_mul_right (by linarith : (m : ℝ) * g w < 0 * g w) (le_of_lt hM_pos)
        have hm_ge_neg1 : (-1 : ℝ) ≤ (m : ℝ) :=
          le_of_mul_le_mul_right (by linarith : (-1 : ℝ) * g w ≤ (m : ℝ) * g w) hM_pos
        have hm_neg1 : m = -1 := by
          have h1 : m < 0 := by exact_mod_cast hm_lt0
          have h2 : -1 ≤ m := by exact_mod_cast hm_ge_neg1
          omega
        rw [hm_neg1, Int.cast_neg, Int.cast_one] at hg_sum hPsum
        have hyaU : ya ∈ U := Finset.mem_union_right X (Finset.mem_of_mem_erase hya)
        have hybU : yb ∈ U := Finset.mem_union_right X (Finset.mem_of_mem_erase hyb)
        have hgya : g ya ≤ g w := hle_M ya hyaU
        have hgyb : g yb ≤ g w := hle_M yb hybU
        rw [qlinear_map_neg_half g ya, qlinear_map_neg_half g yb] at hg_sum
        have hya_gt : w < ya :=
          lt_of_le_of_ne (hw_min ya hyaU (by linarith)) (Ne.symm (Finset.mem_erase.mp hya).1)
        have hyb_gt : w < yb :=
          lt_of_le_of_ne (hw_min yb hybU (by linarith)) (Ne.symm (Finset.mem_erase.mp hyb).1)
        linarith
    rcases hab_pos with ⟨ha_er, hb_er⟩
    have haU : a ∈ U := Finset.mem_of_mem_erase ha_er
    have hbU : b ∈ U := Finset.mem_of_mem_erase hb_er
    have ha_pos : 0 < a := hpos a haU
    have hb_pos : 0 < b := hpos b hbU
    have hw_pos : 0 < w := hpos w hwU
    have hga_le : g a ≤ g w := hle_M a haU
    have hgb_le : g b ≤ g w := hle_M b hbU
    have hm_pos : (0 : ℝ) < (m : ℝ) :=
      (mul_pos_iff_of_pos_right hw_pos).mp (by linarith : 0 < (m : ℝ) * w)
    have hm_le2 : (m : ℝ) ≤ 2 :=
      le_of_mul_le_mul_right (by linarith : (m : ℝ) * g w ≤ 2 * g w) hM_pos
    have hm1 : m = 1 := by
      have h1 : 0 < m := by exact_mod_cast hm_pos
      have h2 : m ≤ 2 := by exact_mod_cast hm_le2
      have h12 : m = 1 ∨ m = 2 := by omega
      rcases h12 with h1' | h2'
      · exact h1'
      · exfalso
        rw [h2', Int.cast_ofNat] at hg_sum hPsum
        have ha_gt : w < a :=
          lt_of_le_of_ne (hw_min a haU (by linarith)) (Ne.symm (Finset.mem_erase.mp ha_er).1)
        have hb_gt : w < b :=
          lt_of_le_of_ne (hw_min b hbU (by linarith)) (Ne.symm (Finset.mem_erase.mp hb_er).1)
        linarith
    rw [hm1, Int.cast_one, one_mul] at hPsum
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · refine ⟨ha_er, ?_⟩
      have hwa : w - x = b := by linarith
      rwa [hwa]
    · rw [Finset.mem_singleton.mp hxb]
      refine ⟨hb_er, ?_⟩
      have hwb : w - b = a := by linarith
      rwa [hwb]
  obtain ⟨M, hMP, hMD, hMC⟩ := hpair w hwU
  refine ⟨w, hwU, hle_M, hw_min, hM_pos, ?_⟩
  have hsub : M.biUnion id ⊆ (U.erase w).filter (fun a => w - a ∈ U.erase w) := by
    intro a ha
    rcases Finset.mem_biUnion.mp ha with ⟨P, hPM, haP⟩
    exact Finset.mem_filter.mpr (hpair_exact P (hMP P hPM) a haP)
  have hbi_card : (M.biUnion id).card = 2 * Y.card := by
    rw [Finset.card_biUnion hMD]
    calc
      ∑ P ∈ M, P.card = ∑ _P ∈ M, 2 :=
        Finset.sum_congr rfl fun P hPM => (hMP P hPM).2.1
      _ = M.card * 2 := by simp
      _ = 2 * Y.card := by rw [hMC, mul_comm]
  rw [← hbi_card]
  exact Finset.card_le_card hsub

/-- **Lemma 6.2 (Çineli–Ginzburg–Gürel, `arXiv:2611.17542v1`)**:
If `f : ℝ →ₗ[ℚ] ℝ` has pairwise distinct slopes `u ↦ f(u)/u` on `U = X ∪ Y`, then the element
`sMin ∈ U` minimizing `f(u)/u` belongs to `X` and admits no exact decomposition in `U`. -/
private lemma cgg_lemma_6_2 {X Y : Finset ℝ}
    (huf : IsUltraFormalPseudoRotation X Y) (hq : 1 ≤ Y.card)
    (f : ℝ →ₗ[ℚ] ℝ)
    (hf_inj : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, f x / x = f y / y → x = y) :
    ∃ sMin ∈ X,
      (∀ u ∈ X ∪ Y, u ≠ sMin → f sMin / sMin < f u / u) ∧
      (∀ a ∈ X ∪ Y, ∀ b ∈ X ∪ Y, a + b ≠ sMin) := by
  classical
  rcases huf with ⟨_, hpos, _, hpair⟩
  let U : Finset ℝ := X ∪ Y
  let slope : ℝ → ℝ := fun u => f u / u
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hq
  have hU_ne : U.Nonempty := ⟨y₀, Finset.mem_union_right X hy₀⟩
  let svals : Finset ℝ := U.image slope
  let s0 : ℝ := svals.min' (hU_ne.image slope)
  obtain ⟨sMin, hsMinU, hsMin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem svals (hU_ne.image slope))
  have hstrict : ∀ u ∈ U, u ≠ sMin → f sMin / sMin < f u / u := by
    intro u hu hne
    have hle : slope sMin ≤ slope u := by
      rw [hsMin_eq]
      exact Finset.min'_le svals (slope u) (Finset.mem_image_of_mem slope hu)
    exact lt_of_le_of_ne hle fun heq => hne (hf_inj sMin hsMinU u hu heq).symm
  let β : ℝ →ₗ[ℚ] ℝ :=
    { toFun := fun v => f v - (f sMin / sMin) * v
      map_add' := fun v₁ v₂ => by simp [LinearMap.map_add]; ring
      map_smul' := fun q v => by rw [LinearMap.map_smul]; simp [Rat.smul_def]; ring }
  have hβ_zero : β sMin = 0 := by
    dsimp [β]
    rw [div_mul_cancel₀ _ (ne_of_gt (hpos sMin hsMinU)), sub_self]
  have hβ_pos : ∀ u ∈ U, u ≠ sMin → 0 < β u := by
    intro u huU hne
    have hlt := hstrict u huU hne
    have hmul : (f sMin / sMin) * u < f u := (lt_div_iff₀ (hpos u huU)).mp hlt
    dsimp [β]; linarith
  have hno_decomp : ∀ a ∈ U, ∀ b ∈ U, a + b ≠ sMin := by
    intro a haU b hbU hab
    have ha_ne : a ≠ sMin := by have := hpos b hbU; linarith
    have hb_ne : b ≠ sMin := by have := hpos a haU; linarith
    have hβsum := congr_arg β hab
    rw [LinearMap.map_add, hβ_zero] at hβsum
    have h1 := hβ_pos a haU ha_ne
    have h2 := hβ_pos b hbU hb_ne
    linarith
  have hsMinX : sMin ∈ X := by
    rcases Finset.mem_union.mp hsMinU with hX | hY
    · exact hX
    · exfalso
      obtain ⟨M, hMP, hMD, hMC⟩ := hpair sMin hsMinU
      let negSet : Finset ℝ := (Y.erase sMin).image (fun y => -y / 2)
      have hhit : ∀ P ∈ M, (P ∩ negSet).Nonempty := by
        intro P hPM
        rcases hMP P hPM with ⟨hPsub, hPcard, m, hPsum⟩
        obtain ⟨a, b, _, rfl, hsum2⟩ := sum_pair_eq hPcard
        rw [hsum2] at hPsum
        have haW := hPsub (Finset.mem_insert_self a {b})
        have hbW := hPsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have ha_not : a ∉ negSet := fun hn =>
          Finset.notMem_empty a (hemp ▸ Finset.mem_inter.mpr ⟨Finset.mem_insert_self a {b}, hn⟩)
        have hb_not : b ∉ negSet := fun hn =>
          Finset.notMem_empty b (hemp ▸ Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hn⟩)
        have ha_er : a ∈ U.erase sMin := (Finset.mem_union.mp haW).resolve_right ha_not
        have hb_er : b ∈ U.erase sMin := (Finset.mem_union.mp hbW).resolve_right hb_not
        have hβsum := congr_arg β hPsum
        rw [LinearMap.map_add, qlinear_map_int_mul, hβ_zero, mul_zero] at hβsum
        have h1 := hβ_pos a (Finset.mem_of_mem_erase ha_er) (Finset.mem_erase.mp ha_er).1
        have h2 := hβ_pos b (Finset.mem_of_mem_erase hb_er) (Finset.mem_erase.mp hb_er).1
        linarith
      have hcard_le : M.card ≤ negSet.card := by
        calc
          M.card = ∑ _P ∈ M, 1 := by simp
          _ ≤ ∑ P ∈ M, (P ∩ negSet).card :=
            Finset.sum_le_sum fun P hPM => Finset.card_pos.mpr (hhit P hPM)
          _ = (M.biUnion (fun P => P ∩ negSet)).card := by
            symm
            refine Finset.card_biUnion fun P₁ hP₁ P₂ hP₂ hne => ?_
            exact (hMD hP₁ hP₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
          _ ≤ negSet.card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_biUnion.mp hx with ⟨P, _, hxP⟩
            exact (Finset.mem_inter.mp hxP).2
      have hneg_card : negSet.card = Y.card - 1 := by
        rw [Finset.card_image_of_injective _ neg_half_inj, Finset.card_erase_of_mem hY]
      rw [hMC, hneg_card] at hcard_le
      omega
  exact ⟨sMin, hsMinX, hstrict, hno_decomp⟩

/-- **Theorem 5.4 (Çineli–Ginzburg–Gürel, `arXiv:2611.17542v1`)**:
For every ultra-formal pseudo-rotation `(X, Y)` with `|Y| ≥ 1`, `|Y| + 3 ≤ |X|`. -/
theorem ultraFormalPseudoRotation_add_three_le {X Y : Finset ℝ}
    (huf : IsUltraFormalPseudoRotation X Y) (hq : 1 ≤ Y.card) :
    Y.card + 3 ≤ X.card := by
  classical
  by_contra hnot
  have hlt : X.card < Y.card + 3 := Nat.lt_of_not_le hnot
  have hdisj := huf.1
  have hpos := huf.2.1
  have hirr := huf.2.2.1
  have hU_card : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hdisj
  obtain ⟨f, hf_inj⟩ := exists_qlinear_distinct_slopes (X ∪ Y) hpos hirr
  have hf_neg_inj : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, (-f) x / x = (-f) y / y → x = y := by
    intro x hxU y hyU h
    simp only [LinearMap.neg_apply, neg_div] at h
    exact hf_inj x hxU y hyU (neg_inj.mp h)
  obtain ⟨sMin, hsMinX, hsMin_lt, hsMin_nodec⟩ := cgg_lemma_6_2 huf hq f hf_inj
  obtain ⟨sMax, hsMaxX, hsMax_lt, hsMax_nodec⟩ := cgg_lemma_6_2 huf hq (-f) hf_neg_inj
  have hsMinU : sMin ∈ X ∪ Y := Finset.mem_union_left Y hsMinX
  have hsMaxU : sMax ∈ X ∪ Y := Finset.mem_union_left Y hsMaxX
  have hsMin_ne_sMax : sMin ≠ sMax := by
    intro heq
    obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hq
    have hy₀U : y₀ ∈ X ∪ Y := Finset.mem_union_right X hy₀
    have hy₀_ne : y₀ ≠ sMin := fun hy_eq =>
      Finset.disjoint_left.mp hdisj hsMinX (hy_eq ▸ hy₀)
    have h1 := hsMin_lt y₀ hy₀U hy₀_ne
    have h2 := hsMax_lt y₀ hy₀U (heq ▸ hy₀_ne)
    rw [← heq] at h2
    simp only [LinearMap.neg_apply, neg_div] at h2
    linarith
  -- Step 1 & 2: apply Lemma 6.1 to `LinearMap.id : ℝ →ₗ[ℚ] ℝ` (whose extremizer is `z = max(X ∪ Y)`)
  obtain ⟨z, hzU, hz_ge, _, _, hz_summands⟩ :=
    cgg_lemma_6_1 huf hq (LinearMap.id (R := ℚ) (M := ℝ))
      (fun u hu => le_of_lt (hpos u hu))
      (fun y hy => hpos y (Finset.mem_union_right X hy))
  simp only [LinearMap.id_apply] at hz_ge
  let zSumSet := ((X ∪ Y).erase z).filter (fun a => z - a ∈ (X ∪ Y).erase z)
  have hzSum_ge : 2 * Y.card ≤ zSumSet.card := hz_summands
  have hzSum_pos : 0 < zSumSet.card := by omega
  obtain ⟨a₀, ha₀_mem⟩ := Finset.card_pos.mp hzSum_pos
  have ha₀U : a₀ ∈ X ∪ Y := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha₀_mem).1
  have hb₀U : z - a₀ ∈ X ∪ Y := Finset.mem_of_mem_erase (Finset.mem_filter.mp ha₀_mem).2
  have hz_ne_sMin : z ≠ sMin := fun h => hsMin_nodec a₀ ha₀U (z - a₀) hb₀U (by linarith)
  have hz_ne_sMax : z ≠ sMax := fun h => hsMax_nodec a₀ ha₀U (z - a₀) hb₀U (by linarith)
  have hor_summand : sMin ∈ zSumSet ∨ sMax ∈ zSumSet := by
    by_contra hneither
    have hnot1 : sMin ∉ zSumSet := fun h1 => hneither (Or.inl h1)
    have hnot2 : sMax ∉ zSumSet := fun h2 => hneither (Or.inr h2)
    have hsub1 : zSumSet ⊆ (X ∪ Y).erase z := Finset.filter_subset _ _
    have hsub2 : ({sMin, sMax} : Finset ℝ) ⊆ (X ∪ Y).erase z \ zSumSet := by
      intro x hx
      rw [Finset.mem_sdiff]
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hz_ne_sMin, hsMinU⟩, hnot1⟩
      · rw [Finset.mem_singleton.mp hx2]
        exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hz_ne_sMax, hsMaxU⟩, hnot2⟩
    have hpair_card : ({sMin, sMax} : Finset ℝ).card = 2 := Finset.card_pair hsMin_ne_sMax
    have hsdiff_card : 2 ≤ ((X ∪ Y).erase z \ zSumSet).card :=
      hpair_card ▸ Finset.card_le_card hsub2
    have htot : ((X ∪ Y).erase z \ zSumSet).card + zSumSet.card = ((X ∪ Y).erase z).card :=
      Finset.card_sdiff_add_card_eq_card hsub1
    have her_card : ((X ∪ Y).erase z).card = X.card + Y.card - 1 := by
      rw [Finset.card_erase_of_mem hzU, hU_card]
    omega
  -- Step 3: choose `(fStar, sStar)` with `sStar ∈ zSumSet`
  have hex_star : ∃ (fStar : ℝ →ₗ[ℚ] ℝ) (sStar : ℝ),
      sStar ∈ X ∧ sStar ∈ zSumSet ∧
      (∀ u ∈ X ∪ Y, u ≠ sStar → fStar sStar / sStar < fStar u / u) := by
    rcases hor_summand with hmin | hmax
    · exact ⟨f, sMin, hsMinX, hmin, hsMin_lt⟩
    · exact ⟨-f, sMax, hsMaxX, hmax, hsMax_lt⟩
  obtain ⟨fStar, sStar, hsStarX, hsStar_sum, hsStar_lt⟩ := hex_star
  have hsStarU : sStar ∈ X ∪ Y := Finset.mem_union_left Y hsStarX
  let β : ℝ →ₗ[ℚ] ℝ :=
    { toFun := fun v => fStar v - (fStar sStar / sStar) * v
      map_add' := fun v₁ v₂ => by simp [LinearMap.map_add]; ring
      map_smul' := fun q v => by rw [LinearMap.map_smul]; simp [Rat.smul_def]; ring }
  have hβ_sStar : β sStar = 0 := by
    dsimp [β]
    rw [div_mul_cancel₀ _ (ne_of_gt (hpos sStar hsStarU)), sub_self]
  have hβ_pos_ne : ∀ u ∈ X ∪ Y, u ≠ sStar → 0 < β u := by
    intro u hu hne
    have hmul : (fStar sStar / sStar) * u < fStar u :=
      (lt_div_iff₀ (hpos u hu)).mp (hsStar_lt u hu hne)
    dsimp [β]; linarith
  have hβ_nonneg : ∀ u ∈ X ∪ Y, 0 ≤ β u := by
    intro u hu
    by_cases h : u = sStar
    · subst h; rw [hβ_sStar]
    · exact le_of_lt (hβ_pos_ne u hu h)
  have hβ_posY : ∀ y ∈ Y, 0 < β y := by
    intro y hy
    refine hβ_pos_ne y (Finset.mem_union_right X hy) fun heq => ?_
    exact Finset.disjoint_left.mp hdisj hsStarX (heq ▸ hy)
  obtain ⟨w, hwU, _, hw_min, hw_pos, hw_summands⟩ :=
    cgg_lemma_6_1 huf hq β hβ_nonneg hβ_posY
  let a : ℝ := z - sStar
  have haU : a ∈ X ∪ Y := Finset.mem_of_mem_erase (Finset.mem_filter.mp hsStar_sum).2
  have ha_lt_z : a < z := by dsimp [a]; linarith [hpos sStar hsStarU]
  have hβ_az : β a = β z := by
    have h := congr_arg β (show a + sStar = z by dsimp [a]; ring)
    rwa [LinearMap.map_add, hβ_sStar, add_zero] at h
  have hw_ne_z : w ≠ z := by
    intro hwz
    have hle : w ≤ a := hw_min a haU (hwz ▸ hβ_az)
    linarith
  have hw_lt_z : w < z := lt_of_le_of_ne (hz_ge w hwU) hw_ne_z
  have hw_ne_sStar : w ≠ sStar := by
    intro hws
    have h0 : β w = 0 := hws ▸ hβ_sStar
    linarith
  let wSumSet := ((X ∪ Y).erase w).filter (fun b => w - b ∈ (X ∪ Y).erase w)
  have hwSum_ge : 2 * Y.card ≤ wSumSet.card := hw_summands
  have hz_not_wSum : z ∉ wSumSet := by
    intro hmem
    have hbzU : w - z ∈ X ∪ Y := Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).2
    have hpos_bz : 0 < w - z := hpos (w - z) hbzU
    linarith
  have hsStar_not_wSum : sStar ∉ wSumSet := by
    intro hmem
    let b : ℝ := w - sStar
    have hbU : b ∈ X ∪ Y := Finset.mem_of_mem_erase (Finset.mem_filter.mp hmem).2
    have hb_lt_w : b < w := by dsimp [b]; linarith [hpos sStar hsStarU]
    have hβ_bw : β b = β w := by
      have h := congr_arg β (show b + sStar = w by dsimp [b]; ring)
      rwa [LinearMap.map_add, hβ_sStar, add_zero] at h
    have hle : w ≤ b := hw_min b hbU hβ_bw
    linarith
  have hz_ne_sStar : z ≠ sStar :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hsStar_sum).1).1.symm
  have hsub1 : wSumSet ⊆ (X ∪ Y).erase w := Finset.filter_subset _ _
  have hsub2 : ({z, sStar} : Finset ℝ) ⊆ (X ∪ Y).erase w \ wSumSet := by
    intro x hx
    rw [Finset.mem_sdiff]
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hw_ne_z, hzU⟩, hz_not_wSum⟩
    · rw [Finset.mem_singleton.mp hx2]
      exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hw_ne_sStar, hsStarU⟩, hsStar_not_wSum⟩
  have hpair_card : ({z, sStar} : Finset ℝ).card = 2 := Finset.card_pair hz_ne_sStar
  have hsdiff_card : 2 ≤ ((X ∪ Y).erase w \ wSumSet).card :=
    hpair_card ▸ Finset.card_le_card hsub2
  have htot : ((X ∪ Y).erase w \ wSumSet).card + wSumSet.card = ((X ∪ Y).erase w).card :=
    Finset.card_sdiff_add_card_eq_card hsub1
  have her_card : ((X ∪ Y).erase w).card = X.card + Y.card - 1 := by
    rw [Finset.card_erase_of_mem hwU, hU_card]
  omega

/-- **Theorem 5.4 (Unconditional `ℕ` Form)**:
For every ultra-formal pseudo-rotation `(X, Y)`, `|Y| ≤ |X| - 3`. -/
theorem ultraFormalPseudoRotation_card_le {X Y : Finset ℝ}
    (huf : IsUltraFormalPseudoRotation X Y) :
    Y.card ≤ X.card - 3 := by
  rcases Nat.eq_zero_or_pos Y.card with h0 | hpos
  · omega
  · have h := ultraFormalPseudoRotation_add_three_le huf hpos
    omega


/-! ## Section 3: The Two-Row Linear Construction (`q ≥ 1`, `n ≥ 11q + 4`) -/

/-- Real evaluation `(r, k) ↦ r + k √2` of integer lattice points `(r, k) ∈ ℕ × ℕ`. -/
noncomputable def evalLabel (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2

lemma evalLabel_pos {p : ℕ × ℕ} (hr : 1 ≤ p.1) : 0 < evalLabel p := by
  dsimp [evalLabel]
  have h1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hr
  have h2 : 0 ≤ (p.2 : ℝ) * Real.sqrt 2 := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg 2)
  linarith

/-- `evalLabel` is globally injective on `ℕ × ℕ` because `√2` is irrational. -/
lemma evalLabel_injective : Function.Injective evalLabel := by
  intro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h
  dsimp [evalLabel] at h
  by_cases hk : k₁ = k₂
  · subst hk
    have hrR : (r₁ : ℝ) = (r₂ : ℝ) := by linarith
    have hr : r₁ = r₂ := by exact_mod_cast hrR
    rw [hr]
  · exfalso
    have hneR : (k₂ : ℝ) - (k₁ : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (fun heq => hk (by exact_mod_cast heq.symm))
    have hrat : Real.sqrt 2 = (((r₁ : ℚ) - (r₂ : ℚ)) / ((k₂ : ℚ) - (k₁ : ℚ)) : ℚ) := by
      push_cast
      rw [eq_div_iff hneR]
      linarith
    exact irrational_sqrt_two ⟨((r₁ : ℚ) - (r₂ : ℚ)) / ((k₂ : ℚ) - (k₁ : ℚ)), hrat.symm⟩

/-- Distinct lattice slopes `r₂ k₁ ≠ r₁ k₂` map under `evalLabel` to positive reals with
irrational ratio. -/
lemma irrational_evalLabel_div {p₁ p₂ : ℕ × ℕ} (hr₂ : 1 ≤ p₂.1)
    (hslope : p₂.1 * p₁.2 ≠ p₁.1 * p₂.2) :
    Irrational (evalLabel p₁ / evalLabel p₂) := by
  rintro ⟨q, hq⟩
  have hp₂_pos : 0 < evalLabel p₂ := evalLabel_pos hr₂
  have hmul : evalLabel p₁ = (q : ℝ) * evalLabel p₂ := by
    have := hq.symm
    rwa [div_eq_iff (ne_of_gt hp₂_pos)] at this
  dsimp [evalLabel] at hmul
  by_cases hden : (p₁.2 : ℚ) - q * (p₂.2 : ℚ) = 0
  · have hkQ : (p₁.2 : ℚ) = q * (p₂.2 : ℚ) := sub_eq_zero.mp hden
    have hkR : (p₁.2 : ℝ) = (q : ℝ) * (p₂.2 : ℝ) := by exact_mod_cast hkQ
    rw [hkR] at hmul
    have hrR : (p₁.1 : ℝ) = (q : ℝ) * (p₂.1 : ℝ) := by linarith
    have hrQ : (p₁.1 : ℚ) = q * (p₂.1 : ℚ) := by exact_mod_cast hrR
    have hcrossQ : ((p₂.1 * p₁.2 : ℕ) : ℚ) = ((p₁.1 * p₂.2 : ℕ) : ℚ) := by
      push_cast
      rw [hkQ, hrQ]
      ring
    exact hslope (by exact_mod_cast hcrossQ)
  · have hdenR : (p₁.2 : ℝ) - (q : ℝ) * (p₂.2 : ℝ) ≠ 0 := by
      have hcast : ((p₁.2 : ℚ) - q * (p₂.2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hden
      simpa using hcast
    have hsqrt : Real.sqrt 2 = ((q * (p₂.1 : ℚ) - (p₁.1 : ℚ)) / ((p₁.2 : ℚ) - q * (p₂.2 : ℚ)) : ℚ) := by
      push_cast
      rw [eq_div_iff hdenR]
      linarith
    exact irrational_sqrt_two ⟨(q * (p₂.1 : ℚ) - (p₁.1 : ℚ)) / ((p₁.2 : ℚ) - q * (p₂.2 : ℚ)), hsqrt.symm⟩

/-- `1` and `√2` are `ℚ`-linearly independent in `ℝ`, so `dim_ℚ span_ℚ {1, √2} = 2`. -/
private lemma finrank_span_one_sqrt_two :
    Module.finrank ℚ (Submodule.span ℚ ({(1 : ℝ), Real.sqrt 2} : Set ℝ)) = 2 := by
  let v : Fin 2 → ℝ := ![(1 : ℝ), Real.sqrt 2]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    dsimp [v] at hg
    simp only [Rat.smul_def, mul_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h1R : ((g 1 : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
      have hsq : Real.sqrt 2 = ((-g 0 / g 1 : ℚ) : ℝ) := by
        push_cast
        rw [eq_div_iff h1R]
        linarith
      exact irrational_sqrt_two ⟨-g 0 / g 1, hsq.symm⟩
    have hg0 : g 0 = 0 := by
      rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
      exact Rat.cast_eq_zero.mp hg
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hrange : Set.range v = ({(1 : ℝ), Real.sqrt 2} : Set ℝ) := by
    ext x
    simp [v, or_comm]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Any set of lattice points containing `(1, 0)` and `(1, M)` with `1 ≤ M` spans `span_ℚ {1, √2}`
and therefore has `ℚ`-rank `2`. -/
private lemma finrank_span_evalLabel_eq_two {S : Finset (ℕ × ℕ)} {M : ℕ}
    (h0 : (1, 0) ∈ S) (hM : (1, M) ∈ S) (hM_pos : 1 ≤ M) :
    Module.finrank ℚ (Submodule.span ℚ (((S.image evalLabel : Finset ℝ)) : Set ℝ)) = 2 := by
  have hEq :
      Submodule.span ℚ (((S.image evalLabel : Finset ℝ)) : Set ℝ) =
        Submodule.span ℚ ({(1 : ℝ), Real.sqrt 2} : Set ℝ) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rcases Finset.mem_coe.mp hx |> Finset.mem_image.mp with ⟨⟨r, k⟩, _, rfl⟩
      dsimp [evalLabel]
      have h1 : (1 : ℝ) ∈ Submodule.span ℚ ({(1 : ℝ), Real.sqrt 2} : Set ℝ) :=
        Submodule.subset_span (by simp)
      have h2 : Real.sqrt 2 ∈ Submodule.span ℚ ({(1 : ℝ), Real.sqrt 2} : Set ℝ) :=
        Submodule.subset_span (by simp)
      have hr_eq : (r : ℝ) = (r : ℚ) • (1 : ℝ) := by simp [Rat.smul_def]
      have hk_eq : (k : ℝ) * Real.sqrt 2 = (k : ℚ) • Real.sqrt 2 := by simp [Rat.smul_def]
      rw [hr_eq, hk_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | hx2
      · have hm : evalLabel (1, 0) ∈ S.image evalLabel := Finset.mem_image_of_mem _ h0
        have hev : evalLabel (1, 0) = 1 := by simp [evalLabel]
        rw [← hev]
        exact Submodule.subset_span (Finset.mem_coe.mpr hm)
      · rw [Set.mem_singleton_iff] at hx2
        subst hx2
        have hm0 : evalLabel (1, 0) ∈ Submodule.span ℚ (((S.image evalLabel : Finset ℝ)) : Set ℝ) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ h0))
        have hmM : evalLabel (1, M) ∈ Submodule.span ℚ (((S.image evalLabel : Finset ℝ)) : Set ℝ) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hM))
        have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        have hlin : Real.sqrt 2 = ((1 / (M : ℚ) : ℚ)) • (evalLabel (1, M) - evalLabel (1, 0)) := by
          rw [Rat.smul_def]
          dsimp [evalLabel]
          push_cast
          field_simp [hM_ne]
          ring
        rw [hlin]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmM hm0)
  rw [hEq, finrank_span_one_sqrt_two]

/-! ### Combinatorial Definitions of the Two-Row Point Set -/

/-- Largest odd integer `M ≤ n - 1` (`n - 1` if `n` is even, `n - 2` if `n` is odd). -/
def lastOdd (n : ℕ) : ℕ :=
  if n % 2 = 0 then n - 1 else n - 2

private lemma lastOdd_props {n q : ℕ} (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    11 * q + 2 ≤ lastOdd n ∧ lastOdd n % 2 = 1 ∧
    (n % 2 = 0 → lastOdd n + 1 = n) ∧ (n % 2 = 1 → lastOdd n + 2 = n) := by
  dsimp [lastOdd]
  split_ifs <;> omega

/-- Central block start `a = ⌊(M - q + 1) / 2⌋`. -/
def midStart (n q : ℕ) : ℕ :=
  (lastOdd n - q + 1) / 2

/-- Central index interval `J = {a, …, a + q - 1}` of length `q`. -/
def midBlock (n q : ℕ) : Finset ℕ :=
  Finset.Ico (midStart n q) (midStart n q + q)

/-- Base second-row column set `B = J ∪ (M + J) ∪ 2J`. -/
def upperBaseIdx (n q : ℕ) : Finset ℕ :=
  midBlock n q ∪ (midBlock n q).image (fun j => lastOdd n + j) ∪
    (midBlock n q).image (fun j => 2 * j)

/-- Full second-row column set (adding `M` when `n` is odd). -/
def upperIdx (n q : ℕ) : Finset ℕ :=
  if n % 2 = 1 then insert (lastOdd n) (upperBaseIdx n q) else upperBaseIdx n q

/-- First-row hole set `H = {k / 2 | k ∈ upperIdx n q ∧ k % 2 = 0}`. -/
def holeIdx (n q : ℕ) : Finset ℕ :=
  ((upperIdx n q).filter (fun k => k % 2 = 0)).image (fun k => k / 2)

/-- Surviving first-row column set `{0, …, M} \ H`. -/
def lowerIdx (n q : ℕ) : Finset ℕ :=
  Finset.range (lastOdd n + 1) \ holeIdx n q

/-- Placed first-row lattice points `{(1, i) | i ∈ lowerIdx n q}`. -/
def lowerPts (n q : ℕ) : Finset (ℕ × ℕ) :=
  (lowerIdx n q).image (fun i => (1, i))

/-- Placed second-row lattice points `{(2, k) | k ∈ upperIdx n q}`. -/
def upperPts (n q : ℕ) : Finset (ℕ × ℕ) :=
  (upperIdx n q).image (fun k => (2, k))

/-- All placed lattice points. -/
def allPts (n q : ℕ) : Finset (ℕ × ℕ) :=
  lowerPts n q ∪ upperPts n q

/-- Alternating lattice points `Y_pts = {(2, 2j) | j ∈ J}`. -/
def altPts (n q : ℕ) : Finset (ℕ × ℕ) :=
  ((midBlock n q).image (fun j => 2 * j)).image (fun k => (2, k))

/-- Non-alternating lattice points `X_pts = allPts \ altPts`. -/
def nonAltPts (n q : ℕ) : Finset (ℕ × ℕ) :=
  allPts n q \ altPts n q

/-- Integer twice-slope `2k / r` for points `(r, k)` with `r ∈ {1, 2}`. -/
def twiceSlope (p : ℕ × ℕ) : ℕ :=
  if p.1 = 1 then 2 * p.2 else p.2

/-! ### Exact Cardinality, Disjointness & Hole-Spacing Lemmas -/

private lemma card_filter_mod2_Ico_le (r : ℕ) :
    ∀ (q L : ℕ), ((Finset.Ico L (L + q)).filter (fun j => j % 2 = r)).card ≤ (q + 1) / 2
  | 0, L => by simp
  | 1, L => by
    have hsub : (Finset.Ico L (L + 1)).filter (fun j => j % 2 = r) ⊆ Finset.Ico L (L + 1) :=
      Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    simp at hle ⊢
    omega
  | q + 2, L => by
    have hsplit : Finset.Ico L (L + (q + 2)) = Finset.Ico L (L + 2) ∪ Finset.Ico (L + 2) (L + 2 + q) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico L (L + 2)) (Finset.Ico (L + 2) (L + 2 + q)) := by
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    have hpair : ((Finset.Ico L (L + 2)).filter (fun j => j % 2 = r)).card ≤ 1 := by
      have h2 : Finset.Ico L (L + 2) = {L, L + 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [h2]
      by_cases hL : L % 2 = r
      · have hL1 : (L + 1) % 2 ≠ r := by omega
        rw [Finset.filter_insert, Finset.filter_singleton]
        simp [hL, hL1]
      · rw [Finset.filter_insert]
        simp only [hL, ↓reduceIte]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
    have hih := card_filter_mod2_Ico_le r q (L + 2)
    omega

private lemma upperIdx_card {n q : ℕ} (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    (upperIdx n q).card = if n % 2 = 1 then 3 * q + 1 else 3 * q := by
  obtain ⟨hM_lo, hM_odd, _, _⟩ := lastOdd_props hq hn
  let M := lastOdd n
  let a := midStart n q
  have ha_def : a = (M - q + 1) / 2 := rfl
  let B1 := midBlock n q
  let B2 := B1.image (fun j => M + j)
  let B3 := B1.image (fun j => 2 * j)
  have hB1_card : B1.card = q := by simp [B1, midBlock]
  have hB2_card : B2.card = q := by
    rw [Finset.card_image_of_injective _ (fun x y h => by change M + x = M + y at h; omega), hB1_card]
  have hB3_card : B3.card = q := by
    rw [Finset.card_image_of_injective _ (fun x y h => by change 2 * x = 2 * y at h; omega), hB1_card]
  have hd12 : Disjoint B1 B2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
    simp only [B1, midBlock, Finset.mem_Ico] at hx1 hj
    omega
  have hd13 : Disjoint B1 B3 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx2 with ⟨j, hj, rfl⟩
    simp only [B1, midBlock, Finset.mem_Ico] at hx1 hj
    omega
  have hd23 : Disjoint B2 B3 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    rcases Finset.mem_image.mp hx1 with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, hj₂, heq⟩
    simp only [B1, midBlock, Finset.mem_Ico] at hj₁ hj₂
    omega
  have hbase_card : (upperBaseIdx n q).card = 3 * q := by
    change ((B1 ∪ B2) ∪ B3).card = 3 * q
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12, hB1_card, hB2_card, hB3_card]
    omega
  have hM_not_base : M ∉ upperBaseIdx n q := by
    intro hmem
    change M ∈ (B1 ∪ B2) ∪ B3 at hmem
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · simp only [B1, midBlock, Finset.mem_Ico] at h1; omega
    · rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
      simp only [B1, midBlock, Finset.mem_Ico] at hj; omega
    · rcases Finset.mem_image.mp h3 with ⟨j, _, heq⟩
      omega
  dsimp [upperIdx]
  split_ifs
  · rw [Finset.card_insert_of_notMem hM_not_base, hbase_card]
  · exact hbase_card

/-- Left, middle, and right components of `holeIdx n q`. -/
private def holeLeft (n q : ℕ) : Finset ℕ :=
  ((midBlock n q).filter (fun j => j % 2 = 0)).image (fun j => j / 2)

private def holeRight (n q : ℕ) : Finset ℕ :=
  ((midBlock n q).filter (fun j => j % 2 = 1)).image (fun j => (lastOdd n + j) / 2)

private lemma holeIdx_decomp {n q : ℕ} (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    holeIdx n q = holeLeft n q ∪ midBlock n q ∪ holeRight n q ∧
    Disjoint (holeLeft n q) (midBlock n q) ∧
    Disjoint (holeLeft n q) (holeRight n q) ∧
    Disjoint (midBlock n q) (holeRight n q) ∧
    (holeLeft n q).card ≤ (q + 1) / 2 ∧
    (holeRight n q).card ≤ (q + 1) / 2 ∧
    (holeIdx n q).card = 2 * q ∧
    holeIdx n q ⊆ Finset.range (lastOdd n + 1) := by
  obtain ⟨hM_lo, hM_odd, _, _⟩ := lastOdd_props hq hn
  let M := lastOdd n
  let a := midStart n q
  have ha_def : a = (M - q + 1) / 2 := rfl
  -- First show `(upperIdx n q).filter (· % 2 = 0) = (upperBaseIdx n q).filter (· % 2 = 0)`
  have hfil_upper :
      (upperIdx n q).filter (fun k => k % 2 = 0) =
        (upperBaseIdx n q).filter (fun k => k % 2 = 0) := by
    dsimp [upperIdx]
    split_ifs with hodd
    · rw [Finset.filter_insert]
      have hM_ne0 : ¬ lastOdd n % 2 = 0 := by omega
      simp [hM_ne0]
    · rfl
  have hEq : holeIdx n q = holeLeft n q ∪ midBlock n q ∪ holeRight n q := by
    ext x
    rw [holeIdx, hfil_upper]
    simp only [upperBaseIdx, holeLeft, holeRight, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨(hk1 | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, hk_ev⟩, rfl⟩
      · exact Or.inl (Or.inl ⟨k, ⟨hk1, hk_ev⟩, rfl⟩)
      · exact Or.inr ⟨j, ⟨hj, by omega⟩, rfl⟩
      · exact Or.inl (Or.inr (by simpa [Nat.mul_div_right j (by decide : 0 < 2)] using hj))
    · rintro ((⟨j, ⟨hj, hj_ev⟩, rfl⟩ | hx_mid) | ⟨j, ⟨hj, hj_odd⟩, rfl⟩)
      · exact ⟨j, ⟨Or.inl (Or.inl hj), hj_ev⟩, rfl⟩
      · exact ⟨2 * x, ⟨Or.inr ⟨x, hx_mid, rfl⟩, by omega⟩, by omega⟩
      · exact ⟨M + j, ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), by omega⟩, rfl⟩
  have hL_range : ∀ x ∈ holeLeft n q, x < a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).1
    simp only [midBlock, Finset.mem_Ico] at hj'
    omega
  have hM_range : ∀ x ∈ midBlock n q, a ≤ x ∧ x < a + q := by
    intro x hx
    simpa [midBlock, Finset.mem_Ico] using hx
  have hR_range : ∀ x ∈ holeRight n q, a + q ≤ x ∧ x ≤ M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.mp hj).1
    simp only [midBlock, Finset.mem_Ico] at hj'
    omega
  have hdLM : Disjoint (holeLeft n q) (midBlock n q) :=
    Finset.disjoint_left.mpr fun x hxL hxM => by
      have := hL_range x hxL; have := hM_range x hxM; omega
  have hdLR : Disjoint (holeLeft n q) (holeRight n q) :=
    Finset.disjoint_left.mpr fun x hxL hxR => by
      have := hL_range x hxL; have := hR_range x hxR; omega
  have hdMR : Disjoint (midBlock n q) (holeRight n q) :=
    Finset.disjoint_left.mpr fun x hxM hxR => by
      have := hM_range x hxM; have := hR_range x hxR; omega
  have hL_card_eq : (holeLeft n q).card = ((midBlock n q).filter (fun j => j % 2 = 0)).card := by
    refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq => ?_
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    change j₁ / 2 = j₂ / 2 at heq
    omega
  have hR_card_eq : (holeRight n q).card = ((midBlock n q).filter (fun j => j % 2 = 1)).card := by
    refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq => ?_
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    change (M + j₁) / 2 = (M + j₂) / 2 at heq
    omega
  have hL_le : (holeLeft n q).card ≤ (q + 1) / 2 := by
    rw [hL_card_eq]; exact card_filter_mod2_Ico_le 0 q a
  have hR_le : (holeRight n q).card ≤ (q + 1) / 2 := by
    rw [hR_card_eq]; exact card_filter_mod2_Ico_le 1 q a
  have hLR_sum : (holeLeft n q).card + (holeRight n q).card = q := by
    rw [hL_card_eq, hR_card_eq, ← Finset.card_union_of_disjoint]
    · have hunion : (midBlock n q).filter (fun j => j % 2 = 0) ∪
          (midBlock n q).filter (fun j => j % 2 = 1) = midBlock n q := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩) <;> exact hj
        · intro hj
          rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with h0 | h1
          · exact Or.inl ⟨hj, h0⟩
          · exact Or.inr ⟨hj, h1⟩
      rw [hunion]; simp [midBlock]
    · refine Finset.disjoint_left.mpr fun j hj0 hj1 => ?_
      have h0 := (Finset.mem_filter.mp hj0).2
      have h1 := (Finset.mem_filter.mp hj1).2
      omega
  have htot_card : (holeIdx n q).card = 2 * q := by
    rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdLR, hdMR⟩),
      Finset.card_union_of_disjoint hdLM]
    have hmid_card : (midBlock n q).card = q := by simp [midBlock]
    omega
  have hsub_range : holeIdx n q ⊆ Finset.range (M + 1) := by
    rw [hEq]
    intro x hx
    rw [Finset.mem_range]
    simp only [Finset.mem_union] at hx
    rcases hx with (hxL | hxM) | hxR
    · have := hL_range x hxL; omega
    · have := hM_range x hxM; omega
    · have := hR_range x hxR; omega
  exact ⟨hEq, hdLM, hdLR, hdMR, hL_le, hR_le, htot_card, hsub_range⟩

/-- Precise distance-from-endpoints inequalities for the three hole intervals. -/
private lemma hole_spacing_bounds {n q : ℕ} (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    let M := lastOdd n
    let h := (q + 1) / 2
    (∀ x ∈ holeLeft n q, 2 * q + h ≤ x ∧ 6 * q < M - x) ∧
    (∀ x ∈ midBlock n q, 4 * q + 2 * h ≤ x ∧ 4 * q + 2 * h ≤ M - x) ∧
    (∀ x ∈ holeRight n q, 6 * q < x ∧ 2 * q + h ≤ M - x) := by
  obtain ⟨hM_lo, hM_odd, _, _⟩ := lastOdd_props hq hn
  dsimp only
  let M := lastOdd n
  let a := midStart n q
  have ha_def : a = (M - q + 1) / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨hjI, hj_ev⟩
    simp only [midBlock, Finset.mem_Ico] at hjI
    omega
  · intro x hx
    simp only [midBlock, Finset.mem_Ico] at hx
    omega
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_filter.mp hj with ⟨hjI, hj_odd⟩
    simp only [midBlock, Finset.mem_Ico] at hjI
    omega

/-- `twiceSlope` is injective on `allPts n q`, ensuring pairwise distinct slopes across all
placed points. -/
private lemma twiceSlope_injOn_allPts (n q : ℕ) :
    Set.InjOn twiceSlope ((allPts n q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₁) with h1L | h1U <;>
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hp₂) with h2L | h2U
  · rcases Finset.mem_image.mp h1L with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp h2L with ⟨i₂, _, rfl⟩
    simp only [twiceSlope, ↓reduceIte] at heq
    have : i₁ = i₂ := by omega
    rw [this]
  · exfalso
    rcases Finset.mem_image.mp h1L with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp h2U with ⟨k₂, hk₂, rfl⟩
    simp [twiceSlope] at heq
    have hk_eq : k₂ = 2 * i₁ := by omega
    have hi_not : i₁ ∉ holeIdx n q := (Finset.mem_sdiff.mp hi₁).2
    apply hi_not
    rw [holeIdx, Finset.mem_image]
    exact ⟨k₂, Finset.mem_filter.mpr ⟨hk₂, by omega⟩, by omega⟩
  · exfalso
    rcases Finset.mem_image.mp h1U with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp h2L with ⟨i₂, hi₂, rfl⟩
    simp [twiceSlope] at heq
    have hk_eq : k₁ = 2 * i₂ := by omega
    have hi_not : i₂ ∉ holeIdx n q := (Finset.mem_sdiff.mp hi₂).2
    apply hi_not
    rw [holeIdx, Finset.mem_image]
    exact ⟨k₁, Finset.mem_filter.mpr ⟨hk₁, by omega⟩, by omega⟩
  · rcases Finset.mem_image.mp h1U with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp h2U with ⟨k₂, _, rfl⟩
    simp [twiceSlope] at heq
    rw [heq]

private lemma mem_allPts_row {n q : ℕ} {p : ℕ × ℕ} (hp : p ∈ allPts n q) :
    p.1 = 1 ∨ p.1 = 2 := by
  rcases Finset.mem_union.mp hp with hL | hU
  · rcases Finset.mem_image.mp hL with ⟨_, _, rfl⟩; exact Or.inl rfl
  · rcases Finset.mem_image.mp hU with ⟨_, _, rfl⟩; exact Or.inr rfl

private lemma cross_ne_of_twiceSlope_ne {n q : ℕ} {p₁ p₂ : ℕ × ℕ}
    (hp₁ : p₁ ∈ allPts n q) (hp₂ : p₂ ∈ allPts n q) (hne : p₁ ≠ p₂) :
    p₂.1 * p₁.2 ≠ p₁.1 * p₂.2 := by
  have hts : twiceSlope p₁ ≠ twiceSlope p₂ := fun h =>
    hne (twiceSlope_injOn_allPts n q (Finset.mem_coe.mpr hp₁) (Finset.mem_coe.mpr hp₂) h)
  rcases mem_allPts_row hp₁ with h1 | h1 <;> rcases mem_allPts_row hp₂ with h2 | h2
  all_goals
    simp [twiceSlope, h1, h2] at hts
    rw [h1, h2]
    omega

private lemma nonAltPts_and_altPts_cards {n q : ℕ} (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    altPts n q ⊆ allPts n q ∧
    (altPts n q).card = q ∧
    (nonAltPts n q).card = n ∧
    (1, 0) ∈ allPts n q ∧
    (1, lastOdd n) ∈ allPts n q := by
  obtain ⟨hM_lo, hM_odd, h_even, h_odd⟩ := lastOdd_props hq hn
  obtain ⟨hH_eq, _, _, _, _, _, hH_card, hH_sub⟩ := holeIdx_decomp hq hn
  obtain ⟨hspL, hspM, hspR⟩ := hole_spacing_bounds hq hn
  have halt_sub_upper : altPts n q ⊆ upperPts n q := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    refine Finset.mem_image_of_mem _ ?_
    have hbase : k ∈ upperBaseIdx n q := Finset.mem_union_right _ hk
    dsimp [upperIdx]
    split_ifs
    · exact Finset.mem_insert_of_mem hbase
    · exact hbase
  have halt_sub_all : altPts n q ⊆ allPts n q :=
    halt_sub_upper.trans Finset.subset_union_right
  have halt_card : (altPts n q).card = q := by
    dsimp [altPts]
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      Finset.card_image_of_injective _ (fun a b h => by change 2 * a = 2 * b at h; omega)]
    simp [midBlock]
  have hdisj_LU : Disjoint (lowerPts n q) (upperPts n q) := by
    refine Finset.disjoint_left.mpr fun p hpL hpU => ?_
    rcases Finset.mem_image.mp hpL with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hpU with ⟨_, _, heq⟩
    cases heq
  have hlower_card : (lowerPts n q).card = lastOdd n + 1 - 2 * q := by
    rw [lowerPts, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      lowerIdx, Finset.card_sdiff]
    rw [Finset.inter_eq_left.mpr hH_sub, hH_card, Finset.card_range]
  have hupper_card : (upperPts n q).card = if n % 2 = 1 then 3 * q + 1 else 3 * q := by
    rw [upperPts, Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
      upperIdx_card hq hn]
  have hall_card : (allPts n q).card = n + q := by
    rw [allPts, Finset.card_union_of_disjoint hdisj_LU, hlower_card, hupper_card]
    by_cases hpar : n % 2 = 1
    · simp only [hpar, ↓reduceIte]; have := h_odd hpar; omega
    · simp only [hpar, ↓reduceIte]; have := h_even (by omega); omega
  have hnonAlt_card : (nonAltPts n q).card = n := by
    rw [nonAltPts, Finset.card_sdiff, Finset.inter_eq_left.mpr halt_sub_all, hall_card, halt_card]
    omega
  have h0_mem : (1, 0) ∈ allPts n q := by
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
    rw [lowerIdx, Finset.mem_sdiff]
    refine ⟨Finset.mem_range.mpr (by omega), fun h0 => ?_⟩
    rw [hH_eq] at h0
    simp only [Finset.mem_union] at h0
    rcases h0 with (hL | hM) | hR
    · have := (hspL 0 hL).1; omega
    · have := (hspM 0 hM).1; omega
    · have := (hspR 0 hR).1; omega
  have hM_mem : (1, lastOdd n) ∈ allPts n q := by
    refine Finset.mem_union_left _ (Finset.mem_image_of_mem _ ?_)
    rw [lowerIdx, Finset.mem_sdiff]
    refine ⟨Finset.mem_range.mpr (by omega), fun hM => ?_⟩
    rw [hH_eq] at hM
    simp only [Finset.mem_union] at hM
    rcases hM with (hL | hMid) | hR
    · have := (hspL (lastOdd n) hL).2; omega
    · have := (hspM (lastOdd n) hMid).2; omega
    · have := (hspR (lastOdd n) hR).2; omega
  exact ⟨halt_sub_all, halt_card, hnonAlt_card, h0_mem, hM_mem⟩

/-! ### Pair-Counting & Matching Verification `(P)` for the Two-Row Construction -/

/-- Candidate smaller indices `i ∈ [0, M]` forming pairs `(i, S - i)` in `[0, M]` with `i < S - i`. -/
private def candFirstRowIdx (M S : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter (fun i => 2 * i < S ∧ S - i ≤ M)

private lemma candFirstRowIdx_card {M S : ℕ} (hS : S ≤ 2 * M) :
    (candFirstRowIdx M S).card = (min S (2 * M - S) + 1) / 2 := by
  by_cases hSM : S ≤ M
  · have hEq : candFirstRowIdx M S = Finset.range ((S + 1) / 2) := by
      ext i
      simp only [candFirstRowIdx, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hEq, Finset.card_range, Nat.min_eq_left (by omega : S ≤ 2 * M - S)]
  · have hEq : candFirstRowIdx M S = Finset.Ico (S - M) ((S + 1) / 2) := by
      ext i
      simp only [candFirstRowIdx, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hEq, Nat.card_Ico, Nat.min_eq_right (by omega : 2 * M - S ≤ S)]
    omega

/-- Surviving first-row smaller indices `i` where both `i` and `S - i` lie in `lowerIdx n q`. -/
private def survFirstRowIdx (n q S : ℕ) : Finset ℕ :=
  (candFirstRowIdx (lastOdd n) S).filter
    (fun i => i ∉ holeIdx n q ∧ S - i ∉ holeIdx n q)

private lemma mem_survFirstRowIdx {n q S i : ℕ} (hi : i ∈ survFirstRowIdx n q S) :
    2 * i < S ∧ i ∈ lowerIdx n q ∧ S - i ∈ lowerIdx n q := by
  rcases Finset.mem_filter.mp hi with ⟨hcand, hi_nh, hSi_nh⟩
  rcases Finset.mem_filter.mp hcand with ⟨hrange, hlt, hle⟩
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨hrange, hi_nh⟩,
    Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hSi_nh⟩⟩

/-- Interior-slope lower bound: whenever `D = min(S, 2M - S) ≥ 2q + 2h - 1`, at least `q`
first-row symmetric pairs survive all hole deletions. -/
private lemma survFirstRowIdx_card_ge_q {n q S : ℕ}
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n)
    (hS_hi : S ≤ 2 * lastOdd n)
    (hD_lo : 2 * q + 2 * ((q + 1) / 2) - 1 ≤ min S (2 * lastOdd n - S)) :
    q ≤ (survFirstRowIdx n q S).card := by
  let M := lastOdd n
  let h := (q + 1) / 2
  let D := min S (2 * M - S)
  obtain ⟨hH_eq, hdLM, hdLR, hdMR, hL_le, hR_le, hH_card, _⟩ := holeIdx_decomp hq hn
  obtain ⟨hspL, hspM, hspR⟩ := hole_spacing_bounds hq hn
  let activeHoles : Finset ℕ :=
    (holeIdx n q).filter (fun x => if S ≤ M then x ≤ S else S - M ≤ x)
  -- Each eliminated candidate `i ∈ cand \ surv` maps from some `x ∈ activeHoles` via `min x (S - x)`
  have hdiff_sub :
      candFirstRowIdx M S \ survFirstRowIdx n q S ⊆
        activeHoles.image (fun x => min x (S - x)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hcand, hnot_surv⟩
    rcases Finset.mem_filter.mp hcand with ⟨hrange, h2i, hSi_le⟩
    rw [Finset.mem_range] at hrange
    have hhit : i ∈ holeIdx n q ∨ S - i ∈ holeIdx n q := by
      by_contra hboth
      exact hnot_surv (Finset.mem_filter.mpr ⟨hcand, fun h1 => hboth (Or.inl h1),
        fun h2 => hboth (Or.inr h2)⟩)
    rw [Finset.mem_image]
    rcases hhit with hiH | hSiH
    · refine ⟨i, Finset.mem_filter.mpr ⟨hiH, ?_⟩, by omega⟩
      split_ifs <;> omega
    · refine ⟨S - i, Finset.mem_filter.mpr ⟨hSiH, ?_⟩, by omega⟩
      split_ifs <;> omega
  have hdiff_le : (candFirstRowIdx M S \ survFirstRowIdx n q S).card ≤ activeHoles.card :=
    (Finset.card_le_card hdiff_sub).trans Finset.card_image_le
  have hsurv_sub : survFirstRowIdx n q S ⊆ candFirstRowIdx M S := Finset.filter_subset _ _
  have htot := Finset.card_sdiff_add_card_eq_card hsurv_sub
  have hcand_eq : (candFirstRowIdx M S).card = (D + 1) / 2 := candFirstRowIdx_card hS_hi
  -- Bound `activeHoles.card` across the three distance tiers of `D`
  by_cases hD1 : 6 * q - 1 ≤ D
  · have hact_le : activeHoles.card ≤ 2 * q :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hH_card
    omega
  · by_cases hD2 : 4 * q + 2 * h - 1 ≤ D
    · -- `D < 6q - 1 < 6q`, so the far outer interval misses `activeHoles`
      have hact_le : activeHoles.card ≤ q + h := by
        by_cases hSM : S ≤ M
        · have hsub : activeHoles ⊆ holeLeft n q ∪ midBlock n q := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxH, hxW⟩
            simp only [hSM, ↓reduceIte] at hxW
            rw [hH_eq] at hxH
            rcases Finset.mem_union.mp hxH with hLM | hxR
            · exact hLM
            · exfalso
              have := (hspR x hxR).1
              have hDS : D = S := Nat.min_eq_left (by omega)
              omega
          calc
            activeHoles.card ≤ (holeLeft n q ∪ midBlock n q).card := Finset.card_le_card hsub
            _ = (holeLeft n q).card + (midBlock n q).card := Finset.card_union_of_disjoint hdLM
            _ ≤ h + q := by simp [midBlock]; omega
            _ = q + h := Nat.add_comm _ _
        · have hsub : activeHoles ⊆ midBlock n q ∪ holeRight n q := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxH, hxW⟩
            simp only [hSM, ↓reduceIte] at hxW
            rw [hH_eq] at hxH
            simp only [Finset.mem_union] at hxH
            rcases hxH with (hxL | hxM) | hxR
            · exfalso
              have := (hspL x hxL).2
              have hDS : D = 2 * M - S := Nat.min_eq_right (by omega)
              omega
            · exact Finset.mem_union_left _ hxM
            · exact Finset.mem_union_right _ hxR
          calc
            activeHoles.card ≤ (midBlock n q ∪ holeRight n q).card := Finset.card_le_card hsub
            _ = (midBlock n q).card + (holeRight n q).card := Finset.card_union_of_disjoint hdMR
            _ ≤ q + h := by simp [midBlock]; omega
      omega
    · -- `2q + 2h - 1 ≤ D < 4q + 2h - 1`, so only the near outer interval can meet `activeHoles`
      have hact_le : activeHoles.card ≤ h := by
        by_cases hSM : S ≤ M
        · have hsub : activeHoles ⊆ holeLeft n q := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxH, hxW⟩
            simp only [hSM, ↓reduceIte] at hxW
            have hDS : D = S := Nat.min_eq_left (by omega)
            rw [hH_eq] at hxH
            simp only [Finset.mem_union] at hxH
            rcases hxH with (hxL | hxM) | hxR
            · exact hxL
            · exfalso; have := (hspM x hxM).1; omega
            · exfalso; have := (hspR x hxR).1; omega
          exact (Finset.card_le_card hsub).trans hL_le
        · have hsub : activeHoles ⊆ holeRight n q := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxH, hxW⟩
            simp only [hSM, ↓reduceIte] at hxW
            have hDS : D = 2 * M - S := Nat.min_eq_right (by omega)
            rw [hH_eq] at hxH
            simp only [Finset.mem_union] at hxH
            rcases hxH with (hxL | hxM) | hxR
            · exfalso; have := (hspL x hxL).2; omega
            · exfalso; have := (hspM x hxM).2; omega
            · exact hxR
          exact (Finset.card_le_card hsub).trans hR_le
      omega

/-- Every second-row point `(2, k) ∈ upperPts n q` lies strictly in the interior slope regime
`2q + 2h - 1 ≤ min(k, 2M - k)` and satisfies `k ≤ 2M`. -/
private lemma upperPts_twiceSlope_interior {n q k : ℕ}
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) (hk : k ∈ upperIdx n q) :
    k ≤ 2 * lastOdd n ∧
    2 * q + 2 * ((q + 1) / 2) - 1 ≤ min k (2 * lastOdd n - k) := by
  obtain ⟨hM_lo, _, _, _⟩ := lastOdd_props hq hn
  let M := lastOdd n
  let a := midStart n q
  have ha_def : a = (M - q + 1) / 2 := rfl
  have hk_base : k = M ∨ k ∈ upperBaseIdx n q := by
    dsimp [upperIdx] at hk
    split_ifs at hk with hodd
    · exact Finset.mem_insert.mp hk
    · exact Or.inr hk
  rcases hk_base with rfl | hkb
  · omega
  · dsimp [upperBaseIdx] at hkb
    simp only [Finset.mem_union] at hkb
    rcases hkb with (hk1 | hk2) | hk3
    · simp only [midBlock, Finset.mem_Ico] at hk1; omega
    · rcases Finset.mem_image.mp hk2 with ⟨j, hj, rfl⟩
      simp only [midBlock, Finset.mem_Ico] at hj; omega
    · rcases Finset.mem_image.mp hk3 with ⟨j, hj, rfl⟩
      simp only [midBlock, Finset.mem_Ico] at hj; omega

/-- Turn a set `T : Finset ℕ` of surviving first-row smaller indices `i` (`2i < S`) into `T.card`
pairwise disjoint `{1, 2}`-matched pairs in `partnerSet X Y (evalLabel p)` where `S = twiceSlope p`. -/
private lemma firstRow_pairs_from_subset {n q : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ allPts n q)
    (T : Finset ℕ) (hT : T ⊆ survFirstRowIdx n q (twiceSlope p)) :
    let X := (nonAltPts n q).image evalLabel
    let Y := (altPts n q).image evalLabel
    let z := evalLabel p
    let mkPair : ℕ → Finset ℝ := fun i =>
      {evalLabel (1, i), evalLabel (1, twiceSlope p - i)}
    (∀ P ∈ T.image mkPair, IsUnitOrDoubleMatchedPair (partnerSet X Y z) z P) ∧
    ((T.image mkPair : Finset (Finset ℝ)) : Set (Finset ℝ)).PairwiseDisjoint id ∧
    (T.image mkPair).card = T.card ∧
    (∀ P ∈ T.image mkPair, ∀ w ∈ P, ∃ i ∈ lowerIdx n q, w = evalLabel (1, i)) := by
  classical
  intro X Y z mkPair
  have hU_eq : X ∪ Y = (allPts n q).image evalLabel := by
    dsimp [X, Y, nonAltPts]
    rw [← Finset.image_union, Finset.sdiff_union_of_subset]
    -- Show `altPts n q ⊆ allPts n q` directly
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ ?_)
    dsimp [upperIdx]
    split_ifs
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hk)
    · exact Finset.mem_union_right _ hk
  let S := twiceSlope p
  have hdisj_pairs : ∀ i₁ ∈ T, ∀ i₂ ∈ T, i₁ ≠ i₂ → Disjoint (mkPair i₁) (mkPair i₂) := by
    intro i₁ hi₁ i₂ hi₂ hne
    obtain ⟨hlt₁, _, _⟩ := mem_survFirstRowIdx (hT hi₁)
    obtain ⟨hlt₂, _, _⟩ := mem_survFirstRowIdx (hT hi₂)
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    have h1 : w = evalLabel (1, i₁) ∨ w = evalLabel (1, S - i₁) := by
      simpa [mkPair] using hw1
    have h2 : w = evalLabel (1, i₂) ∨ w = evalLabel (1, S - i₂) := by
      simpa [mkPair] using hw2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
    · have := Prod.mk.inj (evalLabel_injective heq); omega
    · have := Prod.mk.inj (evalLabel_injective heq); omega
    · have := Prod.mk.inj (evalLabel_injective heq); omega
    · have := Prod.mk.inj (evalLabel_injective heq); omega
  have hmk_inj : Set.InjOn mkPair (T : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hEq
    by_contra hne
    have hd := hdisj_pairs i₁ hi₁ i₂ hi₂ hne
    rw [hEq, Finset.disjoint_self_iff_empty] at hd
    have hmem : evalLabel (1, i₂) ∈ mkPair i₂ := Finset.mem_insert_self _ _
    rw [hd] at hmem
    exact Finset.notMem_empty _ hmem
  refine ⟨?_, ?_, Finset.card_image_of_injOn hmk_inj, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
    obtain ⟨hlt, hiL, hSiL⟩ := mem_survFirstRowIdx (hT hi)
    have hpair_ne : evalLabel (1, i) ≠ evalLabel (1, S - i) := fun h => by
      have := Prod.mk.inj (evalLabel_injective h); omega
    have hi_ne_p : (1, i) ≠ p := by
      intro heq
      have hlt' : 2 * i < twiceSlope p := hlt
      rw [← heq] at hlt'
      simp [twiceSlope] at hlt'
    have hSi_ne_p : (1, S - i) ≠ p := by
      intro heq
      have heq2 : S - i = p.2 := congrArg Prod.snd heq
      have hp1 : p.1 = 1 := (congrArg Prod.fst heq).symm
      have hS_eq : S = 2 * p.2 := by simp [S, twiceSlope, hp1]
      omega
    have hi_in_W : evalLabel (1, i) ∈ partnerSet X Y z := by
      refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · exact fun h => hi_ne_p (evalLabel_injective h)
      · rw [hU_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiL))
    have hSi_in_W : evalLabel (1, S - i) ∈ partnerSet X Y z := by
      refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
      · exact fun h => hSi_ne_p (evalLabel_injective h)
      · rw [hU_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hSiL))
    refine ⟨?_, Finset.card_pair hpair_ne, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw2
      · exact hi_in_W
      · rw [Finset.mem_singleton.mp hw2]; exact hSi_in_W
    · dsimp [mkPair]
      rw [Finset.sum_pair hpair_ne]
      have hadd_nat : i + (S - i) = S := by omega
      have hadd_real : (i : ℝ) + ((S - i : ℕ) : ℝ) = (S : ℝ) := by exact_mod_cast hadd_nat
      have hsum_eval : evalLabel (1, i) + evalLabel (1, S - i) = 2 + (S : ℝ) * Real.sqrt 2 := by
        dsimp [evalLabel]
        calc
          ((1 : ℕ) : ℝ) + (i : ℝ) * Real.sqrt 2 + (((1 : ℕ) : ℝ) + ((S - i : ℕ) : ℝ) * Real.sqrt 2)
              = 2 + ((i : ℝ) + ((S - i : ℕ) : ℝ)) * Real.sqrt 2 := by push_cast; ring
          _ = 2 + (S : ℝ) * Real.sqrt 2 := by rw [hadd_real]
      rw [hsum_eval]
      rcases mem_allPts_row hp with hrow1 | hrow2
      · right
        have hS_eq : S = 2 * p.2 := by simp [S, twiceSlope, hrow1]
        dsimp [z, evalLabel]
        rw [hrow1, hS_eq]
        push_cast
        ring
      · left
        have hS_eq : S = p.2 := by simp [S, twiceSlope, hrow2]
        dsimp [z, evalLabel]
        rw [hrow2, hS_eq]
        push_cast
        ring
  · intro P₁ hP₁ P₂ hP₂ hne
    rcases Finset.mem_coe.mp hP₁ |> Finset.mem_image.mp with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_coe.mp hP₂ |> Finset.mem_image.mp with ⟨i₂, hi₂, rfl⟩
    exact hdisj_pairs i₁ hi₁ i₂ hi₂ (fun h => hne (h ▸ rfl))
  · intro P hP w hw
    rcases Finset.mem_image.mp hP with ⟨i, hi, rfl⟩
    obtain ⟨_, hiL, hSiL⟩ := mem_survFirstRowIdx (hT hi)
    rcases Finset.mem_insert.mp hw with rfl | hw2
    · exact ⟨i, hiL, rfl⟩
    · rw [Finset.mem_singleton.mp hw2]
      exact ⟨S - i, hSiL, rfl⟩

/-- Near-endpoint first-row indices `{i₀ - t | 1 ≤ t ≤ m}` survive hole deletion whenever
`d₀ = min(i₀, M - i₀) < q + h` and `m ≤ min(d₀, q)`. -/
private lemma near_endpoint_offsets_survive {n q i₀ m : ℕ}
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n)
    (hi₀ : i₀ ≤ lastOdd n)
    (hd₀ : min i₀ (lastOdd n - i₀) < q + (q + 1) / 2)
    (hm : m ≤ min (min i₀ (lastOdd n - i₀)) q) :
    let T := (Finset.Ico 1 (m + 1)).image (fun t => i₀ - t)
    T.card = m ∧ T ⊆ survFirstRowIdx n q (2 * i₀) := by
  obtain ⟨hM_lo, _, _, _⟩ := lastOdd_props hq hn
  obtain ⟨hH_eq, _, _, _, _, _, _, _⟩ := holeIdx_decomp hq hn
  obtain ⟨hspL, hspM, hspR⟩ := hole_spacing_bounds hq hn
  intro T
  have hT_card : T.card = m := by
    dsimp [T]
    rw [Finset.card_image_of_injOn]
    · simp
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_Ico] at ht₁ ht₂
      change i₀ - t₁ = i₀ - t₂ at heq
      omega
  refine ⟨hT_card, fun idx hidx => ?_⟩
  rcases Finset.mem_image.mp hidx with ⟨t, ht, rfl⟩
  rw [Finset.mem_Ico] at ht
  have hcand : i₀ - t ∈ candFirstRowIdx (lastOdd n) (2 * i₀) := by
    rw [candFirstRowIdx, Finset.mem_filter, Finset.mem_range]
    omega
  have hno_hole_near : ∀ x : ℕ, x ≤ lastOdd n →
      (x < 2 * q + (q + 1) / 2 ∨ lastOdd n - x < 2 * q + (q + 1) / 2) →
      x ∉ holeIdx n q := by
    intro x _ hnear hxH
    rw [hH_eq] at hxH
    simp only [Finset.mem_union] at hxH
    rcases hxH with (hL | hMid) | hR
    · have := hspL x hL; omega
    · have := hspM x hMid; omega
    · have := hspR x hR; omega
  refine Finset.mem_filter.mpr ⟨hcand, ?_, ?_⟩
  · refine hno_hole_near (i₀ - t) (by omega) ?_
    by_cases hside : i₀ ≤ lastOdd n - i₀
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · have hpartner : 2 * i₀ - (i₀ - t) = i₀ + t := by omega
    rw [hpartner]
    refine hno_hole_near (i₀ + t) (by omega) ?_
    by_cases hside : i₀ ≤ lastOdd n - i₀
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- **Master Matching Verification `(P)` (with `{1, 2}` Multipliers)**:
For all `q ≥ 1`, `n ≥ 11q + 4`, and every target `p ∈ allPts n q`, `partnerSet X Y (evalLabel p)`
contains `q` pairwise disjoint `{1, 2}`-matched pairs. -/
private lemma twoRow_hasUnitOrDoubleMatchedPairs {n q : ℕ}
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) (p : ℕ × ℕ) (hp : p ∈ allPts n q) :
    let X := (nonAltPts n q).image evalLabel
    let Y := (altPts n q).image evalLabel
    let z := evalLabel p
    ∃ M : Finset (Finset ℝ),
      (∀ P ∈ M, IsUnitOrDoubleMatchedPair (partnerSet X Y z) z P) ∧
      (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
      M.card = q := by
  classical
  intro X Y z
  obtain ⟨halt_sub_all, _, _, _, _⟩ := nonAltPts_and_altPts_cards hq hn
  have hU_eq : X ∪ Y = (allPts n q).image evalLabel := by
    dsimp [X, Y, nonAltPts]
    rw [← Finset.image_union, Finset.sdiff_union_of_subset halt_sub_all]
  let M_odd := lastOdd n
  let h := (q + 1) / 2
  rcases Finset.mem_union.mp hp with hpL | hpU
  · -- First-row target `p = (1, i₀)`
    rcases Finset.mem_image.mp hpL with ⟨i₀, hi₀L, rfl⟩
    have hi₀_le : i₀ ≤ M_odd := by
      have hr := (Finset.mem_sdiff.mp hi₀L).1
      rw [Finset.mem_range] at hr
      omega
    let d₀ := min i₀ (M_odd - i₀)
    by_cases hd_far : q + h ≤ d₀
    · -- Interior first-row target: `min(2i₀, 2M - 2i₀) = 2d₀ ≥ 2q + 2h`
      have hsurv := survFirstRowIdx_card_ge_q hq hn (S := 2 * i₀)
        (by omega) (by dsimp [d₀, h, M_odd] at hd_far ⊢; omega)
      have hts : twiceSlope (1, i₀) = 2 * i₀ := rfl
      rw [← hts] at hsurv
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsurv
      obtain ⟨hP, hD, hC, _⟩ := firstRow_pairs_from_subset hp T hT_sub
      exact ⟨_, hP, hD, hC.trans hT_card⟩
    · -- Near-endpoint first-row target: `d₀ < q + h`
      by_cases hd_mid : q ≤ d₀
      · -- `q ≤ d₀ < q + h`: take `q` localized symmetric first-row offsets
        obtain ⟨hT_card, hT_sub⟩ := near_endpoint_offsets_survive (n := n) (q := q)
          (i₀ := i₀) (m := q) hq hn hi₀_le (by omega) (by omega)
        have hts : twiceSlope (1, i₀) = 2 * i₀ := rfl
        rw [← hts] at hT_sub
        obtain ⟨hP, hD, hC, _⟩ := firstRow_pairs_from_subset hp _ hT_sub
        exact ⟨_, hP, hD, hC.trans hT_card⟩
      · -- `d₀ < q`: combine `d₀` symmetric first-row pairs with `q - d₀` mixed endpoint pairs
        obtain ⟨hT_card, hT_sub⟩ := near_endpoint_offsets_survive (n := n) (q := q)
          (i₀ := i₀) (m := d₀) hq hn hi₀_le (by omega) (by omega)
        have hts : twiceSlope (1, i₀) = 2 * i₀ := rfl
        rw [← hts] at hT_sub
        obtain ⟨hP1, hD1, hC1, hRow1⟩ := firstRow_pairs_from_subset hp _ hT_sub
        let M1 := ((Finset.Ico 1 (d₀ + 1)).image (fun t => i₀ - t)).image
          (fun i => ({evalLabel (1, i), evalLabel (1, twiceSlope (1, i₀) - i)} : Finset ℝ))
        have hM1_card : M1.card = d₀ := hC1.trans hT_card
        -- Construct `M2` of cardinality `q - d₀` depending on whether `i₀ ≤ M_odd - i₀`
        let a := midStart n q
        let J_tail : Finset ℕ := Finset.Ico (a + d₀) (a + q)
        have hJ_tail_card : J_tail.card = q - d₀ := by simp [J_tail]; omega
        let posPartnerIdx : ℕ → ℕ := fun u =>
          if i₀ ≤ M_odd - i₀ then u else M_odd + (u - d₀)
        let negHalfSourceIdx : ℕ → ℕ := fun u =>
          if i₀ ≤ M_odd - i₀ then u - d₀ else u
        let mkMix : ℕ → Finset ℝ := fun u =>
          {evalLabel (2, posPartnerIdx u), -(evalLabel (2, 2 * negHalfSourceIdx u)) / 2}
        let M2 : Finset (Finset ℝ) := J_tail.image mkMix
        -- Exact pair-sum identity `(∑ w ∈ mkMix u, w) = z` for `u ∈ J_tail`
        have hmix_sum : ∀ u ∈ J_tail,
            (∑ w ∈ mkMix u, w) = z := by
          intro u hu
          rw [Finset.mem_Ico] at hu
          let wPos := evalLabel (2, posPartnerIdx u)
          let yAlt := evalLabel (2, 2 * negHalfSourceIdx u)
          have hwPos_pos : 0 < wPos := evalLabel_pos (by simp)
          have hyAlt_pos : 0 < yAlt := evalLabel_pos (by simp)
          have hpair_ne : wPos ≠ -yAlt / 2 := by linarith
          change ∑ w ∈ ({wPos, -yAlt / 2} : Finset ℝ), w = evalLabel (1, i₀)
          rw [Finset.sum_pair hpair_ne]
          dsimp [wPos, yAlt, evalLabel, posPartnerIdx, negHalfSourceIdx]
          split_ifs with hside
          · have hd_eq : d₀ = i₀ := Nat.min_eq_left hside
            have hnat : u = (u - d₀) + i₀ := by omega
            have hreal : (u : ℝ) = ((u - d₀ : ℕ) : ℝ) + (i₀ : ℝ) := by exact_mod_cast hnat
            push_cast
            rw [hreal]
            ring
          · have hd_eq : d₀ = M_odd - i₀ := Nat.min_eq_right (by omega)
            have hnat : M_odd + (u - d₀) = u + i₀ := by omega
            have hreal : ((M_odd + (u - d₀) : ℕ) : ℝ) = (u : ℝ) + (i₀ : ℝ) := by exact_mod_cast hnat
            rw [hreal]
            push_cast
            ring
        -- Verify properties of `mkMix u` for `u ∈ J_tail`
        have hmix_props : ∀ u ∈ J_tail,
            posPartnerIdx u ∈ upperIdx n q ∧
            negHalfSourceIdx u ∈ midBlock n q ∧
            IsUnitOrDoubleMatchedPair (partnerSet X Y z) z (mkMix u) := by
          intro u hu
          have hsum_u := hmix_sum u hu
          rw [Finset.mem_Ico] at hu
          have hpos_mem_base : posPartnerIdx u ∈ upperBaseIdx n q := by
            dsimp [posPartnerIdx]
            split_ifs with hside
            · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
              rw [midBlock, Finset.mem_Ico]; omega
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              rw [Finset.mem_image]
              refine ⟨u - d₀, ?_, rfl⟩
              rw [midBlock, Finset.mem_Ico]; omega
          have hpos_mem_up : posPartnerIdx u ∈ upperIdx n q := by
            dsimp [upperIdx]
            split_ifs
            · exact Finset.mem_insert_of_mem hpos_mem_base
            · exact hpos_mem_base
          have hneg_mem_mid : negHalfSourceIdx u ∈ midBlock n q := by
            dsimp [negHalfSourceIdx]
            rw [midBlock, Finset.mem_Ico]
            split_ifs <;> omega
          let wPos := evalLabel (2, posPartnerIdx u)
          let yAlt := evalLabel (2, 2 * negHalfSourceIdx u)
          let wNeg := -yAlt / 2
          have hwPos_pos : 0 < wPos := evalLabel_pos (by simp)
          have hyAlt_pos : 0 < yAlt := evalLabel_pos (by simp)
          have hwNeg_neg : wNeg < 0 := by dsimp [wNeg]; linarith
          have hpair_ne : wPos ≠ wNeg := by linarith
          have hwPos_in_W : wPos ∈ partnerSet X Y z := by
            refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, ?_⟩)
            · intro heq
              have := Prod.mk.inj (evalLabel_injective heq)
              omega
            · rw [hU_eq]
              exact Finset.mem_image_of_mem _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpos_mem_up))
          have hyAlt_in_Y : yAlt ∈ Y := by
            dsimp [Y, altPts]
            exact Finset.mem_image_of_mem _
              (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hneg_mem_mid))
          have hyAlt_ne_z : yAlt ≠ z := by
            intro heq
            have := Prod.mk.inj (evalLabel_injective heq)
            omega
          have hwNeg_in_W : wNeg ∈ partnerSet X Y z :=
            Finset.mem_union_right _
              (Finset.mem_image_of_mem (fun y => -y / 2)
                (Finset.mem_erase.mpr ⟨hyAlt_ne_z, hyAlt_in_Y⟩))
          refine ⟨hpos_mem_up, hneg_mem_mid, ?_, Finset.card_pair hpair_ne, Or.inl hsum_u⟩
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw2
          · exact hwPos_in_W
          · rw [Finset.mem_singleton.mp hw2]; exact hwNeg_in_W
        -- Disjointness among `M2` pairs
        have hM2_disj : ∀ u₁ ∈ J_tail, ∀ u₂ ∈ J_tail, u₁ ≠ u₂ →
            Disjoint (mkMix u₁) (mkMix u₂) := by
          intro u₁ hu₁ u₂ hu₂ hne
          rw [Finset.mem_Ico] at hu₁ hu₂
          refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
          have h1 : w = evalLabel (2, posPartnerIdx u₁) ∨
              w = -(evalLabel (2, 2 * negHalfSourceIdx u₁)) / 2 := by
            simpa [mkMix] using hw1
          have h2 : w = evalLabel (2, posPartnerIdx u₂) ∨
              w = -(evalLabel (2, 2 * negHalfSourceIdx u₂)) / 2 := by
            simpa [mkMix] using hw2
          rcases h1 with rfl | rfl <;> rcases h2 with heq | heq
          · have hinj := (Prod.mk.inj (evalLabel_injective heq)).2
            dsimp [posPartnerIdx] at hinj
            split_ifs at hinj <;> omega
          · have hp1 : 0 < evalLabel (2, posPartnerIdx u₁) := evalLabel_pos (by simp)
            have hp2 : 0 < evalLabel (2, 2 * negHalfSourceIdx u₂) := evalLabel_pos (by simp)
            linarith
          · have hp1 : 0 < evalLabel (2, 2 * negHalfSourceIdx u₁) := evalLabel_pos (by simp)
            have hp2 : 0 < evalLabel (2, posPartnerIdx u₂) := evalLabel_pos (by simp)
            linarith
          · have heq' : evalLabel (2, 2 * negHalfSourceIdx u₁) =
                evalLabel (2, 2 * negHalfSourceIdx u₂) := by linarith
            have hinj := (Prod.mk.inj (evalLabel_injective heq')).2
            dsimp [negHalfSourceIdx] at hinj
            split_ifs at hinj <;> omega
        have hmkMix_inj : Set.InjOn mkMix (J_tail : Set ℕ) := by
          intro u₁ hu₁ u₂ hu₂ hEq
          by_contra hne
          have hd := hM2_disj u₁ hu₁ u₂ hu₂ hne
          rw [hEq, Finset.disjoint_self_iff_empty] at hd
          have hmem : evalLabel (2, posPartnerIdx u₂) ∈ mkMix u₂ := Finset.mem_insert_self _ _
          rw [hd] at hmem
          exact Finset.notMem_empty _ hmem
        have hM2_card : M2.card = q - d₀ :=
          (Finset.card_image_of_injOn hmkMix_inj).trans hJ_tail_card
        -- Every pair in `M1` is disjoint from every pair in `M2` (`r = 1 > 0` vs `r = 2` or `< 0`)
        have hcross_disj : ∀ P₁ ∈ M1, ∀ P₂ ∈ M2, Disjoint P₁ P₂ := by
          intro P₁ hP₁ P₂ hP₂
          rcases Finset.mem_image.mp hP₂ with ⟨u, _, rfl⟩
          refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
          obtain ⟨i, _, hw_eq⟩ := hRow1 P₁ hP₁ w hw1
          have hw2' : w = evalLabel (2, posPartnerIdx u) ∨
              w = -(evalLabel (2, 2 * negHalfSourceIdx u)) / 2 := by
            simpa [mkMix] using hw2
          rw [hw_eq] at hw2'
          rcases hw2' with heq | heq
          · have := (Prod.mk.inj (evalLabel_injective heq)).1; omega
          · have hp1 : 0 < evalLabel (1, i) := evalLabel_pos (by simp)
            have hp2 : 0 < evalLabel (2, 2 * negHalfSourceIdx u) := evalLabel_pos (by simp)
            linarith
        have hM12_disj : Disjoint M1 M2 := by
          refine Finset.disjoint_left.mpr fun P hP1 hP2 => ?_
          have hd := hcross_disj P hP1 P hP2
          rw [Finset.disjoint_self_iff_empty] at hd
          rcases Finset.mem_image.mp hP1 with ⟨i, _, rfl⟩
          have hmem : evalLabel (1, i) ∈ ({evalLabel (1, i), evalLabel (1, twiceSlope (1, i₀) - i)} : Finset ℝ) :=
            Finset.mem_insert_self _ _
          rw [hd] at hmem
          exact Finset.notMem_empty _ hmem
        refine ⟨M1 ∪ M2, ?_, ?_, ?_⟩
        · intro P hP
          rcases Finset.mem_union.mp hP with h1 | h2
          · exact hP1 P h1
          · rcases Finset.mem_image.mp h2 with ⟨u, hu, rfl⟩
            exact (hmix_props u hu).2.2
        · intro P₁ hP₁ P₂ hP₂ hne
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hP₁) with h1a | h2a <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hP₂) with h1b | h2b
          · exact hD1 h1a h1b hne
          · exact hcross_disj P₁ h1a P₂ h2b
          · exact (hcross_disj P₂ h1b P₁ h2a).symm
          · rcases Finset.mem_image.mp h2a with ⟨u₁, hu₁, rfl⟩
            rcases Finset.mem_image.mp h2b with ⟨u₂, hu₂, rfl⟩
            exact hM2_disj u₁ hu₁ u₂ hu₂ (fun h => hne (h ▸ rfl))
        · rw [Finset.card_union_of_disjoint hM12_disj, hM1_card, hM2_card]
          omega
  · -- Second-row target `p = (2, k)`
    rcases Finset.mem_image.mp hpU with ⟨k, hkU, rfl⟩
    obtain ⟨hk_hi, hk_lo⟩ := upperPts_twiceSlope_interior hq hn hkU
    have hsurv := survFirstRowIdx_card_ge_q hq hn hk_hi hk_lo
    have hts : twiceSlope (2, k) = k := rfl
    rw [← hts] at hsurv
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsurv
    obtain ⟨hP, hD, hC, _⟩ := firstRow_pairs_from_subset hp T hT_sub
    exact ⟨_, hP, hD, hC.trans hT_card⟩

/-- **Main Linear Construction Theorem (Unnormalized Two-Row Form)**:
For every `q ≥ 1` and `n ≥ 11q + 4`, the two-row lattice family `(X, Y)` forms an ultra-formal
pseudo-rotation in rational rank two with `|X| = n`, `|Y| = q`, and all matching multipliers in
`{1, 2}`. -/
theorem exists_twoRow_ultraFormalPseudoRotation (n q : ℕ)
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    ∃ X Y : Finset ℝ,
      IsUltraFormalPseudoRotation X Y ∧
      X.card = n ∧
      Y.card = q ∧
      rationalRank X Y = 2 ∧
      (∀ z ∈ X ∪ Y, ∃ M : Finset (Finset ℝ),
        (∀ P ∈ M, IsUnitOrDoubleMatchedPair (partnerSet X Y z) z P) ∧
        (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
        M.card = q) := by
  obtain ⟨hM_lo, _, _, _⟩ := lastOdd_props hq hn
  obtain ⟨halt_sub_all, halt_card, hnonAlt_card, h0_mem, hM_mem⟩ :=
    nonAltPts_and_altPts_cards hq hn
  let X : Finset ℝ := (nonAltPts n q).image evalLabel
  let Y : Finset ℝ := (altPts n q).image evalLabel
  have hX_card : X.card = n :=
    (Finset.card_image_of_injective _ evalLabel_injective).trans hnonAlt_card
  have hY_card : Y.card = q :=
    (Finset.card_image_of_injective _ evalLabel_injective).trans halt_card
  have hdisj_pts : Disjoint (nonAltPts n q) (altPts n q) := Finset.sdiff_disjoint
  have hdisj : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun u huX huY => ?_
    rcases Finset.mem_image.mp huX with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp huY with ⟨p₂, hp₂, heq⟩
    exact Finset.disjoint_left.mp hdisj_pts hp₁ (evalLabel_injective heq ▸ hp₂)
  have hU_eq : X ∪ Y = (allPts n q).image evalLabel := by
    dsimp [X, Y, nonAltPts]
    rw [← Finset.image_union, Finset.sdiff_union_of_subset halt_sub_all]
  have hpos : ∀ u ∈ X ∪ Y, 0 < u := by
    intro u hu
    rw [hU_eq] at hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases mem_allPts_row hp with h1 | h2
    · exact evalLabel_pos (by omega)
    · exact evalLabel_pos (by omega)
  have hirr : ∀ u ∈ X ∪ Y, ∀ v ∈ X ∪ Y, u ≠ v → Irrational (u / v) := by
    intro u hu v hv hne
    rw [hU_eq] at hu hv
    rcases Finset.mem_image.mp hu with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨p₂, hp₂, rfl⟩
    have hp_ne : p₁ ≠ p₂ := fun h => hne (h ▸ rfl)
    have hr₂ : 1 ≤ p₂.1 := by rcases mem_allPts_row hp₂ with h1 | h2 <;> omega
    exact irrational_evalLabel_div hr₂ (cross_ne_of_twiceSlope_ne hp₁ hp₂ hp_ne)
  have hstrongP : ∀ z ∈ X ∪ Y, ∃ M : Finset (Finset ℝ),
      (∀ P ∈ M, IsUnitOrDoubleMatchedPair (partnerSet X Y z) z P) ∧
      (M : Set (Finset ℝ)).PairwiseDisjoint id ∧
      M.card = q := by
    intro z hz
    rw [hU_eq] at hz
    rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
    exact twoRow_hasUnitOrDoubleMatchedPairs hq hn p hp
  have hP : ∀ z ∈ X ∪ Y, HasMatchedPairs X Y z Y.card := by
    intro z hz
    rw [hY_card]
    obtain ⟨M, hMP, hMD, hMC⟩ := hstrongP z hz
    exact ⟨M, fun P hPM => (hMP P hPM).toIsMatchedPair, hMD, hMC⟩
  have hrank : rationalRank X Y = 2 := by
    dsimp [rationalRank]
    rw [hU_eq]
    exact finrank_span_evalLabel_eq_two h0_mem hM_mem (by omega)
  exact ⟨X, Y, ⟨hdisj, hpos, hirr, hP⟩, hX_card, hY_card, hrank, hstrongP⟩

/-- **Main Linear Construction Theorem (Normalized Condition `(N)` & Rational Rank Two)**:
For every `q ≥ 1` and `n ≥ 11q + 4`, there exists an ultra-formal pseudo-rotation `(X, Y)`
satisfying Çineli–Ginzburg–Gürel's normalization condition `(N)` (`IsNormalized X Y`),
`|X| = n`, `|Y| = q`, and `rationalRank X Y = 2` (hence realizable as reciprocals of mean indices
of a formal Reeb pseudo-rotation by Theorem 5.2 of `arXiv:2611.17542v1`). -/
theorem exists_normalized_rankTwo_ultraFormalPseudoRotation (n q : ℕ)
    (hq : 1 ≤ q) (hn : 11 * q + 4 ≤ n) :
    ∃ X Y : Finset ℝ,
      IsUltraFormalPseudoRotation X Y ∧
      IsNormalized X Y ∧
      X.card = n ∧
      Y.card = q ∧
      rationalRank X Y = 2 := by
  obtain ⟨X₀, Y₀, huf₀, hX₀, hY₀, hrank₀, _⟩ :=
    exists_twoRow_ultraFormalPseudoRotation n q hq hn
  have hne : (X₀ ∪ Y₀).Nonempty := by
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < Y₀.card)
    exact ⟨y, Finset.mem_union_right X₀ hy⟩
  obtain ⟨X, Y, huf, hnorm, hXc, hYc, hrc⟩ := huf₀.exists_normalized hne
  exact ⟨X, Y, huf, hnorm, hXc.trans hX₀, hYc.trans hY₀, hrc.trans hrank₀⟩

/-! ## Section 4: `q = 0` Construction & Extremal Function `Q(n) = Θ(n)` -/

/-- For every `n : ℕ`, `(X, ∅)` with `X = {1 + k √2 | 0 ≤ k < n}` is an ultra-formal
pseudo-rotation with `|X| = n` and `|Y| = 0`. -/
theorem exists_zero_alternating (n : ℕ) :
    ∃ X : Finset ℝ, IsUltraFormalPseudoRotation X ∅ ∧ X.card = n := by
  let S : Finset (ℕ × ℕ) := (Finset.range n).image (fun k => (1, k))
  let X : Finset ℝ := S.image evalLabel
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_range]
  have hX_card : X.card = n :=
    (Finset.card_image_of_injective _ evalLabel_injective).trans hS_card
  refine ⟨X, ⟨Finset.disjoint_empty_right X, ?_, ?_, ?_⟩, hX_card⟩
  · intro u hu
    rw [Finset.union_empty] at hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
    exact evalLabel_pos (by simp)
  · intro u hu v hv hne
    rw [Finset.union_empty] at hu hv
    rcases Finset.mem_image.mp hu with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_image.mp hp₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨k₂, _, rfl⟩
    have hkne : k₁ ≠ k₂ := fun h => hne (h ▸ rfl)
    exact irrational_evalLabel_div (by simp) (by dsimp; omega)
  · intro z _
    exact ⟨∅, fun P hP => False.elim (Finset.notMem_empty P hP),
      by simp [Set.PairwiseDisjoint], rfl⟩

/-- `maxAlternatingCount n` (`Q(n)`): the largest number of alternating labels `|Y|` in an
ultra-formal pseudo-rotation `(X, Y)` with `|X| = n` non-alternating labels. -/
noncomputable def maxAlternatingCount (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ X Y : Finset ℝ,
    IsUltraFormalPseudoRotation X Y ∧ X.card = n ∧ Y.card = q}

private lemma alternatingSet_nonempty (n : ℕ) :
    ({q : ℕ | ∃ X Y : Finset ℝ,
      IsUltraFormalPseudoRotation X Y ∧ X.card = n ∧ Y.card = q}).Nonempty := by
  obtain ⟨X, huf, hcard⟩ := exists_zero_alternating n
  exact ⟨0, X, ∅, huf, hcard, Finset.card_empty⟩

private lemma alternatingSet_bddAbove (n : ℕ) :
    BddAbove {q : ℕ | ∃ X Y : Finset ℝ,
      IsUltraFormalPseudoRotation X Y ∧ X.card = n ∧ Y.card = q} := by
  refine ⟨n - 3, ?_⟩
  rintro q ⟨X, Y, huf, rfl, rfl⟩
  exact ultraFormalPseudoRotation_card_le huf

/-- Upper bound `Q(n) ≤ n - 3` for all `n : ℕ` (Theorem 5.4 of Çineli–Ginzburg–Gürel). -/
theorem maxAlternatingCount_le (n : ℕ) :
    maxAlternatingCount n ≤ n - 3 := by
  refine csSup_le (alternatingSet_nonempty n) ?_
  rintro q ⟨X, Y, huf, rfl, rfl⟩
  exact ultraFormalPseudoRotation_card_le huf

/-- Linear lower bound `⌊(n - 4) / 11⌋ ≤ Q(n)` for all `n ≥ 4`. -/
theorem le_maxAlternatingCount {n : ℕ} (hn : 4 ≤ n) :
    (n - 4) / 11 ≤ maxAlternatingCount n := by
  let q : ℕ := (n - 4) / 11
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · change q ≤ maxAlternatingCount n
    rw [hq0]
    exact Nat.zero_le _
  · have hn_ge : 11 * q + 4 ≤ n := by
      have h1 : 11 * q ≤ n - 4 := Nat.mul_div_le (n - 4) 11
      omega
    obtain ⟨X, Y, huf, hXc, hYc, _, _⟩ :=
      exists_twoRow_ultraFormalPseudoRotation n q hq_pos hn_ge
    exact le_csSup (alternatingSet_bddAbove n) ⟨X, Y, huf, hXc, hYc⟩

/-- **Two-Sided Linear Growth Law (`Q(n) = Θ(n)`)**:
For every `n ≥ 4`, `⌊(n - 4) / 11⌋ ≤ Q(n) ≤ n - 3`. -/
theorem maxAlternatingCount_bounds {n : ℕ} (hn : 4 ≤ n) :
    (n - 4) / 11 ≤ maxAlternatingCount n ∧ maxAlternatingCount n ≤ n - 3 :=
  ⟨le_maxAlternatingCount hn, maxAlternatingCount_le n⟩

end TruthMines.LinearAlternatingPseudoRotations

module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SheetWalk
public import Mathlib.Tactic.Linarith

/-!
# A one-sided winding criterion using the untwisted integral only

The bound is an average in two original copies. There is no constant
depending on the overlap of the sheets at a whole cut.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System

open _root_.MeasureTheory

variable {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J] [DecidableEq J]
  {E : J → Type*} (A : System X I J E) (μ : I → Measure X) [∀ i, SigmaFinite (μ i)]

open Classical in
/-- The sum is unnormalized. Dividing by the corresponding partition
function gives the probability of at least one winding obstruction. -/
def conflict (b : Bool) :=
  ∑ S : Finset J, if A.Winding S then ∫ x, A.term b S x ∂ground μ else 0

omit [∀ i, SigmaFinite (μ i)] in
theorem conflict_nonneg (b : Bool) : 0 ≤ A.conflict μ b := by
  apply Finset.sum_nonneg
  intro S _
  split
  · exact integral_nonneg (A.term_nonneg _ _)
  · exact le_rfl

omit [DecidableEq J] in
theorem single_mass :
    (∫ x, A.total false x ∂ground μ) = (∫ y, A.single y ∂Measure.pi μ)^2 := by
  rw [A.trivial_cover, double]

omit [∀ i, SigmaFinite (μ i)] in
theorem sum_terms (b : Bool) (hi : ∀ S, Integrable (A.term b S) (ground μ)) :
    (∫ x, A.total b x ∂ground μ) =
      ∑ S : Finset J, ∫ x, A.term b S x ∂ground μ := by
  simp_rw [A.expansion]
  exact integral_finsetSum _ (fun S _ => hi S)

theorem identity (hi : ∀ b S, Integrable (A.term b S) (ground μ)) :
    (∫ y, A.single y ∂Measure.pi μ)^2 - A.conflict μ false =
      (∫ x, A.total true x ∂ground μ) - A.conflict μ true := by
  rw [← A.single_mass μ, A.sum_terms μ false (hi _), A.sum_terms μ true (hi _),
      conflict, conflict, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro S _
  split
  · simp
  next h =>
    obtain ⟨s,hs⟩ := A.switch (consistent_iff.mpr h)
    simp only [sub_zero]
    rw [← (preserving μ s).integral_comp' (A.term true S)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      exact (congrArg (A.term true S) (relabel_eq s x) |>.trans (hs x)).symm)

/-- This implication only needs a probability bound in two copies of
the original geometry. -/
theorem one_sided (hi : ∀ b S, Integrable (A.term b S) (ground μ)) {p : ℝ}
    (hp : A.conflict μ false ≤ p * (∫ y, A.single y ∂Measure.pi μ)^2) :
    (1-p)*(∫ y, A.single y ∂Measure.pi μ)^2 ≤ ∫ x, A.total true x ∂ground μ := by
  linarith only [hp, A.identity μ hi, A.conflict_nonneg μ true]

/-- Switching estimates in both laws give a relative bound with
the long mass as denominator, even when that mass is very small. -/
theorem symmetric (hi : ∀ b S, Integrable (A.term b S) (ground μ)) {p : ℝ}
    (hp : A.conflict μ false ≤ p * (∫ y, A.single y ∂Measure.pi μ)^2)
    (hp' : A.conflict μ true ≤ p * ∫ x, A.total true x ∂ground μ)
    (hu : p < 1) :
    let a := (∫ y, A.single y ∂Measure.pi μ)^2
    let b := ∫ x, A.total true x ∂ground μ
    |a-b| ≤ (p/(1-p))*b := by
  dsimp only
  have hv := A.one_sided μ hi hp
  have hb : 0 ≤ ∫ x, A.total true x ∂ground μ :=
    (mul_nonneg (sub_nonneg.mpr hu.le) (sq_nonneg _)).trans hv
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hu),
    ← abs_of_nonneg (sub_pos.mpr hu).le, ← abs_mul, abs_le]
  have h := A.identity μ hi
  have h' := A.conflict_nonneg μ false
  constructor
  · linarith only [mul_le_mul_of_nonneg_right
      (show (1-p)*(∫ x, A.total true x ∂ground μ) ≤ (∫ y, A.single y ∂Measure.pi μ)^2
        by linarith only [hp', h, h']) (sub_pos.mpr hu).le,
        mul_nonneg (sq_nonneg p) hb]
  · linarith only [hv]

end TruthMines.Core.MeasureTheory.GaugeTheory.SheetSwitch.System

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.Deriv

/-!
# Quadratic and linear tangent upper bounds for binary entropy

Because the second derivative of natural-log binary entropy `Real.binEntropy` on `(0, 1)` satisfies
`h''(z) = -1 / (z (1 - z)) ≤ -4`, Taylor expansion around any interior reference point `y ∈ (0, 1)`
yields Pinsker's sharp quadratic tangent bound
`binEntropy x ≤ (1 - x) (-log (1 - y)) + x (-log y) - 2 (x - y)^2`,
together with its unit-curvature tangent relaxation (`-(x - y)^2`) and the binary cross-entropy
upper bound.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory

open Real

/-- Explicit natural-logarithm expansion of `Real.binEntropy`. -/
theorem binEntropy_eq_neg_mul_log (x : ℝ) :
    binEntropy x = -x * log x - (1 - x) * log (1 - x) := by
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  ring

private def quadSlope (x : ℝ) : ℝ := log (1 - x) - log x + 4 * x

private theorem quadSlope_antitone : AntitoneOn quadSlope (Set.Ioo 0 1) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x ↦ -1 / (1 - x) - 1 / x + 4) (convex_Ioo ..)
  · unfold quadSlope
    exact (((continuousOn_const.sub continuousOn_id).log
      (fun x hx ↦ by change 1 - x ≠ 0; linarith [hx.2])).sub
      (continuousOn_id.log (fun x hx ↦ by change x ≠ 0; linarith [hx.1]))).add (by fun_prop)
  · rw [interior_Ioo]
    intro x hx
    have ha := hasDerivAt_id' x
    have hh := (((ha.const_sub 1).log (by linarith [hx.2])).sub
      (ha.log (by linarith [hx.1]))).add (ha.const_mul 4)
    convert hh.hasDerivWithinAt using 1
    · rfl
    ring
  rw [interior_Ioo]
  intro x hx
  have h₀ : 0 < x := hx.1
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  field_simp
  nlinarith only [sq_nonneg (2 * x - 1)]

/-- Sharp Pinsker quadratic tangent upper bound on `Real.binEntropy` from `h''(z) ≤ -4`. -/
theorem binEntropy_quadratic_upper {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ (1 - x) * (-log (1 - y)) + x * (-log y) - 2 * (x - y) ^ 2 := by
  let f (z : ℝ) := binEntropy z + 2 * z ^ 2 - quadSlope y * z
  have hc : Continuous f :=
    (binEntropy_continuous.add (by fun_prop)).sub (by fun_prop)
  have hd (z : ℝ) (hz : 0 < z) (hu : z < 1) :
      HasDerivAt f (quadSlope z - quadSlope y) z := by
    have ha := hasDerivAt_id' z
    convert ((hasDerivAt_binEntropy hz.ne' hu.ne).add
      ((ha.pow 2).const_mul 2)).sub (ha.const_mul (quadSlope y)) using 1
    unfold quadSlope
    ring
  suffices f x ≤ f y by
    simp only [f, quadSlope, binEntropy_eq_neg_mul_log] at this ⊢
    linarith only [this]
  rcases le_total x y with h | h
  · have hh : MonotoneOn f (Set.Icc 0 y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z ↦ quadSlope z - quadSlope y)
        (convex_Icc ..) hc.continuousOn
      · rw [interior_Icc]
        exact fun z hz ↦ (hd z hz.1 (hz.2.trans hy')).hasDerivWithinAt
      rw [interior_Icc]
      exact fun _ hz ↦ sub_nonneg.mpr (quadSlope_antitone ⟨hz.1, hz.2.trans hy'⟩ ⟨hy, hy'⟩ hz.2.le)
    exact hh ⟨hx, h⟩ ⟨hy.le, le_rfl⟩ h
  have hh : AntitoneOn f (Set.Icc y 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun z ↦ quadSlope z - quadSlope y)
      (convex_Icc ..) hc.continuousOn
    · rw [interior_Icc]
      exact fun z hz ↦ (hd z (hy.trans hz.1) hz.2).hasDerivWithinAt
    rw [interior_Icc]
    exact fun _ hz ↦ sub_nonpos.mpr (quadSlope_antitone ⟨hy, hy'⟩ ⟨hy.trans hz.1, hz.2⟩ hz.1.le)
  exact hh ⟨le_rfl, hy'.le⟩ ⟨h, hx'⟩ h

/-- Unit-coefficient quadratic tangent upper bound on `Real.binEntropy`. -/
theorem binEntropy_tangent {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ (1 - x) * (-log (1 - y)) + x * (-log y) - (x - y) ^ 2 := by
  linarith only [binEntropy_quadratic_upper hx hx' hy hy', sq_nonneg (x - y)]

/-- Binary cross-entropy upper bound `h(x) ≤ -x log y - (1 - x) log (1 - y)`. -/
theorem binEntropy_le_cross {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) (hy' : y < 1) :
    binEntropy x ≤ -x * log y - (1 - x) * log (1 - y) := by
  linarith only [binEntropy_quadratic_upper hx hx' hy hy', sq_nonneg (x - y)]

end TruthMines.Core.InformationTheory

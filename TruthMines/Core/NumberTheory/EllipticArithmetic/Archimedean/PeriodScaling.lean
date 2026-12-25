module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Polynomial

/-!
# Archimedean Weierstrass period scaling

The same two completed-square integral transformation laws apply to the
actual elliptic gauge masses and to the existing real and complex scalar
period APIs. The scalar integrals do not require nonsingularity.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open WeierstrassCurve MeasureTheory Set

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

private abbrev psiEval {F : Type*} [Field F] (V : WeierstrassCurve F) (x : F) : F :=
  V.Ψ₂Sq.eval x

private theorem eval_Ψ₂Sq_variableChange_inverse {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x : F) :
    psiEval (C • W) x =
      (C.u : F)⁻¹ ^ 6 * psiEval W ((C.u : F) ^ 2 * x + C.r) := by
  simp [psiEval, WeierstrassCurve.Ψ₂Sq, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp [C.u.ne_zero]
  ring

/-- The completed-square polynomial transforms with the sixth power of the scale. -/
theorem eval_Ψ₂Sq_variableChange {F : Type*} [Field F]
    (W : WeierstrassCurve F) (C : VariableChange F) (x : F) :
    W.Ψ₂Sq.eval (variableChangeX C x) = (C.u : F) ^ 6 * (C • W).Ψ₂Sq.eval x := by
  change psiEval W _ = (C.u : F) ^ 6 * psiEval (C • W) x
  rw [eval_Ψ₂Sq_variableChange_inverse, variableChangeX, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ C.u.ne_zero, one_pow, one_mul]

private theorem integral_realAffine (g : ℝ → ℝ) (a b : ℝ) :
    (∫ x : ℝ, g (a * x + b)) = |a⁻¹| * ∫ x : ℝ, g x := by
  have h := Measure.integral_comp_mul_left (fun x ↦ g (x + b)) a
  rw [integral_add_right_eq_self, smul_eq_mul] at h
  exact h

/-- Exact scaling of the real scalar integral underlying the local gauge and BSD period. -/
theorem realCompletedSquareIntegral_variableChange (W : WeierstrassCurve ℝ)
    (C : VariableChange ℝ) :
    (∫ x in {x : ℝ | 0 < (C • W).Ψ₂Sq.eval x}, 2 / Real.sqrt ((C • W).Ψ₂Sq.eval x)) =
      |(C.u : ℝ)| * ∫ x in {x : ℝ | 0 < W.Ψ₂Sq.eval x}, 2 / Real.sqrt (W.Ψ₂Sq.eval x) := by
  let f (V : WeierstrassCurve ℝ) : ℝ → ℝ :=
    {x | 0 < psiEval V x}.indicator (fun x => 2 / Real.sqrt (psiEval V x))
  have hInt (V : WeierstrassCurve ℝ) :
      (∫ x in {x : ℝ | 0 < V.Ψ₂Sq.eval x}, 2 / Real.sqrt (V.Ψ₂Sq.eval x)) = ∫ x, f V x := by
    unfold f
    rw [integral_indicator (measurableSet_lt measurable_const V.Ψ₂Sq.continuous.measurable)]
  let u : ℝ := C.u
  have hu : u ≠ 0 := C.u.ne_zero
  have habs : 0 < |u| := abs_pos.mpr hu
  have hu6pos : 0 < u⁻¹ ^ 6 := by
    rw [show u⁻¹ ^ 6 = (u⁻¹ ^ 3) ^ 2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero _ (inv_ne_zero hu))
  have hsqrt : Real.sqrt (u⁻¹ ^ 6) = |u|⁻¹ ^ 3 := by
    rw [show u⁻¹ ^ 6 = (u⁻¹ ^ 3) ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_pow, abs_inv]
  have hpt : f (C • W) = fun x => |u| ^ 3 * f W (u ^ 2 * x + C.r) := by
    funext x
    have hC : psiEval (C • W) x =
        u⁻¹ ^ 6 * psiEval W (u ^ 2 * x + C.r) := eval_Ψ₂Sq_variableChange_inverse W C x
    have hiff :
        x ∈ {x | 0 < psiEval (C • W) x} ↔
        u ^ 2 * x + C.r ∈ {x | 0 < psiEval W x} := by
      simp only [Set.mem_ofPred_eq, hC, mul_pos_iff_of_pos_left hu6pos]
    by_cases hx : u ^ 2 * x + C.r ∈ {x | 0 < psiEval W x}
    · have hY : 0 < psiEval W (u ^ 2 * x + C.r) := hx
      simp only [f, Set.indicator_of_mem hx,
        Set.indicator_of_mem (hiff.mpr hx), hC, Real.sqrt_mul hu6pos.le, hsqrt]
      field_simp [habs.ne', (Real.sqrt_pos_of_pos hY).ne']
    · simp only [f, Set.indicator_of_notMem hx, Set.indicator_of_notMem (hiff.not.mpr hx),
        mul_zero]
  rw [hInt, hInt, hpt, integral_const_mul,
    integral_realAffine (f W), abs_inv, abs_pow]
  field_simp [habs.ne']
  ring


private theorem map_volume_complexAffine (a b : ℂ) (ha : a ≠ 0) :
    Measure.map (fun x : ℂ => a * x + b) volume =
      ENNReal.ofReal ((‖a‖ ^ 2)⁻¹) • volume := by
  have hD : LinearMap.det (Algebra.lmul ℝ ℂ a) = ‖a‖ ^ 2 := by
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hDn : LinearMap.det (Algebra.lmul ℝ ℂ a) ≠ 0 := by
    rw [hD]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have hm : Measure.map (a * ·) volume = ENNReal.ofReal ((‖a‖ ^ 2)⁻¹) • volume := by
    change Measure.map (Algebra.lmul ℝ ℂ a) volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hDn, hD,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  change Measure.map ((· + b) ∘ (a * ·)) volume = _
  rw [← Measure.map_map (measurable_add_const b) (measurable_const_mul a), hm, Measure.map_smul,
    (measurePreserving_add_right volume b).map_eq]
  all_goals fun_prop

private theorem integral_complexAffine (g : ℂ → ℝ) (hg : Measurable g)
    (a b : ℂ) (ha : a ≠ 0) :
    (∫ x : ℂ, g (a * x + b)) = (‖a‖ ^ 2)⁻¹ * ∫ x : ℂ, g x := by
  have hMeas : Measurable (fun x : ℂ => a * x + b) := by fun_prop
  calc
    _ = ∫ x, g x ∂(Measure.map (fun x : ℂ => a * x + b) volume) :=
      (integral_map hMeas.aemeasurable hg.aestronglyMeasurable).symm
    _ = _ := by rw [map_volume_complexAffine a b ha, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), smul_eq_mul]

/-- Exact scaling of the complex scalar integral underlying the local gauge and BSD period. -/
theorem complexCompletedSquareIntegral_variableChange (W : WeierstrassCurve ℂ)
    (C : VariableChange ℂ) :
    (∫ x : ℂ, 4 / ‖(C • W).Ψ₂Sq.eval x‖) =
      ‖(C.u : ℂ)‖ ^ 2 * ∫ x : ℂ, 4 / ‖W.Ψ₂Sq.eval x‖ := by
  let u : ℂ := C.u
  have hu : u ≠ 0 := C.u.ne_zero
  let f (V : WeierstrassCurve ℂ) (x : ℂ) := (4 : ℝ) / ‖psiEval V x‖
  have hf : Measurable (f W) := by
    have h : Continuous (psiEval W) := W.Ψ₂Sq.continuous
    exact measurable_const.div h.norm.measurable
  have hpt : f (C • W) = fun x => ‖u‖ ^ 6 * f W (u ^ 2 * x + C.r) := by
    funext x
    have hC : psiEval (C • W) x =
        u⁻¹ ^ 6 * psiEval W (u ^ 2 * x + C.r) := eval_Ψ₂Sq_variableChange_inverse W C x
    simp only [f, hC, norm_mul, norm_pow, norm_inv, div_eq_mul_inv, mul_inv_rev, inv_pow, inv_inv]
    ring
  change (∫ x, f (C • W) x) = ‖u‖ ^ 2 * ∫ x, f W x
  rw [hpt, integral_const_mul, integral_complexAffine (f W) hf _ _ (pow_ne_zero _ hu), norm_pow]
  field_simp [(norm_pos_iff.mpr hu).ne']


end TruthMines.Core.NumberTheory.EllipticArithmetic.Archimedean

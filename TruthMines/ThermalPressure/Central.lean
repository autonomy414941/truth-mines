module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarConvolution
public import TruthMines.WilsonWeakCoupling.Slice

/-!
# Central convolution on a Wilson link
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic
open scoped ENNReal InnerProductSpace ComplexConjugate

abbrev Spin := SUN 2
abbrev linkHaar := sunHaar 2
abbrev LinkFn := C(Spin, ℂ)

/-- Conjugation invariance makes a single-link smoothing commute with
gauge transformations at both endpoints. -/
def Central (q : LinkFn) : Prop := ∀ g x, q (g * x * g⁻¹) = q x

theorem Central.cyclic {q : LinkFn} (h : Central q) (x y : Spin) :
    q (x*y) = q (y*x) := by
  simpa only [mul_assoc, mul_inv_cancel, mul_one] using h x (y*x)

theorem integral_conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Spin) (f : Spin → E) :
    ∫ x, f (g * x * g⁻¹) ∂linkHaar = ∫ x, f x ∂linkHaar := by
  rw [integral_mul_left_eq_self (fun x => f (x*g⁻¹)), integral_mul_right_eq_self]

/-- One temporal factor in the original action. -/
def stepK (β : ℝ) : LinkFn :=
  ⟨fun h => (Real.exp (-β * (1 - halfTrace h)) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_halfTrace)))⟩

theorem half_cycle (x y : Spin) : halfTrace (x*y) = halfTrace (y*x) := by
  unfold halfTrace
  change (x.1 * y.1).trace.re / _ = (y.1 * x.1).trace.re / _
  rw [Matrix.trace_mul_comm]

theorem stepK_central (β : ℝ) : Central (stepK β) := by
  intro g x
  simp only [stepK, ContinuousMap.coe_mk, half_cycle (g*x) g⁻¹, inv_mul_cancel_left]

theorem half_inverse (x : Spin) : halfTrace x⁻¹ = halfTrace x := by
  have h := chord_sq 1 x
  rw [one_mul, chord_comm, chord_sq, inv_one, mul_one] at h
  linarith

theorem kinetic_right (β : ℝ) (x y : Spin) :
    (Real.exp (-β * (1 - halfTrace (x*y⁻¹))) : ℂ) = stepK β (x⁻¹*y) := by
  have h : halfTrace (x*y⁻¹) = halfTrace (x⁻¹*y) := by
    rw [← half_inverse, mul_inv_rev, inv_inv, half_cycle]
  rw [h]
  rfl

/-- Convolution with the single-link Wilson kernel. -/
def smooth (β : ℝ) (q : LinkFn) : LinkFn where
  toFun x := ∫ y, stepK β (x * y⁻¹) * q y ∂linkHaar
  continuous_toFun := by
    have h : Continuous (Function.uncurry (fun x y : Spin => stepK β (x * y⁻¹) * q y)) :=
      ((stepK β).continuous.comp (continuous_fst.mul continuous_snd.inv)).mul
        (q.continuous.comp continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := linkHaar) h isCompact_univ

theorem smooth_apply (β : ℝ) (q : LinkFn) (x : Spin) :
    smooth β q x = ∫ y, stepK β (x*y⁻¹) * q y ∂linkHaar := rfl

theorem Central.smooth {q : LinkFn} (hq : Central q) (β : ℝ) : Central (smooth β q) := by
  intro g x
  rw [smooth_apply, smooth_apply, ← integral_conjugate g (fun y =>
    stepK β (g*x*g⁻¹*y⁻¹) * q y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h : g*x*g⁻¹*(g*y*g⁻¹)⁻¹ = g*(x*y⁻¹)*g⁻¹ := by group
  dsimp only
  rw [h, stepK_central β g (x*y⁻¹), hq g y]

end TruthMines.ThermalPressure

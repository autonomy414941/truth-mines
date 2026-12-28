module

public import TruthMines.Results.VacuumCumulativeContinuation.Slices
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Positive integrals on the moving ball and its two-sphere -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

structure CompactIntegral (α : Type) [TopologicalSpace α] [MeasurableSpace α] where
  carrier : Set α
  compact : IsCompact carrier
  μ : Measure α
  finite : IsFiniteMeasureOnCompacts μ
  scale : ℝ
  positive : 0 ≤ scale

def body (t : ℝ) : CompactIntegral Vec3 :=
  ⟨ballAt t,isCompact_closedBall _ _,volume,inferInstance,1,zero_le_one⟩

def skin (t : ℝ) : CompactIntegral Sphere :=
  ⟨univ,isCompact_univ,sphereMeasure3,inferInstance,(-t)^2,sq_nonneg _⟩

namespace CompactIntegral

variable {α : Type} [TopologicalSpace α] [MeasurableSpace α] [T2Space α]
  [OpensMeasurableSpace α] (D : CompactIntegral α) {f g : α → ℝ} {a b : ℝ}

def total (f : α → ℝ) := D.scale * ∫ x in D.carrier, f x ∂D.μ
def ltwo (f : α → ℝ) := Real.sqrt (D.total (fun x => f x ^ 2))

theorem congr (h : ∀ x ∈ D.carrier, f x = g x) :
    D.total f = D.total g :=
  congrArg (D.scale * ·) (setIntegral_congr_fun D.compact.measurableSet h)

theorem pos (h : ∀ x ∈ D.carrier, 0 ≤ f x) : 0 ≤ D.total f :=
  mul_nonneg D.positive (setIntegral_nonneg D.compact.measurableSet h)

theorem mono (hf : ContinuousOn f D.carrier) (hg : ContinuousOn g D.carrier)
    (h : ∀ x ∈ D.carrier, f x ≤ g x) : D.total f ≤ D.total g := by
  let _ := D.finite
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (ContinuousOn.integrableOn_compact D.compact hf)
    (ContinuousOn.integrableOn_compact D.compact hg) D.compact.measurableSet h) D.positive

omit [T2Space α] [OpensMeasurableSpace α] in
theorem mul (c : ℝ) (f : α → ℝ) :
    D.total (fun x => c * f x) = c * D.total f := by
  unfold total
  rw [integral_const_mul,mul_left_comm]

omit [T2Space α] [OpensMeasurableSpace α] in
theorem neg (f : α → ℝ) : D.total (fun x => -f x) = -D.total f := by
  unfold total
  rw [integral_neg,mul_neg]

theorem add (hf : ContinuousOn f D.carrier) (hg : ContinuousOn g D.carrier) :
    D.total (fun x => f x + g x) = D.total f + D.total g := by
  let _ := D.finite
  unfold total
  rw [integral_add (ContinuousOn.integrableOn_compact D.compact hf)
    (ContinuousOn.integrableOn_compact D.compact hg),mul_add]

omit [T2Space α] [OpensMeasurableSpace α] in
theorem absolute (f : α → ℝ) : |D.total f| ≤ D.total (fun x => |f x|) := by
  unfold total
  rw [abs_mul,abs_of_nonneg D.positive]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs D.positive

theorem ltwo_sq (f : α → ℝ) : D.ltwo f ^ 2 = D.total (fun x => f x ^ 2) :=
  Real.sq_sqrt (D.pos (fun _ _ => sq_nonneg _))

omit [T2Space α] [OpensMeasurableSpace α] in
theorem ltwo_nn (f : α → ℝ) : 0 ≤ D.ltwo f := Real.sqrt_nonneg _

theorem cauchy (hf : ContinuousOn f D.carrier) (hg : ContinuousOn g D.carrier) :
    D.total (fun x => f x * g x) ≤ D.ltwo f * D.ltwo g := by
  let X := D.ltwo f
  let Y := D.ltwo g
  let Z := D.total (fun x => f x * g x)
  have h (a : ℝ) : 0 ≤ X^2 + (a^2 * Y^2 + (-2*a)*Z) := by
    unfold X Y Z
    have h₁ : ContinuousOn (fun x => a^2 * g x ^ 2) D.carrier := (hg.pow 2).const_mul _
    have h₂ : ContinuousOn (fun x => (-2*a)*(f x * g x)) D.carrier := (hf.mul hg).const_mul _
    have h₃ : ContinuousOn (fun x => f x ^ 2) D.carrier := hf.pow 2
    have h₄ : ContinuousOn (fun x => a^2 * g x^2 + (-2*a)*(f x*g x)) D.carrier :=
      h₁.add h₂
    rw [D.ltwo_sq,D.ltwo_sq,← D.mul,← D.mul (-2*a),← D.add h₁ h₂,← D.add h₃ h₄]
    exact D.pos fun x _ => by nlinarith only [sq_nonneg (f x - a*g x)]
  change Z ≤ X*Y
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  by_contra! hgt
  have hz : 0 < Z := (mul_nonneg hx hy).trans_lt hgt
  by_cases hy0 : Y = 0
  · have hh := h ((X^2 + 1)/Z)
    rw [hy0] at hh
    field_simp at hh
    nlinarith
  · have hh := h (Z/Y^2)
    field_simp at hh
    nlinarith only [hh,mul_self_lt_mul_self (mul_nonneg hx hy) hgt]

end CompactIntegral

end TruthMines.Results.VacuumCumulativeContinuation

module

public import TruthMines.Results.VacuumCumulativeContinuation.Taper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Replacing the derivative of a cutoff by integrated radial divergence -/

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
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

variable {r s : ℝ}

theorem eval_spatial (D : Vec3 →L[ℝ] ℝ) (x : Vec3) :
    D x = ∑ i : J, x i * D (basisVec3 i) := by
  have h : x = ∑ i : J, x i • basisVec3 i := by
    ext i
    simp [basisVec3,EuclideanSpace.single,Pi.single_apply]
  exact (congrArg D h).trans (by simp [map_sum])

theorem div_uncut {x : Vec3} (hd : DifferentiableAt ℝ f x) :
    spatialDiv (radial (-1) f) x = 3 * f x + fderiv ℝ f x x := by
  rw [eval_spatial]
  unfold spatialDiv
  simp only [radial_derivative (-1) hd, neg_neg, inv_one, one_mul, div_one, Finset.sum_add_distrib]
  simp [pderiv3]

theorem cut_reg (hr : 0 < r) (hs : r < s) (hu : IsOpen U)
    (hb : Metric.closedBall (0 : Vec3) s ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    ContDiff ℝ 1 (taper r s * f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (taper_reg r s).contDiffAt.mul (hf.contDiffAt (hu.mem_nhds hx))
  · have h : s < ‖x‖ := by
      by_contra! h'
      exact hx (hb (by simpa using h'))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)]
      with y hy
    rw [Pi.mul_apply,taper_zero hr hs (le_of_lt hy),zero_mul]

def layerCost (r : ℝ) (f : Vec3 → ℝ) (x : Vec3) :=
  3 * ‖fderiv ℝ f x‖ + 3 * r⁻¹ * f x

theorem layer_cont (r : ℝ) (hu : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (layerCost r f) U :=
  ((hf.continuousOn_fderiv_of_isOpen hu le_rfl).norm.const_mul _).add
    (hf.continuousOn.const_mul _)

theorem layer_estimate (hr : 0 < r) (hs : r < s) (hs' : s ≤ 2*r)
    {x : Vec3} (hx : ‖x‖ ≤ s) (hf : 0 ≤ f x) (hd : DifferentiableAt ℝ f x) :
    ‖fderiv ℝ (taper r s * f) x‖ + r⁻¹ * spatialDiv (radial (-1) (taper r s * f)) x
      ≤ layerCost r f x := by
  have hc := (taper_reg r s).differentiable one_ne_zero x
  have hu := hc.hasFDerivAt.mul hd.hasFDerivAt
  rw [div_uncut hu.differentiableAt,hu.fderiv]
  let C := taper r s
  have hn : 0 ≤ C x := Real.smoothTransition.nonneg _
  have hl : C x ≤ 1 := Real.smoothTransition.le_one _
  let D := fderiv ℝ f x
  let A := fderiv ℝ C x
  have h₁ : ‖C x • D + f x • A‖ ≤ ‖D‖ + f x * ‖A‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hn,abs_of_nonneg hf]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hl) le_rfl
  have h₂ : C x * D x ≤ ‖D‖ * (2*r) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hn).trans ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans
      ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hx.trans hs') (norm_nonneg _)))
  have h₃ : f x * (r * ‖A‖) ≤ f x * (-A x) :=
    mul_le_mul_of_nonneg_left (taper_cost hr hs x) hf
  have h₄ := mul_le_of_le_one_left hf hl
  rw [Pi.mul_apply,add_apply,smul_apply,
    smul_apply,smul_eq_mul,smul_eq_mul]
  apply le_of_mul_le_mul_left _ hr
  change r * (‖C x • D + f x • A‖ + r⁻¹ * (3 * (C x * f x) + (C x * D x + f x * A x))) ≤
    r * (3 * ‖D‖ + 3 * r⁻¹ * f x)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,h₂,h₃,h₄]

end TruthMines.Results.VacuumCumulativeContinuation

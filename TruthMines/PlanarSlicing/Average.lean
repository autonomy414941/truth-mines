module

public import TruthMines.PlanarSlicing.Observation
public import TruthMines.PlanarSlicing.AngularIntegration

/-!
# Averaging the line inequality
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

lemma observed_average (hh : 0 < h) (hg : Bounded g) (x : Disk) :
    (∫ z, observed h g z x ∂directions) = regularized h g x := by
  let f (z y : ℂ) := g y * ridge h ⟪(x:ℂ)-y,z⟫
  have hc := ridge_continuous hh
  have hm := hg.continuous
  have hf : Integrable (Function.uncurry f) (directions.prod patch) :=
    angle_product_int (P := patch) (isCompact_closedBall (0:ℂ) 5)
      (patch_ae.mono fun y hy => by simpa [mem_closedBall] using hy)
      (by unfold Function.uncurry f; fun_prop)
  have he (z : ℂ) : observed h g z x = ∫ y, f z y ∂patch := by
    simp [observed, profile, f, inner_sub_left]
  simp_rw [he]
  rw [integral_integral_swap hf]
  simp only [f, integral_const_mul, ridge_average hh, regularized]

variable (μ ν : Measure Disk) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma angle_disk_int {f : ℂ → Disk → ℝ} (hf : Continuous (Function.uncurry f)) :
    Integrable (Function.uncurry f) (directions.prod μ) :=
  angle_product_int isCompact_univ (ae_of_all _ fun _ => mem_univ _) hf

lemma regularized_int (hh : 0 < h) (hg : Bounded g) :
    Integrable (regularized h g) μ := by
  simpa only [Function.uncurry_apply_pair, observed_average hh hg] using
    (angle_disk_int μ (observed_continuous hh hg)).integral_prod_right

def fieldCost := (2 * (π * 10))^2

lemma penalty_integral (hh : 0 < h) (hg : Bounded g) :
    (∫ z, ∫ x, penalty h g z x ∂ν ∂directions) ≤ fieldCost := by
  have hI := angle_disk_int ν (penalty_continuous hh hg)
  rw [integral_integral_swap hI]
  refine (integral_mono hI.integral_prod_right (integrable_const fieldCost)
    (fun x => angular_energy hh hg x)).trans ?_
  simp

theorem regularized_estimate (hh : 0 < h) (hg : Bounded g) :
    h * ((∫ x, regularized h g x ∂μ) - ∫ x, regularized h g x ∂ν) ≤
      lineCost * sliced μ ν + h^2 * fieldCost := by
  have hi := angle_disk_int μ (observed_continuous hh hg)
  have hj := angle_disk_int ν (observed_continuous hh hg)
  have hk := angle_disk_int ν (penalty_continuous hh hg)
  have hμ : Integrable (fun z => ∫ x, observed h g z x ∂μ) directions := hi.integral_prod_left
  have hν : Integrable (fun z => ∫ x, observed h g z x ∂ν) directions := hj.integral_prod_left
  have hp : Integrable (fun z => ∫ x, penalty h g z x ∂ν) directions := hk.integral_prod_left
  have H := integral_mono_ae ((hμ.sub hν).const_mul h)
    (((projected_int μ ν).const_mul lineCost).add (hp.const_mul (h^2)))
    (unit_ae.mono fun _ hz => observed_test μ ν hh hg hz)
  simp only [Pi.sub_apply, Pi.add_apply] at H
  rw [integral_const_mul, integral_sub hμ hν, integral_integral_swap hi,
    integral_integral_swap hj, integral_add ((projected_int μ ν).const_mul _) (hp.const_mul _),
    integral_const_mul, integral_const_mul] at H
  simp_rw [observed_average hh hg] at H
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (penalty_integral ν hh hg) (sq_nonneg _)))

end TruthMines.PlanarSlicing

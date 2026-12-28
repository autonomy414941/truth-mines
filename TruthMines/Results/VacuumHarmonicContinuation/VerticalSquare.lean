module

public import TruthMines.Results.VacuumHarmonicContinuation.RayJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second-jet square control along stationary labels -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {R Λ t s r B : ℝ} {x y : Vec3} {f : ℝ → ℝ}
theorem label_zero : (0 : Vec3) ∈ disk := by simp [disk]

theorem path_zero (g : Sym2Field4) (n : ℕ) (Λ t : ℝ) (x : Vec3) (s : ℝ) :
    pathMag g n Λ t x 0 s = mag g n (point (t-s) x) := by
  simp [pathMag,track]

theorem interval_square {v : ℝ → ℝ} (hr : 0 ≤ r) (hv : ContinuousOn v (Icc 0 r))
    (hn : ∀ s ∈ Icc 0 r, 0 ≤ v s) :
    (∫ s in (0:ℝ)..r, v s)^2 ≤ r * ∫ s in (0:ℝ)..r, v s^2 := by
  have he := interval_cauchy_schwarz hr (f := fun _ => 1) continuousOn_const hv
  simp only [one_mul,one_pow,intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero] at he
  refine (pow_le_pow_left₀ (intervalIntegral.integral_nonneg hr hn) he 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt hr,Real.sq_sqrt (intervalIntegral.integral_nonneg hr
    (fun _ _ => sq_nonneg _))]

theorem Data.square_ray (b : Data g U R Λ f) (hB : boundedOffset g R f B)
    (hr : Reach R t r) (hx : x ∈ ball t) :
    mag g 2 (point t x)^2 ≤
      2 * pathK Λ B ^ 2 * mag g 2 (point (t-r) x)^2 +
      2 * (pathK Λ B * trackK Λ)^2 * r * ∫ s in (0:ℝ)..r, mag g 3 (point (t-s) x)^2 := by
  have hc : ContinuousOn (pathMag g 3 Λ t x 0) (Icc 0 r) :=
    path_cont b.toPatch hr _ continuousOn_const continuousOn_const continuousOn_id
      (fun _ _ => hx) (fun _ _ => label_zero) fun _ h => h
  have hi := interval_square hr.radius.le hc (fun _ _ => mag_nn _ _ _)
  have he := b.ray_Y hB hr hx label_zero
  simp_rw [path_zero] at he hi
  have h1 := pow_le_pow_left₀ (mag_nn g 2 (point t x)) he 2
  have h2 := mul_le_mul_of_nonneg_left hi (sq_nonneg (pathK Λ B * trackK Λ))
  have h3 := sq_nonneg (pathK Λ B * mag g 2 (point (t-r) x) -
    pathK Λ B * trackK Λ * ∫ s in (0:ℝ)..r, mag g 3 (point (t-s) x))
  linarith only [h1,h2,h3]

theorem enlarge_label {n : ℕ} (a : Patch g U R Λ)
    (hs : s ∈ times R) (hh : s ≤ t) :
    (∫ x in ball t, mag g n (point s x)^2) ≤ squareCost g n s := by
  have hc := ((a.on_ball hs (mag_cont a.geo n)).pow 2).int
  have he : ball t ⊆ ball s := Metric.closedBall_subset_closedBall (by linarith)
  exact setIntegral_mono_set hc (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall he)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

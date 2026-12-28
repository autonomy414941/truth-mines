module

public import TruthMines.Results.VacuumHarmonicContinuation.ConeAverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted slice energies control ball averages -/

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

def ballK (Λ : ℝ) := averageCost * (Λ⁻¹)^(-3/2:ℝ)

theorem ballK_pos (hl : 0 < Λ) : 0 < ballK Λ :=
  mul_pos cost_pos (Real.rpow_pos_of_pos (inv_pos.mpr hl) _)

theorem sample_ltwo (hl : 2 ≤ Λ) (hx : x ∈ ball t) (hs : 0 < s)
    {a : ℝ} {F : V → ℝ} (hc : onBall (t-s) F)
    (ha : 0 ≤ a) (he : cut (t-s) (fun p => F p ^ 2) ≤ a^2) :
    (∫ y in disk, F (track Λ t x y s)) ≤ ballK Λ * a * s^(-3/2:ℝ) := by
  have hp : 0 < Λ := by linarith
  let u := 2*(t-s) + s*Λ⁻¹
  have hu : u - s*Λ⁻¹ = 2*(t-s) := add_sub_cancel_right _ _
  have hx' : x ∈ ballAt u := by
    simp only [ballAt,Metric.mem_closedBall,dist_zero_right,u]
    linarith only [ball_iff.mp hx,hs,mul_le_of_le_one_right hs.le
      (inv_le_one_of_one_le₀ (by linarith : 1 ≤ Λ))]
  have hi := sample_bound (t := u) (s := s*Λ⁻¹) (a := a)
    (f := fun y => F (point (t-s) y)) (by positivity) (by rw [hu,ball_width]; exact hc)
    (by rw [hu,CompactIntegral.ltwo,body_eq,ball_width]; exact Real.sqrt_le_iff.mpr ⟨ha,he⟩) hx'
  rw [sampleBall,Real.mul_rpow hs.le (inv_nonneg.mpr hp.le)] at hi
  unfold track ballK
  simp_rw [smul_smul]
  exact hi.trans_eq (by ring)

def spent (g : Sym2Field4) (j m : ℕ) (t : ℝ) :=
  cut t (fun p => depth p ^ m * mag g j p ^ 2)

theorem spent_zero (g : Sym2Field4) (j : ℕ) (t : ℝ) :
    spent g j 0 t = squareCost g j t := by simp [spent,squareCost]

theorem depth_ball (ht : t ∈ times R) : onBall t depth :=
  onBall.of_cont (depth_cont R) fun _ hx => point_outer ht hx

theorem Patch.mean_square (a : Patch g U R Λ) (hr : Reach R t r) (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) (hs : s ∈ Icc 0 r) (hp : 0 < s)
    {j m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (he : spent g j m (t-s) ≤ depth (point t x) ^ m * C^2) :
    mean g j Λ t x s ≤ ballK Λ * C * s^(-3/2:ℝ) := by
  let w (p : V) := Real.sqrt (depth p ^ m)
  let F (p : V) := w p * mag g j p
  have hw : onBall (t-s) w := ContinuousOn.sqrt ((depth_ball (hr.time hs)).pow m)
  have hf : onBall (t-s) F := hw.mul (a.on_ball (hr.time hs) (mag_cont a.geo j))
  have heq : cut (t-s) (fun p => F p ^ 2) = spent g j m (t-s) := by
    refine cut_eq fun z hz => ?_
    simp only [F,w,mul_pow,Real.sq_sqrt (pow_nonneg
      (depth_nonneg (point_outer (hr.time hs) hz)) m)]
  have hw₀ : 0 < w (point t x) := Real.sqrt_pos.mpr (pow_pos hd _)
  have hb := sample_ltwo a.big hx hp hf (mul_nonneg hw₀.le hC) (by
    rw [heq,mul_pow,show w (point t x)^2 = depth (point t x)^m from
      Real.sq_sqrt (pow_nonneg hd.le m)]
    exact he)
  apply le_of_mul_le_mul_left _ hw₀
  rw [mean,← integral_const_mul]
  refine le_trans ?_ (hb.trans_eq (by ring))
  have hc : ContinuousOn (fun y => F (track Λ t x y s)) disk :=
    (ContinuousOn.sqrt (((depth_cont R).comp
      (track_cont continuousOn_const continuousOn_id continuousOn_const)
      (fun _ hy => track_mem a.big hr hx hy hs)).pow m)).mul (a.fixed_cont hr hx j hs)
  refine setIntegral_mono_on (((a.fixed_cont hr hx j hs).const_mul _).integrableOn_compact
    (isCompact_closedBall _ _)) (hc.integrableOn_compact (isCompact_closedBall _ _))
    measurableSet_closedBall fun y hy => ?_
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (pow_le_pow_left₀ hd.le
    ((le_add_of_nonneg_right (show (0:ℝ) ≤ 3/4*s by positivity)).trans
      (a.track_depth hr hx hy hs)) m)) (mag_nn _ _ _)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

module

public import TruthMines.Results.VacuumHarmonicContinuation.TrialPeaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The spacetime sixth-power bound with parameter-independent leading coefficient -/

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

namespace Trial

variable (u : Trial) {p : V} {t s : ℝ} {x : Vec3}

variable {B : ℝ}

def leadV (Λ : ℝ) := Λ^3*Past.sixthK (trackK Λ+4)

theorem leadV_nn {Λ : ℝ} (h : 0 < Λ) : 0 ≤ leadV Λ :=
  mul_nonneg (pow_nonneg h.le _) (kin_pos Λ)

theorem v_point (hB : Cutoff u.g u.R u.Λ u.σ B)
    (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hd : 0 < depth (point t x)) :
    line x u.Vcost t ≤ leadV u.Λ*(line x u.W t*u.peakSum x t) + B^3*line x u.E t := by
  have hp := u.member ht hx
  have hw := u.W_nn (point t x)
  have he := mul_le_mul_of_nonneg_left (u.kinetic hB ht hx hd)
    (mul_nonneg (density_nn u.g (point t x)) hw)
  have hs := mul_le_mul_of_nonneg_left (u.third_paid hp hd) (pow_nonneg hB.pos.le 3)
  have hu := mul_le_mul_of_nonneg_right (u.comparison hp).2
    (mul_nonneg (kin_pos u.Λ) (mul_nonneg hw (u.peak_nonneg ht hx hd)))
  unfold line Vcost leadV
  linarith only [he,hs,hu]

theorem v_line (hB : Cutoff u.g u.R u.Λ u.σ B)
    (ht : t ∈ u.timespan) (hx : x ∈ ball t) :
    (∫ s in (-u.R)..t, line x u.Vcost s) ≤
    ∫ s in (-u.R)..t, line x (fun p => (4*leadV u.Λ)*u.duo p + B^3*u.E p) s := by
  have hw := u.vert_cont u.cW ht hx
  have hv := u.vert_cont u.cV ht hx
  have hk := u.vert_cont u.cDuo ht hx
  have he := u.vert_cont u.cE ht hx
  let J (s : ℝ) := line x u.W s * u.peakSum x s
  have hj : ContinuousOn J (Icc (-u.R) t) := hw.mul (u.peak_cont ht hx)
  have hi (f : ℝ → ℝ) (h : ContinuousOn f (Icc (-u.R) t)) :
      IntervalIntegrable f volume (-u.R) t := h.intervalIntegrable_of_Icc ht.1
  refine (intervalIntegral.integral_mono_on_of_le_Ioo ht.1 (hi _ hv)
    (g := fun s => leadV u.Λ * J s + B^3 * line x u.E s)
    (hi _ ((hj.const_mul _).add (he.const_mul _))) ?_).trans ?_
  · intro s hs
    have hs' : s ∈ u.timespan := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hm : x ∈ openBall s := by
      rw [Metric.mem_ball,dist_zero_right]
      linarith only [ball_iff.mp hx,hs.2]
    exact u.v_point hB hs' (Metric.ball_subset_closedBall hm) (depth_pos (u.at_time hs').2 hm)
  change _ ≤ ∫ s in (-u.R)..t, 4*leadV u.Λ*line x u.duo s + B^3*line x u.E s
  rw [intervalIntegral.integral_add ((hi _ hj).const_mul _) ((hi _ he).const_mul _),
    intervalIntegral.integral_add ((hi _ hk).const_mul _) ((hi _ he).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left (u.peaks ht hx) (leadV_nn u.geom.pos)).trans_eq
    (by ring)) le_rfl

theorem V_total (hB : Cutoff u.g u.R u.Λ u.σ B) :
    u.total u.Vcost ≤ 4*leadV u.Λ*u.Λ^3*u.total u.Q + B^3*u.total u.E := by
  have hf : ContinuousOn (fun p => (4*leadV u.Λ)*u.duo p) u.region := u.cDuo.const_mul _
  have hg : ContinuousOn (fun p => B^3*u.E p) u.region := u.cE.const_mul _
  have hu := u.line_mono (g := fun p => (4*leadV u.Λ)*u.duo p + B^3*u.E p)
    u.cV (hf.add hg) (fun _ ht _ hx => u.v_line hB ht hx)
  rw [u.total_add hf hg,u.total_mul,u.total_mul] at hu
  have hq : ContinuousOn (fun p => u.Λ^3*u.Q p) u.region := u.cQ.const_mul _
  have hh := u.total_mono u.cDuo hq (fun _ hp _ => u.duo_le hp)
  rw [u.total_mul] at hh
  exact hu.trans (add_le_add ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg (by norm_num) (leadV_nn u.geom.pos))).trans_eq (by ring)) le_rfl)

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

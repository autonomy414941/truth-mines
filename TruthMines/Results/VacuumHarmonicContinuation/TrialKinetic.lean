module

public import TruthMines.Results.VacuumHarmonicContinuation.TrialLine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time interpolation on surviving vertical labels -/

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

def arc (x : Vec3) := samples u.g u.Λ x u.r

theorem control (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hd : 0 < depth (point t x)) :
    Past.Control (u.arc x) (-u.R) t (trackK u.Λ+4) (u.h (point t x)) := by
  have hr (s : ℝ) (hs : s ∈ Icc (-u.R) t) :=
    u.r_pos (u.prior ht hx hs) (hd.trans_le (u.deeper ht hx hs))
  refine u.geom.sample_control (u.at_time ht) hx (le_add_of_nonneg_right (by norm_num))
    (u.h_pos (u.member ht hx) hd) (u.level_cont ht hx hd) hr ?_
    (fun _ hl => u.account ht hx hd hl)
  intro s hs
  have hp := u.prior ht hx hs
  have hh := hd.trans_le (u.deeper ht hx hs)
  have he : 0 ≤ u.σ⁻¹ / depth (point s x) := div_nonneg (inv_pos.mpr u.plan.pos).le hh.le
  have hu : u.Y (point s x) / 4 + u.σ⁻¹ / depth (point s x) / 2 ≤ u.r (point s x) :=
    u.plan.lower _ hp hh
  change u.Y (point s x) ≤ _
  linarith only [he,hu,mul_nonneg (zero_le_one.trans (track_big u.geom.pos).1) (hr s hs).le]

theorem peak_F (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hd : 0 < depth (point t x)) :
    Past.peak (-u.R) (u.arc x).f t = Past.peak (-u.R) (line x u.F) t := by
  apply congrArg sSup
  apply Set.image_congr
  intro z hz
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro y hy
  let s := t-(t-(-u.R))*z*y
  have he : s ∈ Icc (-u.R) t := Past.past_mem (right_mem_Icc.mpr ht.1) hz hy
  have hr : u.ir (point s x) = (u.r (point s x))⁻¹ :=
    recip_eq _ _ _ (hd.trans_le (u.deeper ht hx he))
  change access u.g (point s x)^2 / u.r (point s x) =
    u.ir (point s x) * access u.g (point s x)^2
  rw [hr,div_eq_mul_inv,mul_comm]

theorem kin_pos (Λ : ℝ) : 0 ≤ Past.sixthK (trackK Λ+4) := by
  unfold Past.sixthK
  positivity

def peakSum (x : Vec3) (t : ℝ) :=
  Past.peak (-u.R) (line x u.F) t^3 + Past.peak (-u.R) (line x u.G) t^3

theorem peak_nonneg (ht : t ∈ u.timespan) (hx : x ∈ ball t) (hd : 0 < depth (point t x)) :
    0 ≤ u.peakSum x t := by
  have hc := u.control ht hx hd
  unfold peakSum
  rw [← u.peak_F ht hx hd]
  exact add_nonneg (pow_nonneg hc.fpos _) (pow_nonneg hc.qpos _)

theorem time_eq (hd : 0 < depth p) :
    u.timeCost p = u.S p^6 / (u.h p)^3 := by
  have hi : u.ih p = (u.h p)⁻¹ := recip_eq _ _ _ hd
  rw [timeCost,hi,inv_pow,div_eq_mul_inv,mul_comm]

theorem kinetic_late (ht : t ∈ u.timespan) (hx : x ∈ ball t)
    (hd : 0 < depth (point t x)) (hl : -u.R/2 ≤ t)
    {B : ℝ} (hB : 4*Past.timeK (trackK u.Λ+4)/(u.R/2) ≤ B) :
    u.timeCost (point t x) ≤ Past.sixthK (trackK u.Λ+4) * u.peakSum x t +
      B^3*u.S (point t x)^3 := by
  rw [u.time_eq hd,peakSum,← u.peak_F ht hx hd]
  have hk : u.S (point t x) ≤ (u.arc x).K t + (u.arc x).A t :=
    (size_parts (T u.g 3 (point t x))).trans
      (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))
  exact (u.control ht hx hd).sixth (mag_nn u.g 3 _) hk (half_pos u.geom.positive)
    (by linarith only [hl]) hB

end Trial

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

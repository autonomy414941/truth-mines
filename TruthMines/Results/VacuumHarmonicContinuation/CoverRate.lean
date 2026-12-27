module

public import TruthMines.Results.VacuumHarmonicContinuation.History
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Derivative of the main weight including the conical boundary term -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

theorem cover_axis {w : V → ℝ} {i : Idx} (hd : p 0 < 0) (hc : ContDiffAt ℝ 1 w p) :
    derivAlong g p i (fun q => w q * depth q^6) =
      derivAlong g p i w * depth p^6 +
        w p * (6*depth p^5*derivAlong g p i depth) := by
  have hw : Rate g p i w (derivAlong g p i w) := ⟨hc,rfl⟩
  have hu : Rate g p i depth (derivAlong g p i depth) :=
    ⟨(depth_rate g hd i).regular,rfl⟩
  simpa using (hw.mul (along_pow hu 6)).rate

theorem cover_rule {w : V → ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
    (hc : ContDiffAt ℝ 1 w p) (v : Direction) :
    slope v (fun q => w q * depth q^6) p =
      slope v w p * depth p^6 + w p * (6*depth p^5*slope v depth p) := by
  rw [slope_frame b.geo (b.mem hp),slope_frame b.geo (b.mem hp) _ w,
    slope_frame b.geo (b.mem hp) _ depth,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [cover_axis hp.2.1 hc]; ring

namespace Schedule
variable (a : Schedule g R Λ T' σ j) (b : Patch g U R Λ)
  (hp : p ∈ strip R T') (hd : 0 < depth p)
include a

theorem level_pos (hp : p ∈ strip R T') (hd : 0 < depth p) :
    0 < level g σ j p := by
  have := a.pos
  have := mag_nn g 2 p
  exact lt_of_lt_of_le (by positivity) (a.lower p hp hd)

theorem hist_pos (hp : p ∈ strip R T') (hd : 0 < depth p) :
    0 < level g σ (history R j) p := by
  have := a.pos
  have := mag_nn g 2 p
  exact lt_of_lt_of_le (by positivity) (a.hist_lower hp hd)

include b hp hd

theorem paid (hv : causal (g p) v) :
    σ*level g σ (history R j) p*v 0 ≤
      σ*gapK Λ*(slope v (logN g) p + v 0*payment R j (p 0)) + 2/depth p*v 0 := by
  have hh := outer_time hp.1
  have hn := (le_trans (by norm_num : (1:ℝ) ≤ 4) b.gap_big)
  have hu := mul_le_mul_of_nonneg_right (a.self_le hh) hv.1
  have hm := mul_le_mul_of_nonneg_left hu (zero_le_one.trans hn)
  have hx := mul_le_mul_of_nonneg_right hn (mul_nonneg (a.hist_nn hh) hv.1)
  have ht := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (trace_le g p)) hv.1
  have he : level g σ (history R j) p * v 0 ≤
      gapK Λ*(slope v (logN g) p + v 0*payment R j (p 0)) + 2*(σ⁻¹/depth p)*v 0 := by
    unfold level payment
    linarith only [a.gap p hp hd v hv,hm,hx,ht]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he a.pos.le).trans_eq ?_
  have hs := a.pos
  field_simp

theorem cover_slope (hv : causal (g p) v) :
    slope v (cover g R Λ σ j) p ≤
      -(σ*level g σ (history R j) p*cover g R Λ σ j p*v 0) := by
  have hw := shield_pos g R Λ σ j p
  have hh : slope v (shield g R Λ σ j) p = shield g R Λ σ j p *
      (-(σ*gapK Λ)*(slope v (logN g) p + v 0*payment R j (p 0))) :=
    b.tilt_slope hp.1 a.pay_cont _ _
  unfold cover
  rw [cover_rule b hp.1 (a.shield_reg b hp.1),hh]
  have hu := mul_le_mul_of_nonneg_right (a.paid b hp hd hv) hd.le
  rw [add_mul,mul_right_comm (2/depth p),div_mul_cancel₀ _ hd.ne'] at hu
  have he := b.depth_escape hp.1 hv
  have ht := mul_nonneg hw.le (pow_nonneg hd.le 5)
  linarith only [mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left he ht,
    mul_nonneg ht hv.1]

end Schedule

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

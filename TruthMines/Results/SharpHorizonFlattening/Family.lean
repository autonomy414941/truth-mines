/- SPDX-License-Identifier: MIT -/
module

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.GCongr
public import TruthMines.Results.SharpHorizonFlattening.Speed
public import TruthMines.Results.SharpHorizonFlattening.Stability
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set Filter Topology MeasureTheory
open scoped ContDiff
@[expose] public section
noncomputable section
namespace TruthMines.Results.SharpHorizonFlattening.Parameters
variable (p : Parameters)

def h (x : ℝ) := 3 * p.y x ^ 2 / p.B x
def r (x : ℝ) := p.A * (4 - p.y x ^ 3) / p.y x
def slope (x : ℝ) := -(p.v x / p.target x)
def z (x : ℝ) := 2 * p.v x / (3 * p.y x ^ 3)

theorem ht (x : ℝ) : 0 < p.target x := by
  have h1 := p.hA
  have h2 := p.y_pos x
  unfold target
  positivity

theorem sh : ContDiff ℝ ∞ p.h :=
  (contDiff_const.mul (p.sy.pow 2)).div p.sB (fun x => (p.B_pos x).ne')

theorem sr : ContDiff ℝ ∞ p.r :=
  (contDiff_const.mul (contDiff_const.sub (p.sy.pow 3))).div p.sy (fun x => (p.y_pos x).ne')

theorem ss : ContDiff ℝ ∞ p.slope :=
  (p.sv.div p.st fun x => (p.ht x).ne').neg

theorem sz : ContDiff ℝ ∞ p.z :=
  (contDiff_const.mul p.sv).div (contDiff_const.mul (p.sy.pow 3))
    (fun x => by have := p.y_pos x; positivity)

theorem h_pos (x : ℝ) : 0 < p.h x :=
  div_pos (mul_pos (by norm_num) (pow_pos (p.y_pos x) _)) (p.B_pos x)

theorem dr (x : ℝ) : HasDerivAt p.r (p.h x * p.slope x) x := by
  have h1 := p.dy x
  have h2 := p.y_pos x
  have h3 := p.B_pos x
  have h4 := p.hA
  convert ((((h1.pow 3).const_sub 4).const_mul p.A).div h1 h2.ne') using 1
  · rfl
  unfold h slope v target
  have h5 : 0 < 4 + 2 * p.y x ^ 3 := by positivity
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem slope_pos_end {x : ℝ} (hx : 0 < x) (ht : 1 + p.e ≤ p.target x) :
    p.slope x = -1 := by
  rw [slope, p.mix hx.le, p.cut_on ht, one_mul, add_sub_cancel, div_self (p.ht x).ne']

theorem slope_neg (x : ℝ) : p.slope (-x) = -p.slope x := by
  simp [slope, p.v_neg, target, y, neg_div]

theorem flat {b : ℝ} (hb : 0 < b) (ht : 1 + p.e < p.target b) :
    (∀ᶠ x in 𝓝 (-b), p.slope x = 1) ∧ (∀ᶠ x in 𝓝 b, p.slope x = -1) := by
  have h1 : ∀ᶠ x in 𝓝 b, p.slope x = -1 := by
    filter_upwards [lt_mem_nhds hb, p.st.continuous.continuousAt.eventually
      (lt_mem_nhds ht)] with x hx h
    exact p.slope_pos_end hx (le_of_lt h)
  refine ⟨?_, h1⟩
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 (-b)) (𝓝 b) := by
    simpa using (continuous_neg.continuousAt (x := -b)).tendsto
  filter_upwards [hn.eventually h1] with x hx
  change p.slope (-x) = -1 at hx
  rwa [p.slope_neg, neg_inj] at hx

def sphere (b : ℝ) (hb : 0 < b) (hc : p.y b ^ 3 = 4) (ht : 1 + p.e < p.target b) :
    Meridian := by
  have ha : p.r (-b) = 0 := by
    rw [r, show p.y (-b) = p.y b by simp [y], hc]
    simp
  have hd : p.r b = 0 := by simp [r, hc]
  obtain ⟨hn, hs⟩ := p.flat hb ht
  refine { a := -b, b := b, lt := by linarith, h := p.h, r := p.r, p := p.slope,
           smooth_h := p.sh, smooth_r := fun x _ => p.sr.contDiffAt,
           smooth_p := fun x _ => p.ss.contDiffAt, speed := fun x _ => p.h_pos x,
           radius := ?_, slope := fun x _ => p.dr x,
           north := ⟨ha, hn.self_of_nhds, flat_pole (k := 1) p.sh.continuous ha ?_⟩,
           south := ⟨hd, hs.self_of_nhds, flat_pole (k := -1) p.sh.continuous hd ?_⟩ }
  · intro x hx
    have h1 : p.y x < p.y b := by
      have he : x ^ 2 < b ^ 2 := by nlinarith [hx.1, hx.2]
      unfold y
      gcongr
    have h2 := pow_lt_pow_left₀ h1 (p.y_pos x).le (by decide : 3 ≠ 0)
    rw [hc] at h2
    exact div_pos (mul_pos p.hA (sub_pos.mpr h2)) (p.y_pos x)
  · filter_upwards [hn] with x hx
    simpa only [hx] using p.dr x
  · filter_upwards [hs] with x hx
    simpa only [hx] using p.dr x

/-- The unused term in the logarithmic derivative estimate. -/
def margin (x : ℝ) := 4 * p.A * (p.y x ^ 3 - 1) / (3 * p.y x ^ 4) * deriv p.v x

theorem margin_nonneg (x : ℝ) : 0 ≤ p.margin x := by
  have ha := p.hA
  have hy := p.y_pos x
  have hy' := sub_nonneg.mpr (one_le_pow₀ (p.y_gt x).le (n := 3))
  exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hy') (by positivity))
    p.mono.deriv_nonneg

theorem margin_pos : 0 < p.margin 0 := by
  have hv : p.v =ᶠ[𝓝 0] p.d := by
    filter_upwards [p.st.continuous.continuousAt.eventually
      (gt_mem_nhds p.target_zero)] with x hx
    simp [v, B, p.cut_off (le_of_lt hx)]
  have h := Real.sqrt_pos.2 (p.rad 0)
  have h0 := (((hasDerivAt_id' (0:ℝ)).pow 2).add_const (p.e ^ 2)).sqrt (p.rad 0).ne'
  have h1 := (hasDerivAt_id' (0:ℝ)).div h0 h.ne'
  have h2 : 0 < deriv p.v 0 := by
    rw [hv.deriv_eq]
    unfold d
    erw [h1.deriv]
    simp only [one_mul, zero_mul, sub_zero]
    exact div_pos h (pow_pos h 2)
  have ha := p.hA
  have hy := p.y_pos 0
  have hy' := sub_pos.mpr (one_lt_pow₀ (p.y_gt 0) (by decide : 3 ≠ 0))
  exact mul_pos (div_pos (mul_pos (by positivity) hy') (by positivity)) h2

theorem margin_cont : Continuous p.margin := by
  have hd : Continuous (deriv p.v) := continuous_iff_continuousAt.mpr
    fun _ => (p.sv.contDiffAt.derivWithin (m := 0) (by simp)).continuousAt
  exact ((continuous_const.mul ((p.sy.continuous.pow 3).sub continuous_const)).div
    (continuous_const.mul (p.sy.continuous.pow 4))
    (fun x => by change 3 * p.y x ^ 4 ≠ 0; have := p.y_pos x; positivity)).mul hd

theorem riccati (x : ℝ) :
    deriv (fun t => p.slope t + p.r t * p.z t) x =
      -(p.h x * p.r x * p.z x ^ 2) - p.margin x := by
  have eq : (fun t => p.slope t + p.r t * p.z t) =
      fun t => (4 * p.A * (1 - p.y t ^ 3) / (3 * p.y t ^ 4)) * p.v t := by
    funext t
    have h1 := p.y_pos t
    have h2 := p.hA
    have h3 : 0 < 4 + 2 * p.y t ^ 3 := by positivity
    dsimp only [slope,r,z,target]
    field_simp
    ring
  have h1 := p.y_pos x
  have h2 := p.B_pos x
  have h3 := p.dy x
  have hd := ((((h3.pow 3).const_sub 1).const_mul (4 * p.A)).div
    ((h3.pow 4).const_mul 3) (by change 3 * p.y x ^ 4 ≠ 0; positivity)).mul (p.sv.differentiable (by simp) x).hasDerivAt
  erw [eq, hd.deriv]
  norm_num [Pi.pow_apply, Pi.div_apply]
  unfold h r z margin
  rw [show p.v x = p.d x * p.B x from rfl]
  field_simp
  ring

end TruthMines.Results.SharpHorizonFlattening.Parameters
end

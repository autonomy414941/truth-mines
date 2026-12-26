/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpCalabiProfile.Model
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr

@[expose] public section

open Set Filter Topology Real MeasureTheory
open scoped ContDiff
namespace TruthMines.Results.SharpCalabiProfile
noncomputable section

/-- A switch on [c,c+d]. -/
def step (c d x : ℝ) : ℝ := smoothTransition ((x - c) / d)

theorem step_zero {c d x : ℝ} (hd : 0 < d) (hx : x ≤ c) : step c d x = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hd.le)

theorem step_one {c d x : ℝ} (hd : 0 < d) (hx : c + d ≤ x) : step c d x = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ hd).2 (by linarith))

theorem step_smooth (c d x : ℝ) : ContDiffAt ℝ ∞ (step c d) x := by
  unfold step
  fun_prop

/-- Interpolate *expansions* in decreasing order. Besides the convex
average of the potentials this gains two nonnegative terms. -/
def mix (c d : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - step c d x) * f x + step c d x * g x

theorem mix_smooth {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (c d : ℝ) : ContDiffAt ℝ ∞ (mix c d f g) x :=
  ((contDiffAt_const.sub (step_smooth c d x)).mul hf).add ((step_smooth c d x).mul hg)

theorem mix_ge {f g : ℝ → ℝ} {x : ℝ} (h : g x ≤ f x) (c d : ℝ) :
    g x ≤ mix c d f g x := by
  unfold mix
  have hs : step c d x ≤ 1 := smoothTransition.le_one _
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 h)]

theorem mix_tide {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (hn : 0 ≤ tide f x) (hm : 0 ≤ tide g x)
    (hle : g x ≤ f x) (c : ℝ) {d : ℝ} (hd : 0 < d) :
    0 ≤ tide (mix c d f g) x := by
  have hu : Monotone (step c d) :=
    fun _ _ h => smoothTransition.monotone (div_le_div_of_nonneg_right
      (sub_le_sub h le_rfl) hd.le)
  have h₁ := ((step_smooth c d x).differentiableAt (by simp)).hasDerivAt
  have h₂ := (hf.differentiableAt (by simp)).hasDerivAt
  have h₃ := (hg.differentiableAt (by simp)).hasDerivAt
  have he : tide (mix c d f g) x = (1 - step c d x) * tide f x + step c d x * tide g x +
      deriv (step c d) x * (f x - g x) +
      (1 - step c d x) * step c d x * (f x - g x) ^ 2 := by
    have hder : HasDerivAt (mix c d f g) _ x :=
      (((h₁.const_sub 1).mul h₂).add (h₁.mul h₃))
    unfold tide
    rw [hder.deriv]
    unfold mix
    ring
  rw [he]
  have hp : 0 ≤ step c d x := smoothTransition.nonneg _
  have hq : 0 ≤ 1 - step c d x := sub_nonneg.2 (smoothTransition.le_one _)
  exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hq hn) (mul_nonneg hp hm))
    (mul_nonneg hu.deriv_nonneg (sub_nonneg.2 hle)))
    (mul_nonneg (mul_nonneg hq hp) (sq_nonneg _))

def first (x : ℝ) := 1 / x

def last (r x : ℝ) := -r / (1 - r * x)

theorem first_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ ∞ first x :=
  contDiffAt_const.div contDiffAt_id hx.ne'

theorem last_smooth {r x : ℝ} (hx : r * x < 1) : ContDiffAt ℝ ∞ (last r) x :=
  contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id))
    (sub_pos.2 hx).ne'

theorem first_tide {x : ℝ} (hx : 0 < x) : tide first x = 0 := by
  have hd : HasDerivAt first _ x :=
    (hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.ne'
  unfold tide
  rw [hd.deriv]
  unfold first
  field_simp; ring

theorem last_tide {r x : ℝ} (hx : r * x < 1) : tide (last r) x = 0 := by
  have hp := (sub_pos.2 hx).ne'
  have hd : HasDerivAt (last r) _ x :=
    (hasDerivAt_const x (-r)).div (((hasDerivAt_id' x).const_mul r).const_sub 1) hp
  unfold tide
  rw [hd.deriv]
  unfold last
  field_simp; ring

theorem tide_agree {z y : ℝ → ℝ} {x : ℝ} (h : z =ᶠ[𝓝 x] y) :
    tide z x = tide y x := by
  unfold tide
  rw [h.deriv_eq, h.eq_of_nhds]

end
end TruthMines.Results.SharpCalabiProfile

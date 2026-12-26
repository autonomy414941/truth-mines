/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Realize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Set Filter Topology Real
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape
noncomputable section

/-! A narrow exponential pulse turns the velocity near the initial point.
The rest of the segment approximates a flat optical model. -/

def wave (t d s : ℝ) : ℝ := -d * cos (t-d*s) / sin (t-d*s)

def pulse (e s : ℝ) : ℝ := exp (-s/e)

def lapse (t d a e s : ℝ) : ℝ :=
  log (sin (t-d*s)) + a * e * pulse e s

def side (d b e s : ℝ) : ℝ := d + b * pulse e s

def perturb (t d a b e s : ℝ) : ℝ :=
  -2*a*wave t d s + 2*d*b + (a^2+b^2)*pulse e s

def bend (t d a b e s : ℝ) : ℝ :=
  (a / e + perturb t d a b e s) * pulse e s

def cost (F H e s : ℝ) : ℝ := (F / e + H) * pulse e s + 2*e

theorem pulse_deriv (e s : ℝ) :
    HasDerivAt (pulse e) (-pulse e s / e) s := by
  unfold pulse
  convert (((hasDerivAt_id' s).neg.div_const e).exp) using 1
  simp only [Pi.neg_apply]
  ring

private theorem inner_hasDeriv (t d s : ℝ) :
    HasDerivAt (fun x => t - d*x) (-d) s := by
  simpa using ((hasDerivAt_id' s).const_mul d).const_sub t

theorem wave_deriv {t d s : ℝ} (hs : sin (t-d*s) ≠ 0) :
    HasDerivAt (wave t d) (-(wave t d s)^2 - d^2) s := by
  have h := inner_hasDeriv t d s
  unfold wave
  convert ((h.cos.const_mul (-d)).div h.sin hs) using 1
  field_simp
  ring

theorem slope_lapse {t d s a e : ℝ} (he : 0 < e) (hs : sin (t-d*s) ≠ 0) :
    deriv (lapse t d a e) s = wave t d s - a * pulse e s := by
  have h := inner_hasDeriv t d s
  apply HasDerivAt.deriv
  convert (h.sin.log hs).add ((pulse_deriv e s).const_mul (a*e)) using 1
  · rfl
  · unfold wave
    field_simp
    ring

theorem side_deriv (d b e s : ℝ) : deriv (side d b e) s = -b/e * pulse e s := by
  apply HasDerivAt.deriv
  convert ((pulse_deriv e s).const_mul b).const_add d using 1
  · rfl
  · ring

theorem lapse_hessian {t d s a b e : ℝ} (he : 0 < e) (hs : sin (t-d*s) ≠ 0) :
    deriv (deriv (lapse t d a e)) s + deriv (lapse t d a e) s ^ 2 +
      side d b e s ^ 2 = bend t d a b e s := by
  have hsin : ∀ᶠ x in 𝓝 s, sin (t-d*x) ≠ 0 :=
    (show ContinuousAt (fun x => sin (t-d*x)) s by fun_prop).eventually_ne hs
  have hder : deriv (lapse t d a e) =ᶠ[𝓝 s] (wave t d - fun x => a * pulse e x) :=
    hsin.mono fun _ hx => slope_lapse he hx
  rw [hder.deriv_eq, slope_lapse he hs,
    ((wave_deriv hs).sub ((pulse_deriv e s).const_mul a)).deriv]
  unfold side bend perturb
  ring

theorem smooth_profiles {t d s a b e F H : ℝ}
    (hs : sin (t-d*s) ≠ 0) :
    Profiles (lapse t d a e) (side d b e) (bend t d a b e) (cost F H e) s := by
  have hw : ContDiffAt ℝ ∞ (wave t d) s := by unfold wave; fun_prop
  have hp : ContDiffAt ℝ ∞ (pulse e) s := by unfold pulse; fun_prop
  unfold Profiles lapse side bend cost perturb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

end
end TruthMines.Results.SharpOpticalEscape

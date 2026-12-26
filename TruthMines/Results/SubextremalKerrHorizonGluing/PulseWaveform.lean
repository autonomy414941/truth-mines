module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RaychaudhuriControl
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Compactly supported pulses and their exponential moments
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


open MeasureTheory

/-- Time is measured relative to the central cut. -/
structure Waveform where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  off : ∀ t, 1/16 < |t| → val t = 0

namespace Waveform

instance : CoeFun Waveform (fun _ => ℝ → ℝ) := ⟨val⟩

def seed : Waveform where
  val t := bumpHalf01 (8*t+1/2)
  smooth := (contDiff_bumpHalf01 (n := ⊤)).comp (by fun_prop)
  off := by
    intro t ht
    rcases lt_abs.mp ht with ht|ht
    · exact bumpHalf01_eq_zero_of_one_le (by linarith)
    · exact bumpHalf01_eq_zero_of_le_zero (by linarith)

def scale (f : Waveform) (c : ℝ) : Waveform where
  val t := c * f t
  smooth := contDiff_const.mul f.smooth
  off t ht := by rw [f.off t ht,mul_zero]

def add (f g : Waveform) : Waveform where
  val t := f t + g t
  smooth := f.smooth.add g.smooth
  off t ht := by rw [f.off t ht,g.off t ht,zero_add]

def diff (f : Waveform) : Waveform where
  val := deriv f
  smooth := (contDiff_infty_iff_deriv.mp f.smooth).2
  off t ht := by
    have he : (fun r => f r) =ᶠ[𝓝 t] fun _ => 0 :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds ht)).mono fun s hs => f.off s hs
    exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he).deriv

def L (f : Waveform) (a : ℝ) := ∫ t in (-(1/4) : ℝ)..1/4, Real.exp (-a*t) * f t

lemma integ (f : Waveform) (a : ℝ) :
    IntervalIntegrable (fun t => Real.exp (-a*t) * f t) volume (-(1/4)) (1/4) :=
  (Continuous.mul (by fun_prop) f.smooth.continuous).intervalIntegrable _ _

lemma seed_pos (a : ℝ) : 0 < seed.L a := by
  refine intervalIntegral.integral_pos (by norm_num : -(1/4:ℝ) < 1/4)
    ((Continuous.mul (by fun_prop) seed.smooth.continuous).continuousOn) ?_ ?_
  · intro x _
    exact mul_nonneg (Real.exp_pos _).le (bumpHalf01_nonneg _)
  · refine ⟨0,by norm_num,?_⟩
    simp only [seed,mul_zero,zero_add,bumpHalf01_half,Real.exp_zero,mul_one,zero_lt_one]

lemma L_scale (f : Waveform) (a c : ℝ) : (f.scale c).L a = c * f.L a := by
  rw [L,L,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  exact mul_left_comm _ _ _

lemma L_add (f g : Waveform) (a : ℝ) : (f.add g).L a = f.L a + g.L a := by
  rw [L,L,L,← intervalIntegral.integral_add (f.integ a) (g.integ a)]
  exact intervalIntegral.integral_congr fun _ _ => mul_add _ _ _

lemma L_diff (f : Waveform) (a : ℝ) : f.diff.L a = a * f.L a := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (-a*t) * f t)
      (Real.exp (-a*t) * f.diff t - a * (Real.exp (-a*t) * f t)) t := by
    have he : HasDerivAt (fun s => Real.exp (-a*s)) (Real.exp (-a*t) * -a) t :=
      ((hasDerivAt_id' t).const_mul (-a)).exp.congr_deriv (by simp)
    exact (he.mul (f.smooth.differentiable (by simp) t).hasDerivAt).congr_deriv
      (by simp only [diff]; ring)
  apply sub_eq_zero.mp
  rw [L,L,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub
    (f.diff.integ a) ((f.integ a).const_mul a),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((f.diff.integ a).sub ((f.integ a).const_mul a))]
  rw [f.off _ (by norm_num : (1/16:ℝ) < |1/4|), f.off _ (by norm_num : (1/16:ℝ) < |-(1/4)|)]
  ring

lemma L_translate (f : Waveform) (a s : ℝ) (hs : |s| < 1/8) :
    (∫ t in (-(1/4) : ℝ)..1/4, Real.exp (-a*t) * f (t+s)) = Real.exp (a*s) * f.L a := by
  let g : ℝ → ℝ := fun t => Real.exp (-a*t) * f t
  have h (v : ℝ) (hv : |v| < 1/8) :
      (∫ t in -(1/4)+v..1/4+v, g t) = ∫ t, g t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    have ht' : 1/16 < |t| := by
      by_contra! hle
      rw [abs_le] at hle
      rw [abs_lt] at hv
      exact ht ⟨by linarith,by linarith⟩
    simp [g,f.off t ht']
  have h0 : f.L a = ∫ t, g t := by
    simpa [L,g] using h 0 (by norm_num)
  rw [h0,← h s hs,← intervalIntegral.integral_comp_add_right,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [g]
  rw [← mul_assoc,← Real.exp_add,show a*s + -a*(t+s) = -a*t by ring]

end Waveform


end TruthMines.SubextremalKerrHorizonGluing.Pulse

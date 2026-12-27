module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowMoments

/-!
# The moment matrix and its translation law
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Waveform

def mix (f g : Waveform) (a b : ℝ) := (f.scale a).add (g.scale b)

lemma mix_diff (f g : Waveform) (a b : ℝ) :
    (mix f g a b).diff = mix f.diff g.diff a b := by
  apply same
  intro t
  exact (((f.derivative t).const_mul a).add ((g.derivative t).const_mul b)).deriv

lemma mix_L (f g : Waveform) (a b d : ℝ) : (mix f g a b).L d = a * f.L d + b * g.L d := by
  rw [mix,L_add,L_scale,L_scale]

lemma pair_mix (f g h : Waveform) (d a b : ℝ) :
    pair d h (mix f g a b) = a * pair d h f + b * pair d h g := by
  rw [mix,pair_add,pair_scale,pair_scale]

lemma mix_pair (f g h : Waveform) (d a b : ℝ) :
    pair d (mix f g a b) h = a * pair d f h + b * pair d g h := by
  rw [pair_symm,pair_mix,pair_symm _ h f,pair_symm _ h g]

def bill (f g : Waveform) (a b : ℝ) := cost f f * a^2 + 2*cost f g*a*b + cost g g * b^2

def potential (f g : Waveform) (a b : ℝ) :=
  flux f f / 2 * a^2 + flux g f * a * b + flux g g / 2 * b^2

def potentialD (f g : Waveform) (a b u v : ℝ) :=
  flux f f * a*u + flux g f * (b*u+a*v) + flux g g * b*v

lemma cost_mix (f g : Waveform) (a b : ℝ) :
    cost (mix f g a b) (mix f g a b) = bill f g a b := by
  simp only [cost,bill,mix_diff,mix_pair,pair_mix]
  rw [pair_symm _ g.diff f.diff]
  ring

lemma flux_mix (f g : Waveform) (a b u v : ℝ) :
    flux (mix f g a b) (mix f g u v) =
      potentialD f g a b u v + (flux f g - flux g f)*a*v := by
  simp only [flux,potentialD,mix_diff,mix_pair,pair_mix]
  ring

lemma loop_flux (a b u v : ℝ) :
    flux (mix loop loop.diff a b) (mix loop loop.diff u v) =
      potentialD loop loop.diff a b u v + flux loop loop*a*v := by
  rw [flux_mix,skew_flux]

lemma shifted_integral (f : Waveform) (a c : ℝ) :
    (∫ v in c - 1/4..c + 1/4, Real.exp (-a*v) * f (v-c)) = Real.exp (-a*c) * f.L a := by
  rw [sub_eq_add_neg,add_comm c,add_comm c,
    ← intervalIntegral.integral_comp_add_right,L,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [add_sub_cancel_right,← mul_assoc,← Real.exp_add,show -a*c + -a*t = -a*(t+c) by ring]

lemma plain (f : Waveform) (c : ℝ) :
    (∫ v in c - 1/4..c + 1/4, f (v-c)) = f.L 0 := by
  simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul] using f.shifted_integral 0 c

lemma weighted (f : Waveform) (c : ℝ) :
    (∫ v in c - 1/4..c + 1/4, Real.exp v * f (v-c)) = Real.exp c * f.L (-1) := by
  simpa only [neg_neg,one_mul] using f.shifted_integral (-1) c

end Waveform

end TruthMines.SubextremalKerrHorizonGluing.Pulse

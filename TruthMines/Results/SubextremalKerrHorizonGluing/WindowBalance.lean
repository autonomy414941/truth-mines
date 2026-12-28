module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseWaveform

/-!
# Quadratic moments and balance of a shear window
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse

open TruthMines.BlackHoleUniqueness

/-! ## Quadratic moments of compact shear profiles -/

namespace Waveform

lemma same {f g : Waveform} (h : ∀ t, f t = g t) : f = g := by
  cases f
  cases g
  simp only [mk.injEq]
  exact funext h

def prod (f g : Waveform) : Waveform where
  val t := f t * g t
  smooth := f.smooth.mul g.smooth
  off t ht := by rw [f.off t ht,zero_mul]

def pair (a : ℝ) (f g : Waveform) := (f.prod g).L a

lemma derivative (f : Waveform) (t : ℝ) : HasDerivAt f (f.diff t) t := by
  exact (f.smooth.differentiable (by simp) t).hasDerivAt

lemma pair_symm (a : ℝ) (f g : Waveform) : pair a f g = pair a g f := by
  have h : f.prod g = g.prod f := by
    cases f
    cases g
    simp only [prod,mul_comm]
  rw [pair,pair,h]

lemma pair_add (a : ℝ) (f g h : Waveform) :
    pair a f (g.add h) = pair a f g + pair a f h := by
  have he : f.prod (g.add h) = (f.prod g).add (f.prod h) := by
    simp only [prod,add,mul_add]
  rw [pair,pair,pair,he,L_add]

lemma pair_scale (a : ℝ) (f g : Waveform) (c : ℝ) :
    pair a f (g.scale c) = c * pair a f g := by
  have he : f.prod (g.scale c) = (f.prod g).scale c := by
    simp only [prod,scale,mul_left_comm]
  rw [pair,pair,he,L_scale]

lemma prod_diff (f g : Waveform) :
    (f.prod g).diff = (f.diff.prod g).add (f.prod g.diff) := by
  have he : deriv (f.prod g) = fun t => f.diff t * g t + f t * g.diff t := by
    funext t
    exact ((f.derivative t).mul (g.derivative t)).deriv
  exact same (congrFun he)

lemma parts (a : ℝ) (f g : Waveform) :
    pair a f.diff g + pair a f g.diff = a * pair a f g := by
  rw [pair,pair,pair,← L_add,← prod_diff,L_diff]

lemma pair_pos {f : Waveform} {b : ℝ} (h : f.L b ≠ 0) (a : ℝ) : 0 < pair a f f := by
  have hc := (Continuous.mul (by fun_prop : Continuous (fun t : ℝ => Real.exp (-a*t)))
    (f.prod f).smooth.continuous)
  apply intervalIntegral.integral_pos (by norm_num : -(1/4:ℝ) < 1/4) hc.continuousOn
  · intro t _
    exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
  have hex : ∃ t : ℝ, f t ≠ 0 := by
    by_contra! he
    exact h (by simp [L,he])
  obtain ⟨t,ht⟩ := hex
  have hi : |t| ≤ 1/16 := le_of_not_gt (fun hh => ht (f.off _ hh))
  rw [abs_le] at hi
  refine ⟨t,⟨by linarith,by linarith⟩,?_⟩
  exact mul_pos (Real.exp_pos _) (mul_self_pos.mpr ht)

/-- The symmetric cost form and the generally nonsymmetric torsion form. -/
def cost (f g : Waveform) := pair 0 f.diff g.diff / 4

def flux (f g : Waveform) := pair (-1) f.diff g / 2 + pair (-1) f.diff g.diff

lemma flux_square (f : Waveform) : flux f f =
    pair (-1) (f.diff.add (f.scale (1/2))) (f.diff.add (f.scale (1/2))) := by
  rw [flux,pair_add,pair_scale,pair_symm _ (f.diff.add _) f.diff,
    pair_symm _ (f.diff.add _) f,pair_add,pair_add,pair_scale,pair_scale,pair_symm _ f f.diff]
  have he := parts (-1) f f
  rw [pair_symm _ f f.diff] at he
  linarith

/-- A quadrature pair generates a signed covector. Its skew moment is
exactly the positive symmetric moment of its first component. -/
lemma skew_flux (f : Waveform) : flux f f.diff - flux f.diff f = flux f f := by
  have he := parts (-1) f.diff f
  rw [flux,flux,flux,pair_symm _ f.diff.diff f.diff]
  linarith

def loop := seed.diff.add seed

lemma loop_zero : loop.L (-1) = 0 := by
  rw [loop,L_add,L_diff]
  ring

lemma cost_pos : 0 < cost loop loop := by
  unfold cost
  apply div_pos _ (by norm_num)
  apply pair_pos (b := 1)
  rw [loop,L_diff,L_add,L_diff]
  linarith [seed_pos 1]

lemma flux_pos : 0 < flux loop loop := by
  rw [flux_square]
  apply pair_pos (b := 0)
  rw [L_add,L_diff,L_scale,loop,L_add,L_diff]
  linarith [seed_pos 0]

end Waveform

/-! ## The moment matrix and its translation law -/

namespace Waveform

def mix (f g : Waveform) (a b : ℝ) := (f.scale a).add (g.scale b)

lemma mix_diff (f g : Waveform) (a b : ℝ) :
    (mix f g a b).diff = mix f.diff g.diff a b := by
  apply same
  intro t
  exact (((f.derivative t).const_mul a).add ((g.derivative t).const_mul b)).deriv

lemma pair_mix (f g h : Waveform) (d a b : ℝ) :
    pair d h (mix f g a b) = a * pair d h f + b * pair d h g := by
  rw [mix,pair_add,pair_scale,pair_scale]

lemma mix_pair (f g h : Waveform) (d a b : ℝ) :
    pair d (mix f g a b) h = a * pair d f h + b * pair d g h := by
  rw [pair_symm,pair_mix,pair_symm _ h f,pair_symm _ h g]

def bill (f g : Waveform) (a b : ℝ) := cost f f * a^2 + 2*cost f g*a*b + cost g g * b^2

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

end Waveform

end TruthMines.SubextremalKerrHorizonGluing.Pulse

module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseWaveform

/-!
# Quadratic moments of compact shear profiles
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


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

lemma cost_symm (f g : Waveform) : cost f g = cost g f := by
  rw [cost,cost,pair_symm]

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

end TruthMines.SubextremalKerrHorizonGluing.Pulse

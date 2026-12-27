module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseWaveform
public import TruthMines.Results.SubextremalKerrHorizonGluing.IntermediateCancellation

/-!
# Normalized temporal profiles for the two correction channels
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


namespace Waveform

def shifted (f : Waveform) (κ : ℝ) := f.diff.add (f.scale κ)

lemma L_shifted (f : Waveform) (κ a : ℝ) : (f.shifted κ).L a = (a+κ) * f.L a := by
  rw [shifted,L_add,L_scale,L_diff,add_mul]

def first (κ : ℝ) := seed.scale (seed.L (-κ))⁻¹

def factor (κ : ℝ) : ℝ := (κ * (first κ).L (-2*κ))⁻¹

def second (κ : ℝ) := (((first κ).shifted κ).shifted κ).scale (factor κ)

def reference (κ : ℝ) := (first κ).scale (-factor κ)

def combined (κ r : ℝ) := (second κ).add ((reference κ).scale (r^2))

lemma first_pos (κ a : ℝ) : 0 < (first κ).L a := by
  rw [first,L_scale]
  exact mul_pos (inv_pos.mpr (seed_pos _)) (seed_pos _)

lemma first_mass (κ : ℝ) : (first κ).L (-κ) = 1 := by
  rw [first,L_scale,inv_mul_cancel₀ (seed_pos _).ne']

lemma second_mass {κ : ℝ} (hk : 0 < κ) : (second κ).L (-2*κ) = κ := by
  rw [second,L_scale,L_shifted,L_shifted,factor]
  have h₁ := (first_pos κ (-2*κ)).ne'
  have h₂ := mul_ne_zero hk.ne' h₁
  rw [show (-2*κ+κ) * ((-2*κ+κ) * (first κ).L (-2*κ)) =
    (κ * (first κ).L (-2*κ)) * κ by ring,← mul_assoc,inv_mul_cancel₀ h₂,one_mul]

lemma second_null (κ : ℝ) : (second κ).L (-κ) = 0 := by
  simp [second,L_scale,L_shifted]

lemma combined_null (κ r : ℝ) : (combined κ r).L (r-κ) = 0 := by
  simp only [combined,second,reference,L_add,L_scale,L_shifted]
  ring

lemma reference_apply (κ t : ℝ) : reference κ t = -factor κ * first κ t := rfl

lemma combined_apply (κ r t : ℝ) :
    combined κ r t = second κ t + r^2 * reference κ t := rfl

end Waveform


end TruthMines.SubextremalKerrHorizonGluing.Pulse

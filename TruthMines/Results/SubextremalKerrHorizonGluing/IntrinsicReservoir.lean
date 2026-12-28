module

public import TruthMines.Results.SubextremalKerrHorizonGluing.WindowImpulseIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Two-window compensation of optical cost and gradient potential

The unweighted optical cost is independent of the position of a
compact exponential-area window, whereas the exact torsion gradient
moment is multiplied by its exponential position. Two separated
windows therefore adjust these two quantities independently with
strictly positive squared amplitudes. A scalar offset of the gradient
potential has no torsion effect.
-/
@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir

open Pulse TruthMines.BlackHoleUniqueness

def firstSquare (c k₁ k₂ C W : ℝ) := (k₂*C-c*W)/(c*(k₂-k₁))
def secondSquare (c k₁ k₂ C W : ℝ) := (c*W-k₁*C)/(c*(k₂-k₁))

theorem squares_spec {c k₁ k₂ C W : ℝ} (hc : c≠0) (hk : k₁≠k₂) :
    c*(firstSquare c k₁ k₂ C W+secondSquare c k₁ k₂ C W)=C ∧
    k₁*firstSquare c k₁ k₂ C W+k₂*secondSquare c k₁ k₂ C W=W := by
  unfold firstSquare secondSquare
  constructor <;> field_simp [hc,sub_ne_zero.mpr hk.symm] <;> ring

def costCoefficient := Waveform.cost Waveform.loop Waveform.loop
def potentialCoefficient (o : ℝ) := Real.exp o*Waveform.flux Waveform.loop Waveform.loop/2

lemma costCoefficient_pos : 0<costCoefficient := Waveform.cost_pos

lemma potentialCoefficient_strict {o₁ o₂ : ℝ} (ho : o₁<o₂) :
    potentialCoefficient o₁<potentialCoefficient o₂ := by
  unfold potentialCoefficient
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr ho) Waveform.flux_pos) (by norm_num)

end TruthMines.SubextremalKerrHorizonGluing.Optics.Reservoir

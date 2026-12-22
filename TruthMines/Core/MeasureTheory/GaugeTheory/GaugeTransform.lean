/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
import Mathlib.Tactic.Group

/-!
# Algebra and topology of the existing Wilson gauge transformation
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

theorem gaugeTransform_mul {N : ℕ} {L : Fin 4 → ℕ} (g h : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransform (g * h) U = gaugeTransform g (gaugeTransform h U) := by
  funext e
  simp only [gaugeTransform, Pi.mul_apply]
  group

theorem continuous_gaugeTransform_joint {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (fun p : (Site4D L → SUN N) × GaugeConfig N L => gaugeTransform p.1 p.2) := by
  refine continuous_pi fun e => ?_
  exact (((continuous_apply e.1).comp continuous_fst).mul
    ((continuous_apply e).comp continuous_snd)).mul
    (((continuous_apply (shiftSite e.1 e.2)).comp continuous_fst).inv)

/-- A fixed site gauge acts continuously on the native link space. -/
theorem continuous_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) : Continuous (gaugeTransform g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

end TruthMines.Core.MeasureTheory.GaugeTheory

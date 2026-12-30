/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.MaxwellEnergyJensen
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.NonnegativeGaugeParameterIndependence

/-!
# Maxwell-action homogeneity

The scalar dilation identity is used by the periodic plaquette-fiber
variance lower bound.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open MeasureTheory Finset
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4→ℕ} [∀ μ, NeZero (L μ)]

theorem maxwellAction_dilate (r : ℝ) (A : NoncompactGaugeConfig L) :
    maxwellAction (r•A)=r^2*maxwellAction A := by
  unfold maxwellAction
  simp_rw [fieldStrength_smul,mul_pow,← Finset.mul_sum]
  ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

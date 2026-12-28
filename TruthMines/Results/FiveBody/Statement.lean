module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Statements for Almost-Everywhere Global Motion of Five Newtonian Bodies

Contains the headline claim with zero custom specification definitions:

* `Claim.almost_everywhere_global`
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.FiveBody

open MeasureTheory

/-- The five-body case of almost-sure global Newtonian motion (AIM 131).
The initial state is in the full 30-dimensional phase space. -/
def Claim.almost_everywhere_global : Prop :=
  ∀ (m : Fin 5 → ℝ), (∀ i, 0 < m i) →
    ∀ᵐ z : (Fin 5 → EuclideanSpace ℝ (Fin 3)) × (Fin 5 → EuclideanSpace ℝ (Fin 3)),
      ∃ q u : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3), (q 0, u 0) = z ∧
        ∀ t : ℝ, Function.Injective (q t) ∧ ∀ i,
          HasDerivAt (fun s => q s i) (u t i) t ∧
          HasDerivAt (fun s => u s i)
            (∑ j ∈ Finset.univ.erase i, (m j / ‖q t j - q t i‖ ^ 3) • (q t j - q t i)) t

end TruthMines.Results.FiveBody

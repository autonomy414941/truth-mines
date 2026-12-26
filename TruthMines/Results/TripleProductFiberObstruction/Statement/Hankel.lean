/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Operators

/-!
# The unitary generator on the principal-series auxiliary component

I indexes angular characters of the Mellin variable. Its two accompanying
circles parametrize the unramified part of the Mellin character and a
simultaneous auxiliary shift, respectively. Inversion acts on all three.

Taking all characters of the units (extended trivially over 19) uses a
countable I, since they factor through the finite unit quotients. Any
countable table of unitary base characters is allowed. For the usual
indexing the entry at i⁻¹ is the inverse of the entry at i.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory

abbrev Mellin (I : Type) := I × Circle × Circle

def spectralMeasure (I : Type) [MeasurableSpace I] : Measure (Mellin I) :=
  (Measure.count : Measure I).prod Measure.haar

def symbol {I : Type} (D : InducingData) (χ : I → BaseChar) (p : Label) (y : Mellin I) : ℂ :=
  hankelMultiplier D (twists p) (unramChar ground (p.2.2.1 * y.2.2))
    (unramChar ground (p.2.2.2 * y.2.2)) (χ y.1 * unramChar ground y.2.1)

/-- Existence in the proposed algebra of the full unitary operation,
including the pullback on labels and on the Mellin variable. In the
usual application μ is inversion-invariant Plancherel measure. -/
def HasHankel (D : InducingData) : Prop :=
  ∀ (I : Type) [Group I] [Countable I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (χ : I → BaseChar), (∀ i t, ‖((χ i).toHom t : ℂ)‖ = 1) →
    ∀ (μ : Measure Label), MeasurePreserving Inv.inv μ μ →
      let ν := spectralMeasure I
      ∃ T : Sections μ ν ≃ₗᵢ[ℂ] Sections μ ν,
        Generator D μ ν T.toLinearIsometry.toContinuousLinearMap ∧
        ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, T f p y = symbol D χ p y * f p⁻¹ y⁻¹

end TruthMines.Results.TripleProductFiberObstruction

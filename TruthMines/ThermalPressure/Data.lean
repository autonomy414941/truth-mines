module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Lehmann

/-!
# Local creation weights at finite temperature

For a transition from column `j` to row `i`, the transfer ratio is
`λᵢ / λⱼ`. Zero columns carry no thermal weight. We count all transitions
above a ratio threshold and charge the whole mass for the reverse insertion.
The operators need not be self-adjoint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H)

/-- Thermal weight carried by matrix entries above the given ratio threshold. -/
def band (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  ∑' ij : T.Index × T.Index, if r * T.value ij.1 ≤ T.value ij.2 then
    T.weight p 0 0 A ij else 0

/-- Reverse transition mass, with no restriction on the energy. -/
def reverseMass (p : ℕ) (A : H →L[ℂ] H) : ℝ :=
  (T.pair p 0 0 (star A)).re

/-- Readout of a local insertion. The positive part removes terms with no
imbalance. A nonzero value requires a nonnormal insertion. -/
def excess (p : ℕ) (r : ℝ) (A : H →L[ℂ] H) : ℝ :=
  max (Real.sqrt (band T p r A) - Real.sqrt (reverseMass T p A)) 0

theorem band_summable {p : ℕ} (hp : 0 < p) (r : ℝ) (A : H →L[ℂ] H) :
    Summable (fun ij : T.Index × T.Index => if r * T.value ij.1 ≤ T.value ij.2 then
      T.weight p 0 0 A ij else 0) := by
  refine Summable.of_nonneg_of_le (fun ij => ?_) (fun ij => ?_)
    (T.lehmann (p := p) (w := 0) (n := 0) (by simpa using hp) A).1.summable
  · split
    · exact T.weight_nonneg hp 0 0 A ij
    · exact le_rfl
  · split
    · exact le_rfl
    · exact T.weight_nonneg hp 0 0 A ij

end TruthMines.ThermalPressure

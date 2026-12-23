module
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.GaugeMeasure

/-!
# Borel structures for the rational p-adic gauge measure

These scoped instances give the valuation ring its Borel measurable space
for the rational p-adic normalization, using the existing Core field model.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open MeasureTheory
open TruthMines.Core.NumberTheory.Arith.Local (integers)

variable (p : ℕ) [Fact p.Prime]

local notation "O" => integers ℚ_[p]

scoped instance : MeasurableSpace O := borel O
scoped instance : BorelSpace O := ⟨rfl⟩


end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

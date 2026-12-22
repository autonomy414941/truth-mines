import CofiniteResidualConditionalScratch
import CasselsUnramifiedZeroViaPlacesScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCofiniteResidualScratch CasselsUnramifiedZeroScratch

set_option autoImplicit false
noncomputable section
namespace CasselsFullResidualSupportScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]
variable (W : WeierstrassCurve F) [W.IsElliptic] (m : ℕ)

/-- The actual fixed-level Cassels–Tate residual family has finite support
for every chosen global correction and compatible set of local Kummer lifts. -/
theorem finite_support_arithmetic_residual {n : ℕ} {hn : n ≠ 0}
    (d : ResidualInput F W m n) (lifts : ∀ v, ResidualLocal F W m hn d v) :
    {v | arithmeticResidual F W m d v (lifts v) ≠ 0}.Finite :=
  fixedLevel_residual_finite_support F W m
    (fun {_} [_] {i} e he => nativeAbsoluteUnit_zero_of_unramified F (i := i) e he)
    d lifts

#print axioms finite_support_arithmetic_residual

end CasselsFullResidualSupportScratch

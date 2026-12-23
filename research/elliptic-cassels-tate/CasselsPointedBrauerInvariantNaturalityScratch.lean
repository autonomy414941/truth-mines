import CasselsPointedBrauerTowerInflationScratch
import CasselsFiniteModelInvariantNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedBrauerInvariantNaturalityScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsPointedBrauerTowerScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsUnramifiedResidueLiftsScratch CasselsPAdicAbsoluteBrauerExistenceScratch
open CasselsAbsoluteH2ClosureModelScratch CasselsCanonicalPadicBrauerInvariantScratch
open CasselsRationalCircleTorsionScratch CasselsPadicRelativeModelInvariantScratch
open CasselsFiniteModelInvariantNaturalityScratch CasselsPackedPadicChartSplittingScratch
open CategoryTheory

variable {K L W : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField W]
variable [(GKrel K L).Normal] [(GKrel K W).Normal]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
variable (hKL : K ≤ L) (hKW : K ≤ W) (hLW : L ≤ W)

local notation "F" => localField K ι
local notation "L₀" => localField L ι
local notation "W₀" => localField W ι
local instance : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
local instance : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
  ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
local instance : Finite (res F) := Module.finite_of_finite (res ℚ_[p])

private def stageInv (h : K ≤ L) : modelH2 ι h →+ rationalModIntegers :=
  finiteModelInvariant p F L₀ (localField_monotone ι h) (pointed_isGalois ι h)

private theorem pointed_invariant_factor (x : ptH2 ι hKL) :
    pointedCompletionInvariant ι hKL x = stageInv ι hKL ((modelCohomIso ι hKL).hom x) := rfl

private theorem stageInflate_eq :
    ptModelInflation ι hKL hKW hLW =
      stageInflate (localField_monotone ι hKL) (localField_monotone ι hLW)
        (localField_monotone ι hKW) (pointed_isGalois ι hKL) := rfl

private theorem stageInv_inflation (x : modelH2 ι hKL) :
    stageInv ι hKW (ptModelInflation ι hKL hKW hLW x) = stageInv ι hKL x := by
  rw [stageInflate_eq]
  exact finiteModelInvariant_stageInflate F L₀ W₀ (localField_monotone ι hKL)
    (localField_monotone ι hKW) (localField_monotone ι hLW) (pointed_isGalois ι hKL)
    (pointed_isGalois ι hKW) x

/-- Normalized local invariants are unaffected by inflating a
representative to any larger actual finite Galois stage above
the same completion. -/
theorem pointed_invariant_inflation (x : ptH2 ι hKL) :
    pointedCompletionInvariant ι hKW (ptInflation ι hKL hKW hLW x) =
      pointedCompletionInvariant ι hKL x := by
  let jL := (modelCohomIso ι hKL).hom
  let jW := (modelCohomIso ι hKW).hom
  let I := ptModelInflation ι hKL hKW hLW
  let i := ptInflation ι hKL hKW hLW
  have hp : jW (i x) = I (jL x) :=
    congrArg (fun f => (ConcreteCategory.hom f) x) (ptInflation_commutes ι hKL hKW hLW)
  have hv : stageInv ι hKW (jW (i x)) = stageInv ι hKW (I (jL x)) :=
    congrArg (fun z : modelH2 ι hKW => stageInv ι hKW z) hp
  have hL := pointed_invariant_factor ι hKL x
  have hW := pointed_invariant_factor ι hKW (i x)
  exact hW.trans (hv.trans ((stageInv_inflation ι hKL hKW hLW (jL x)).trans hL.symm))

/-- The finite local invariant is unchanged whenever the actual upper
class has the prescribed lower class as its inflation. -/
theorem pointed_invariant_eq_of_compatible (x : ptH2 ι hKL) (y : ptH2 ι hKW)
    (h : y = ptInflation ι hKL hKW hLW x) :
    pointedCompletionInvariant ι hKW y = pointedCompletionInvariant ι hKL x := by
  subst y
  exact pointed_invariant_inflation ι hKL hKW hLW x

#print axioms pointed_invariant_eq_of_compatible

#print axioms pointed_invariant_inflation

end CasselsPointedBrauerInvariantNaturalityScratch

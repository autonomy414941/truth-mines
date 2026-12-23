import CasselsGlobalBrauerReciprocityScratch
import CasselsCompletionScalarInflationScratch
import CasselsGeometricLineFiniteSupportBaseScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateScalarChoiceInvarianceScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalBrauerReciprocityScratch CasselsRelativeLocalCharacterScratch
open CasselsCompletionScalarInflationScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsArchBrauerCanonicalEvaluationScratch CasselsArchBrauerPrincipalLocalizationScratch
open CasselsDirectFiniteBrauerInvariantScratch CasselsDirectPadicBrauerLocalizationScratch
open CasselsRelativeBrauerSemilinearScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsPadicRelativeModelInvariantScratch CasselsRationalCircleTorsionScratch
open CasselsGeometricLineFiniteSupportBaseScratch CasselsActualCompletionLineClassScratch
open CasselsWeierstrassCompletionTwistScratch CasselsWeierstrassRestrictedTwistScratch
open CasselsGeometricLocalResidualScratch
open WeierstrassCurve Affine CategoryTheory Rep groupCohomology MulAction Filter
open scoped BigOperators

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (hKL : K ≤ L) [(GKrel K L).Normal] (lift : ArchLift hKL)

def upperPlace (v : Place K) : Place L :=
  match v with
  | .fin v => Place.fin (finPlace L (pointAt v))
  | .inf v => Place.inf (lift v).val

private structure LocalEvaluationKit (X : ModuleCat ℤ) where
  Q : ModuleCat ℤ
  restrict : X ⟶ Q
  normalize : Q →+ rationalModIntegers

private abbrev globalScalar : ModuleCat ℤ :=
  letI := incAlg hKL
  relativeH2 K L

private def finiteKit (v : FinPlace K) : LocalEvaluationKit (globalScalar hKL) := by
  let aKL := incAlg hKL
  let gKL := galoisRel hKL
  let ι := pointAt v
  let F := localField K ι
  let E := localField L ι
  let aFE := iAlg ι hKL
  let cF : CharZero F := Local.charZero v.resPrime F
  let fp : Finite (res ℚ_[v.resPrime]) := Nat.finite_of_card_ne_zero
    ((card_res_qp v.resPrime).trans_ne v.resPrime.prop.ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[v.resPrime])
  exact ⟨relativeH2 F E,directPadicLocalization ι hKL,
    finiteModelInvariant v.resPrime F E (localField_monotone ι hKL) (pointed_isGalois ι hKL)⟩

private def infiniteKit (v : NumberField.InfinitePlace K) :
    LocalEvaluationKit (globalScalar hKL) := by
  let aKL := incAlg hKL
  let gKL := galoisRel hKL
  let w := Place.inf (lift v).val
  let z := Place.inf v
  let h := (lift v).prop
  let aBH := Place.mapAlgebra (inc hKL) h
  exact ⟨relativeH2 z.Completion w.Completion,
    relativeLocalizationAt w z h,(archRelativeInvariant h).toAdditive⟩

private def localKit : Place K → LocalEvaluationKit (globalScalar hKL)
  | .fin v => finiteKit hKL v
  | .inf v => infiniteKit hKL lift v

abbrev localScalarAt (v : Place K) : ModuleCat ℤ := (localKit hKL lift v).Q

abbrev normalizeLocal (v : Place K) : localScalarAt hKL lift v →+ rationalModIntegers :=
  (localKit hKL lift v).normalize

/-- The actual restriction of a global scalar class to the native
decomposition-group source used in the twisted line construction. -/
abbrev restrictGlobal (v : Place K) :
    globalScalar hKL ⟶ localScalarAt hKL lift v :=
  (localKit hKL lift v).restrict

/-- The model of the actual local class evaluates a global scalar
correction to its genuine Brauer invariant, at every place. -/
theorem normalize_restrictGlobal (v : Place K)
    (x : letI := incAlg hKL; relativeH2 K L) :
    normalizeLocal hKL lift v (restrictGlobal hKL lift v x) =
      scalarInvariantFamily hKL lift x v := by
  cases v <;> rfl

abbrev LocalScalars := ∀ v : Place K, localScalarAt hKL lift v

abbrev valueFamily (r : LocalScalars hKL lift) : Place K → rationalModIntegers :=
  fun v => normalizeLocal hKL lift v (r v)

/-- Changing the actual relative residue classes by the localization
of a global scalar class leaves their total value unchanged. This is
the scalar correction step of Cassels--Tate choice independence. -/
theorem sum_independent_of_global_correction
    (x : letI := incAlg hKL; relativeH2 K L) (r s : LocalScalars hKL lift)
    (hr : (Function.support (valueFamily hKL lift r)).Finite)
    (hs : ∀ v, s v = r v + restrictGlobal hKL lift v x) :
    (∑ᶠ v : Place K, valueFamily hKL lift s v) =
      ∑ᶠ v : Place K, valueFamily hKL lift r v := by
  have hloc : valueFamily hKL lift s = valueFamily hKL lift r + scalarInvariantFamily hKL lift x := by
    funext v
    change normalizeLocal hKL lift v (s v) =
      normalizeLocal hKL lift v (r v) + scalarInvariantFamily hKL lift x v
    rw [hs v,map_add,normalize_restrictGlobal]
  calc
    _ = ∑ᶠ v : Place K, (valueFamily hKL lift r v + scalarInvariantFamily hKL lift x v) :=
      congrArg (fun f : Place K → rationalModIntegers => ∑ᶠ v, f v) hloc
    _ = _ := (finsum_add_distrib hr (scalarInvariantFamily_finite_support hKL lift x)).trans
      (by rw [scalarInvariantFamily_sum_zero,add_zero])

#print axioms normalize_restrictGlobal
#print axioms sum_independent_of_global_correction

end CasselsTateScalarChoiceInvarianceScratch

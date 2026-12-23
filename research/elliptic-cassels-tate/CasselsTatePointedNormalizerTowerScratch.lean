import CasselsTateScalarTransportAtScratch
import CasselsTateArchimedeanInflationScratch
import CasselsTateCoherentArchLiftScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsPointedBrauerInvariantNaturalityScratch
import CasselsPointedNativeTowerBridgeScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTatePointedNormalizerTowerScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.Arith.Local
open CasselsTateNativeResidualFamilyScratch CasselsTateCoherentArchLiftScratch
open CasselsArchBrauerCanonicalEvaluationScratch CasselsRelativeLocalCharacterScratch
open CasselsTateArchimedeanInflationScratch CasselsTateScalarTransportAtScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsCompletionScalarInflationScratch
open CasselsPointedBrauerTowerScratch CasselsPointedBrauerInvariantNaturalityScratch
open CasselsPointedNativeTowerBridgeScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsRelativeBrauerSemilinearScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsGlobalBrauerReciprocityScratch
open CasselsRationalCircleTorsionScratch CasselsH2ActualGaloisTowerScratch CategoryTheory


variable {K C T : IntermediateField ℚ ℂ}
variable [NumberField K] [NumberField C] [NumberField T]
variable [(GKrel K C).Normal] [(GKrel K T).Normal]
variable (j : K ≤ C) (k : C ≤ T)

local notation "l" => (j.trans k)

set_option maxHeartbeats 300000 in
theorem pointedNormalizer_inflation {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    pullInvariant (nativeTowerInflationAt (K := K) (completionsOver ι k)) (pointedNormalizer l ι) =
      pointedNormalizer j ι := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  refine ptNativeInvariant_ofFactor (K := K) (C := C) (T := T) j k ι
    (pointedNormalizer j ι) (pointedNormalizer l ι) ?_ ?_
  · rfl
  · rfl

theorem pullInvariant_eq_apply {A B : ModuleCat ℤ} (f : A ⟶ B)
    (N : B →+ rationalModIntegers) (M : A →+ rationalModIntegers)
    (h : pullInvariant f N = M) (a : A) : N (f a) = M a :=
  congrArg (fun g : A →+ rationalModIntegers => g.toFun a) h

#print axioms pointedNormalizer_inflation

end CasselsTatePointedNormalizerTowerScratch

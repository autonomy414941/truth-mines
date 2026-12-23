import CasselsTateScalarTransportAtScratch
import CasselsTateArchimedeanInflationScratch
import CasselsTateCoherentArchLiftScratch
import CasselsTateNativeResidualFamilyScratch
import CasselsPointedBrauerInvariantNaturalityScratch
import CasselsPointedNativeTowerBridgeScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsArchChosenNormalizationScratch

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

section Arch

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]

theorem archRelativeInvariant_inflationAt {v : NumberField.InfinitePlace K}
    {w : NumberField.InfinitePlace C} (u : NumberField.InfinitePlace T)
    (hvu : (Place.inf u).comap (algebraMap K T) = Place.inf v)
    (hwu : (Place.inf u).comap (algebraMap C T) = Place.inf w)
    (hvw : (Place.inf w).comap (algebraMap K C) = Place.inf v) :
    letI := Place.mapAlgebra (algebraMap K C) hvw
    letI := Place.mapAlgebra (algebraMap C T) hwu
    letI := Place.mapAlgebra (algebraMap K T) hvu
    letI := placeCompletion_isScalarTowerAt (K := K) (C := C) (Place.inf u) (Place.inf v) (Place.inf w) hvu hwu hvw
    letI := Place.mapAlgebra_isGalois hvw
    ∀ x : relativeH2 (Place.inf v).Completion (Place.inf w).Completion,
      (archRelativeInvariant hvu).toAdditive
        (towerInflation (Place.inf v).Completion (Place.inf w).Completion (Place.inf u).Completion x) =
      (archRelativeInvariant hvw).toAdditive x := by
  have ev : u.comap (algebraMap K T) = v := Place.inf.inj hvu
  have ew : u.comap (algebraMap C T) = w := Place.inf.inj hwu
  subst v
  subst w
  exact archRelativeInvariant_tower_inflation (K := K) (C := C) u

end Arch

section Coefficient

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]

private theorem apply_module_square {A B C D : ModuleCat ℤ}
    (f : A ⟶ B) (g : B ⟶ D) (i : A ⟶ C) (j : C ⟶ D)
    (h : f ≫ g = i ≫ j) (x : A) : g (f x) = j (i x) :=
  congrArg (fun k : A ⟶ D => k x) h

private theorem nativeTowerTransportAt_apply {u : Place T} {v : Place K} {w : Place C}
    (hvu : u.comap (algebraMap K T) = v) (hwu : u.comap (algebraMap C T) = w)
    (hvw : w.comap (algebraMap K C) = v) (x : placeScalarSource (K := K) (w := w)) :
    letI := Place.mapAlgebra (algebraMap K C) hvw
    letI := Place.mapAlgebra (algebraMap C T) hwu
    letI := Place.mapAlgebra (algebraMap K T) hvu
    letI := placeCompletion_isScalarTowerAt (K := K) (C := C) u v w hvu hwu hvw
    letI := Place.mapAlgebra_isGalois hvw
    (completionScalarTransport hvu).hom (nativeTowerInflationAt (K := K) hwu x) =
      towerInflation v.Completion w.Completion u.Completion ((completionScalarTransport hvw).hom x) := by
  letI := Place.mapAlgebra (algebraMap K C) hvw
  letI := Place.mapAlgebra (algebraMap C T) hwu
  letI := Place.mapAlgebra (algebraMap K T) hvu
  letI := placeCompletion_isScalarTowerAt (K := K) (C := C) u v w hvu hwu hvw
  letI := Place.mapAlgebra_isGalois hvw
  exact apply_module_square (nativeTowerInflationAt (K := K) hwu) (completionScalarTransport hvu).hom
    (completionScalarTransport hvw).hom (towerInflation v.Completion w.Completion u.Completion)
    (nativeTowerTransportAt hvu hwu hvw) x

private theorem nativeArchNormalizedAt
    (v : NumberField.InfinitePlace K) (w : NumberField.InfinitePlace C) (u : NumberField.InfinitePlace T)
    (hvu : (Place.inf u).comap (algebraMap K T) = Place.inf v)
    (hwu : (Place.inf u).comap (algebraMap C T) = Place.inf w)
    (hvw : (Place.inf w).comap (algebraMap K C) = Place.inf v)
    (r : placeScalarSource (K := K) (w := Place.inf w)) :
    letI := Place.mapAlgebra (algebraMap K C) hvw
    letI := Place.mapAlgebra (algebraMap K T) hvu
    (archRelativeInvariant hvu).toAdditive
      ((completionScalarTransport hvu).hom (nativeTowerInflationAt (K := K) hwu r)) =
      (archRelativeInvariant hvw).toAdditive ((completionScalarTransport hvw).hom r) := by
  letI := Place.mapAlgebra (algebraMap K C) hvw
  letI := Place.mapAlgebra (algebraMap C T) hwu
  letI := Place.mapAlgebra (algebraMap K T) hvu
  letI := placeCompletion_isScalarTowerAt (K := K) (C := C)
    (Place.inf u) (Place.inf v) (Place.inf w) hvu hwu hvw
  letI := Place.mapAlgebra_isGalois hvw
  let q := nativeTowerInflationAt (K := K) hwu
  let a := (completionScalarTransport hvw).hom
  let b := (completionScalarTransport hvu).hom
  let I := towerInflation (Place.inf v).Completion (Place.inf w).Completion (Place.inf u).Completion
  have e : b (q r) = I (a r) := nativeTowerTransportAt_apply hvu hwu hvw r
  have h := congrArg (fun x : relativeH2 (Place.inf v).Completion (Place.inf u).Completion =>
    (archRelativeInvariant hvu).toAdditive x) e
  exact h.trans (archRelativeInvariant_inflationAt u hvu hwu hvw (a r))

end Coefficient

section Tower

variable {K C T : IntermediateField ℚ ℂ}
variable [NumberField K] [NumberField C] [NumberField T]
variable [(GKrel K C).Normal] [(GKrel K T).Normal]
variable (j : K ≤ C) (k : C ≤ T)

local notation "l" => (j.trans k)

private theorem pointedNormalizer_factor {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (r : letI := incAlg j; letI := galoisRel j; placeScalarSource (K := K) (w := pointedPlace ι C)) :
    letI := incAlg j
    letI := galoisRel j
    pointedNormalizer j ι r =
      pointedCompletionInvariant ι j ((completionScalarTransport (completionsOver ι j)).hom r) := rfl

private theorem infiniteNormalizer_factor (lift : ArchLift j) (v : NumberField.InfinitePlace K)
    (r : letI := incAlg j; letI := galoisRel j; placeScalarSource (K := K) (w := Place.inf (lift v).val)) :
    letI := incAlg j
    letI := galoisRel j
    infiniteNormalizer j lift v r =
      (archRelativeInvariant (lift v).prop).toAdditive
        ((completionScalarTransport (lift v).prop).hom r) := rfl

private theorem infiniteNormalizer_inflation_lift
    (lift : ArchLift j) (lift' : ArchLift l) (v : NumberField.InfinitePlace K)
    (hwu : (Place.inf (lift' v).val).comap (inc k) = Place.inf (lift v).val)
    (r : letI := incAlg j; letI := galoisRel j; placeScalarSource (K := K) (w := Place.inf (lift v).val)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    infiniteNormalizer l lift' v (nativeTowerInflationAt (K := K) hwu r) =
      infiniteNormalizer j lift v r := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  rw [infiniteNormalizer_factor l lift' v, infiniteNormalizer_factor j lift v]
  exact nativeArchNormalizedAt (K := K) (C := C) (T := T) v (lift v).val (lift' v).val
    (lift' v).prop hwu (lift v).prop r

theorem infiniteNormalizer_inflation (v : NumberField.InfinitePlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.inf v)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    infiniteNormalizer l (coherentArchLift l) v
      (nativeTowerInflationAt (K := K) (coherentArchLift_comap j k v) r) =
      infiniteNormalizer j (coherentArchLift j) v r :=
  infiniteNormalizer_inflation_lift j k (coherentArchLift j) (coherentArchLift l) v
    (coherentArchLift_comap j k v) r


theorem normalizeNative_arch_coherent (v : NumberField.InfinitePlace K)
    (r : NativeScalarAt j (coherentArchLift j) (Place.inf v)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    normalizeNative l (coherentArchLift l) (Place.inf v)
      (nativeTowerInflationAt (K := K) (coherentArchLift_comap j k v) r) =
      normalizeNative j (coherentArchLift j) (Place.inf v) r := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  exact infiniteNormalizer_inflation (K := K) (C := C) (T := T) j k v r

#print axioms normalizeNative_arch_coherent

end Tower
end CasselsArchChosenNormalizationScratch

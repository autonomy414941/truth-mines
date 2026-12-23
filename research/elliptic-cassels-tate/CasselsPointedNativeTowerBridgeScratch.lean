import CasselsPointedBrauerInvariantNaturalityScratch
import CasselsTateScalarTransportAtScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsPointedNativeTowerBridgeScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerSemilinearScratch CasselsPointedBrauerTowerScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsPointedBrauerInvariantNaturalityScratch
open CasselsTateScalarTransportAtScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsCompletionScalarInflationScratch
open CasselsH2ActualGaloisTowerScratch CasselsRationalCircleTorsionScratch CategoryTheory

variable {K C T : IntermediateField ℚ ℂ} [NumberField K] [NumberField C] [NumberField T]
variable [(GKrel K C).Normal] [(GKrel K T).Normal]
variable (j : K ≤ C) (k : C ≤ T)
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "l" => (j.trans k)
local notation "V" => (pointedPlace ι K)
local notation "W" => (pointedPlace ι C)
local notation "U" => (pointedPlace ι T)

theorem ptNativeInflate_def :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
    let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
    let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
    letI := Place.mapAlgebra (algebraMap K C) h₁
    letI := Place.mapAlgebra (algebraMap C T) h₂
    letI := Place.mapAlgebra (algebraMap K T) h₃
    letI := placeCompletion_isScalarTowerAt (K := K) (C := C) U V W h₃ h₂ h₁
    letI := Place.mapAlgebra_isGalois h₁
    ptInflation ι j l k = towerInflation (Place.Completion V) (Place.Completion W) (Place.Completion U) := rfl

theorem ptNativeTransport :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
    let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
    let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
    nativeTowerInflationAt (K := K) h₂ ≫ (completionScalarTransport h₃).hom =
      (completionScalarTransport h₁).hom ≫ ptInflation ι j l k := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
  let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
  let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
  letI := Place.mapAlgebra (algebraMap K C) h₁
  letI := Place.mapAlgebra (algebraMap C T) h₂
  letI := Place.mapAlgebra (algebraMap K T) h₃
  letI := placeCompletion_isScalarTowerAt (K := K) (C := C) U V W h₃ h₂ h₁
  letI := Place.mapAlgebra_isGalois h₁
  have h :
      nativeTowerInflationAt (K := K) h₂ ≫ (completionScalarTransport h₃).hom =
        (completionScalarTransport h₁).hom ≫ towerInflation (Place.Completion V) (Place.Completion W) (Place.Completion U) :=
    nativeTowerTransportAt (K := K) (C := C) (T := T) h₃ h₂ h₁
  have e := ptNativeInflate_def (K := K) (C := C) (T := T) j k ι
  exact h.trans (congrArg (fun t : ptH2 ι j ⟶ ptH2 ι l => (completionScalarTransport h₁).hom ≫ t) e.symm)

theorem ptNativeTransport_apply
    (r : letI := incAlg j; letI := galoisRel j; placeScalarSource (K := K) (w := W)) :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
    let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
    let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
    (completionScalarTransport h₃).hom (nativeTowerInflationAt (K := K) h₂ r) =
      ptInflation ι j l k ((completionScalarTransport h₁).hom r) := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  exact congrArg (fun m : placeScalarSource (K := K) (w := W) ⟶ ptH2 ι l => m r)
    (ptNativeTransport j k ι)

def pullInvariant {A B : ModuleCat ℤ} (f : A ⟶ B)
    (N : B →+ rationalModIntegers) : A →+ rationalModIntegers :=
  N.comp f.hom.toAddMonoidHom

set_option diagnostics true in
set_option maxHeartbeats 340000 in
theorem ptNativeInvariantTransport :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
    let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
    let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
    let A := placeScalarSource (K := K) (w := W)
    let B := ptH2 ι j
    let D := ptH2 ι l
    let a : A ⟶ B := (completionScalarTransport h₁).hom
    let b : A ⟶ D := nativeTowerInflationAt (K := K) h₂ ≫ (completionScalarTransport h₃).hom
    let N : D →+ rationalModIntegers := pointedCompletionInvariant ι l
    let M : B →+ rationalModIntegers := pointedCompletionInvariant ι j
    pullInvariant b N = pullInvariant a M := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro h₁ h₂ h₃ A B D a b N M
  let I : B ⟶ D := ptInflation ι j l k
  have hs : b = a ≫ I := ptNativeTransport (K := K) (C := C) (T := T) j k ι
  have hi : pullInvariant I N = M := by
    apply AddMonoidHom.ext
    intro z
    exact pointed_invariant_inflation ι j l k z
  have hs' : pullInvariant b N = pullInvariant (a ≫ I) N := congrArg (fun f : A ⟶ D => pullInvariant f N) hs
  exact hs'.trans (congrArg (fun m : B →+ rationalModIntegers => pullInvariant a m) hi)

set_option maxHeartbeats 310000 in
/-- Transport any two additive normalizers factoring through the true
lower and upper completion invariants. -/
theorem ptNativeInvariant_ofFactor :
    letI := incAlg j
    letI := incAlg k
    letI := incAlg l
    letI := tower_inc j k
    letI := galoisRel j
    letI := galoisRel l
    letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
    let h₁ : Place.comap (algebraMap K C) W = V := completionsOver ι j
    let h₂ : Place.comap (algebraMap C T) U = W := completionsOver ι k
    let h₃ : Place.comap (algebraMap K T) U = V := completionsOver ι l
    let A := placeScalarSource (K := K) (w := W)
    let X := placeScalarSource (K := K) (w := U)
    let B := ptH2 ι j
    let D := ptH2 ι l
    let q : A ⟶ X := nativeTowerInflationAt (K := K) h₂
    let a : A ⟶ B := (completionScalarTransport h₁).hom
    let b : X ⟶ D := (completionScalarTransport h₃).hom
    let N : D →+ rationalModIntegers := pointedCompletionInvariant ι l
    let M : B →+ rationalModIntegers := pointedCompletionInvariant ι j
    ∀ (low : A →+ rationalModIntegers) (up : X →+ rationalModIntegers),
      low = pullInvariant a M → up = pullInvariant b N → pullInvariant q up = low := by
  letI := incAlg j
  letI := incAlg k
  letI := incAlg l
  letI := tower_inc j k
  letI := galoisRel j
  letI := galoisRel l
  letI : IsGalois C T := IsGalois.tower_top_of_isGalois K C T
  intro h₁ h₂ h₃ A X B D q a b N M low up hlo hup
  let I : B ⟶ D := ptInflation ι j l k
  let Q : A ⟶ D := q ≫ b
  have hq : Q = a ≫ I := ptNativeTransport (K := K) (C := C) (T := T) j k ι
  have hi : pullInvariant I N = M :=
    AddMonoidHom.ext fun z => pointed_invariant_inflation ι j l k z
  have e₁ : pullInvariant q up = pullInvariant Q N :=
    congrArg (fun n : X →+ rationalModIntegers => pullInvariant q n) hup
  have e₂ : pullInvariant Q N = pullInvariant (a ≫ I) N :=
    congrArg (fun f : A ⟶ D => pullInvariant f N) hq
  have e₃ : pullInvariant (a ≫ I) N = pullInvariant a M :=
    congrArg (fun n : B →+ rationalModIntegers => pullInvariant a n) hi
  exact e₁.trans (e₂.trans (e₃.trans hlo.symm))

#print axioms ptNativeInvariant_ofFactor

#print axioms ptNativeInvariantTransport

#print axioms ptNativeTransport_apply

#print axioms ptNativeInflate_def
#print axioms ptNativeTransport

end CasselsPointedNativeTowerBridgeScratch

import CasselsArchBrauerInvariantComparisonScratch
import CasselsBrauerCompletionBaseChangeScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateArchimedeanInflationScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsArchBrauerInvariantComparisonScratch CasselsArchBrauerCanonicalEvaluationScratch
open CasselsRelativeLocalCharacterScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsH2ActualGaloisTowerScratch CategoryTheory

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]

/-- Inflation preserves the genuine archimedean Brauer invariant for
an arbitrary local relative class, not just a localized global one. -/
theorem archRelativeInvariant_tower_inflation (u : NumberField.InfinitePlace T) :
    let P := Place.inf u
    let V := topPlaceOverBase (K := K) P
    let U := topPlaceOverMiddle (C := C) P
    let h : U.comap (algebraMap K C) = V := placeCompletion_comap (K := K) (C := C) P
    letI := Place.mapAlgebra (algebraMap K C) h
    letI := Place.mapAlgebra (algebraMap C T) (w := P) (v := U) rfl
    letI := Place.mapAlgebra (algebraMap K T) (w := P) (v := V) rfl
    letI : IsScalarTower V.Completion U.Completion P.Completion :=
      placeCompletion_isScalarTower (K := K) (C := C) P
    letI := Place.mapAlgebra_isGalois h
    ∀ z : relativeH2 V.Completion U.Completion,
      archRelativeInvariant rfl (Multiplicative.ofAdd
        (towerInflation V.Completion U.Completion P.Completion z)) =
      archRelativeInvariant h (Multiplicative.ofAdd z) := by
  let P := Place.inf u
  let V := topPlaceOverBase (K := K) P
  let U := topPlaceOverMiddle (C := C) P
  have h : U.comap (algebraMap K C) = V := placeCompletion_comap (K := K) (C := C) P
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra (algebraMap C T) (w := P) (v := U) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := P) (v := V) rfl
  letI : IsScalarTower V.Completion U.Completion P.Completion :=
    placeCompletion_isScalarTower (K := K) (C := C) P
  letI := Place.mapAlgebra_isGalois h
  letI : IsGalois V.Completion P.Completion :=
    Place.mapAlgebra_isGalois (K := K) (L := T) (w := P) (v := V) rfl
  letI : IsGalois U.Completion P.Completion :=
    Place.mapAlgebra_isGalois (K := C) (L := T) (w := P) (v := U) rfl
  letI : FiniteDimensional V.Completion P.Completion :=
    Place.mapAlgebra_finite (algebraMap K T) (w := P) (v := V) rfl
  letI : FiniteDimensional U.Completion P.Completion :=
    Place.mapAlgebra_finite (algebraMap C T) (w := P) (v := U) rfl
  letI : FiniteDimensional V.Completion U.Completion :=
    Place.mapAlgebra_finite (algebraMap K C) h
  dsimp only
  intro z
  let I := towerInflation V.Completion U.Completion P.Completion
  let Z := I z
  have hI : Function.Injective I := (actual_tower_H2_inflation_restriction
    V.Completion U.Completion P.Completion).1
  have hz : Multiplicative.ofAdd Z = 1 ↔ Multiplicative.ofAdd z = 1 := by
    change I z = 0 ↔ z = 0
    have h0 : I (0 : relativeH2 V.Completion U.Completion) = 0 := I.hom.map_zero
    exact ⟨fun hh => hI (hh.trans h0.symm),fun hh => (congrArg I hh).trans h0⟩
  exact archRelativeInvariant_eq_of_same_vanishing
    (v := u.comap (algebraMap K T)) (w := u) (u := u.comap (algebraMap C T))
    rfl h (Multiplicative.ofAdd Z) (Multiplicative.ofAdd z) hz

#print axioms archRelativeInvariant_tower_inflation

end CasselsTateArchimedeanInflationScratch

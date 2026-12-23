import CasselsBrauerCompletionBaseChangeScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerLocalizationCompositeScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsBrauerCompletionBaseChangeScratch CasselsRelativeBrauerDetectionScratch
open CasselsRelativeLocalCharacterScratch CasselsH2ActualGaloisTowerScratch
open CategoryTheory

section At

variable {K W : Type} [Field K] [NumberField K] [Field W] [NumberField W]
variable [Algebra K W] [IsGalois K W]

/-- A literal comap and an equal base place have the same vanishing
criterion for the true relative localization. -/
theorem relativeLocalizationAt_eq_zero_iff (w : Place W) (v : Place K)
    (h : w.comap (algebraMap K W) = v) (x : relativeH2 K W) :
    relativeLocalizationAt w v h x = 0 ↔ relativeBrauerLocalization (K := K) w x = 0 := by
  subst v
  rw [relativeLocalizationAt_self]

end At

section Square

variable {K L C W : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable [Field C] [NumberField C] [Field W] [NumberField W]
variable [Algebra K L] [Algebra K C] [Algebra K W] [Algebra L W] [Algebra C W]
variable [IsScalarTower K L W] [IsScalarTower K C W]
variable [IsGalois K L] [IsGalois K C] [IsGalois K W] [IsGalois L W] [IsGalois C W]

variable (b : Place K) (a : Place L) (c : Place C) (u : Place W)
variable (hBa : a.comap (algebraMap K L) = b) (hBc : c.comap (algebraMap K C) = b)
variable (hBu : u.comap (algebraMap K W) = b)
variable (hAu : u.comap (algebraMap L W) = a) (hCu : u.comap (algebraMap C W) = c)

set_option maxHeartbeats 100000 in
/-- Actual localization of inflation from one subfield followed by
restriction to another is the same composite over the corresponding
completed fields. -/
theorem relativeLocalization_inflate_restrict :
    letI := Place.mapAlgebra (algebraMap K L) hBa
    letI := Place.mapAlgebra (algebraMap K C) hBc
    letI := Place.mapAlgebra (algebraMap K W) hBu
    letI := Place.mapAlgebra (algebraMap L W) hAu
    letI := Place.mapAlgebra (algebraMap C W) hCu
    letI := placeCompletion_isScalarTowerAt u b a hBu hAu hBa
    letI := placeCompletion_isScalarTowerAt u b c hBu hCu hBc
    letI := Place.mapAlgebra_isGalois hBa
    towerInflation K L W ≫ towerRestriction K C W ≫ relativeLocalizationAt u c hCu =
      relativeLocalizationAt a b hBa ≫ towerInflation b.Completion a.Completion u.Completion ≫
        towerRestriction b.Completion c.Completion u.Completion := by
  let := Place.mapAlgebra (algebraMap K L) hBa
  let := Place.mapAlgebra (algebraMap K C) hBc
  let := Place.mapAlgebra (algebraMap K W) hBu
  let := Place.mapAlgebra (algebraMap L W) hAu
  let := Place.mapAlgebra (algebraMap C W) hCu
  let := placeCompletion_isScalarTowerAt u b a hBu hAu hBa
  let := placeCompletion_isScalarTowerAt u b c hBu hCu hBc
  let := Place.mapAlgebra_isGalois hBa
  let i := towerInflation K L W
  let r := towerRestriction K C W
  let a₀ := relativeLocalizationAt a b hBa
  let c₀ := relativeLocalizationAt u c hCu
  let u₀ := relativeLocalizationAt u b hBu
  let I := towerInflation b.Completion a.Completion u.Completion
  let R := towerRestriction b.Completion c.Completion u.Completion
  have hr : r ≫ c₀ = u₀ ≫ R := relativeLocalizationAt_towerRestriction u b c hBu hCu hBc
  have hi : i ≫ u₀ = a₀ ≫ I := relativeLocalizationAt_towerInflation u b a hBu hAu hBa
  change i ≫ r ≫ c₀ = a₀ ≫ I ≫ R
  rw [hr,← Category.assoc,hi,Category.assoc]

end Square

#print axioms relativeLocalization_inflate_restrict

end CasselsBrauerLocalizationCompositeScratch

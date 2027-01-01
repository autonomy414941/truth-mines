/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SurfaceFlagIdentity

/-! # The row indexed by one closed point of the normal surface -/
@[expose] public noncomputable section
open IsLocalRing
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {B : Type u} [CommRing B]

/-- Prime ideals of the actual local ring are precisely the primes below the center. -/
def centerPoints (P : MaximalSpectrum B) :
    PrimeSpectrum (Localization.AtPrime P.asIdeal) ≃ {q : PrimeSpectrum B // q.asIdeal ≤ P.asIdeal} :=
  (IsLocalization.primeSpectrumOrderIso P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)).toEquiv.trans
    { toFun := fun q ↦ ⟨q.1, fun b hb ↦ by by_contra H; exact Set.disjoint_left.mp q.2 H hb⟩
      invFun := fun q ↦ ⟨q.1, Set.disjoint_left.mpr fun _ hb hq ↦ hb (q.2 hq)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

variable [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
variable {F : Type v} [Field F] [Algebra B F] [IsFractionRing B F]

/-- Native signed second boundary on one localized normal surface. In
lower dimension there is no chain of two strict prime specializations. -/
def atCenter (P : MaximalSpectrum B) (r : PrimeSpectrum (Localization.AtPrime P.asIdeal))
    (x y : Fˣ) : ℤ := by
  let S := Localization.AtPrime P.asIdeal
  let p : PrimeSpectrum B := ⟨P.asIdeal,inferInstance⟩
  letI : Algebra S F := DivisorTame.fieldAlgebra (F := F) p
  letI : IsFractionRing S F := DivisorTame.tameFraction (F := F) p
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  letI : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
  exact if hd : ringKrullDim S = 2 then DivisorTame.flagTerm r hd x y else 0

theorem atCenter_total (P : MaximalSpectrum B) (x y : Fˣ) :
    ∑ᶠ r : PrimeSpectrum (Localization.AtPrime P.asIdeal), atCenter P r x y = 0 := by
  let S := Localization.AtPrime P.asIdeal
  let p : PrimeSpectrum B := ⟨P.asIdeal,inferInstance⟩
  letI : Algebra S F := DivisorTame.fieldAlgebra (F := F) p
  letI : IsFractionRing S F := DivisorTame.tameFraction (F := F) p
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing P.asIdeal.primeCompl _ inferInstance
  letI : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization _ _ P.asIdeal.primeCompl_le_nonZeroDivisors
  by_cases hd : ringKrullDim (Localization.AtPrime P.asIdeal) = 2
  · simpa only [atCenter, dif_pos hd] using DivisorTame.finsum_tame_orders_eq_zero hd x y
  · simp only [atCenter, dif_neg hd, finsum_zero]

/-- Express a closed-point row on all prime divisors of the unlocalized ring,
extending it by zero off the prime flags through that closed point. -/
def row (P : MaximalSpectrum B) (q : PrimeSpectrum B) (x y : Fˣ) : ℤ :=
  if h : q.asIdeal ≤ P.asIdeal then atCenter P ((centerPoints P).symm ⟨q,h⟩) x y else 0

theorem row_total (P : MaximalSpectrum B) (x y : Fˣ) : ∑ᶠ q, row P q x y = 0 := by
  let e := centerPoints P
  have h : ∑ᶠ q : {q : PrimeSpectrum B // q.asIdeal ≤ P.asIdeal}, row P q.1 x y =
      ∑ᶠ r, atCenter P r x y := by
    rw [← finsum_comp_equiv e.symm (f := fun r ↦ atCenter P r x y)]
    apply finsum_congr
    intro q
    exact dif_pos q.2
  rw [finsum_subtype_eq_finsum_cond (f := fun q ↦ row P q x y)] at h
  have eq (q : PrimeSpectrum B) : (∑ᶠ (_ : q.asIdeal ≤ P.asIdeal), row P q x y) = row P q x y := by
    by_cases hh : q.asIdeal ≤ P.asIdeal <;> simp [hh, row]
  simp only [eq, atCenter_total] at h
  exact h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

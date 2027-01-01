/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.SignedMeromorphicIntersection
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # Two successive orders along a flag on an integral local surface
The first order is the length-valued order in the local ring at the divisor.
The second applies the length order of the integral quotient to the actual
residue of the second meromorphic function. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory IsLocalRing Module WithZero Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u v
variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev divisorialLocalRing (p : PrimeSpectrum R) :=
  Localization.subalgebra.ofField K p.asIdeal.primeCompl p.asIdeal.primeCompl_le_nonZeroDivisors

def divisorialResidueMap (p : PrimeSpectrum R) : divisorialLocalRing (K := K) p →+* p.asIdeal.ResidueField :=
  IsLocalization.lift (M := p.asIdeal.primeCompl) (g := algebraMap R p.asIdeal.ResidueField)
    (fun a ↦ isUnit_iff_ne_zero.mpr (fun h ↦ a.prop (Ideal.algebraMap_residueField_eq_zero.mp h)))

/-- Residue of a meromorphic unit in the actual residue field of the divisor. -/
def divisorialResidue (p : PrimeSpectrum R) (x : K) (hx : isLocalFractionUnit p x) :
    p.asIdeal.ResidueFieldˣ := Units.map (divisorialResidueMap p).toMonoidHom hx.choose

theorem divisorialResidue_of_fraction (p : PrimeSpectrum R) {a b : R}
    (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal) :
    (divisorialResidue p (algebraMap R K a / algebraMap R K b)
       (localFractionUnit_of_presentation p a b ha hb)).val =
      algebraMap R p.asIdeal.ResidueField a / algebraMap R p.asIdeal.ResidueField b := by
  let B := divisorialLocalRing (K := K) p
  let hx := localFractionUnit_of_presentation (K := K) p a b ha hb
  let z : Bˣ := hx.choose
  have hb₀ : b ≠ 0 := fun h ↦ hb (h ▸ p.asIdeal.zero_mem)
  have hbK := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb₀
  have he : z.val * algebraMap R B b = algebraMap R B a := by
    apply Subtype.ext
    change (z.val : K) * algebraMap R K b = algebraMap R K a
    rw [show (z.val : K) = _ from hx.choose_spec,div_mul_cancel₀ _ hbK]
  have hβ : algebraMap R p.asIdeal.ResidueField b ≠ 0 := fun h ↦ hb (Ideal.algebraMap_residueField_eq_zero.mp h)
  apply (eq_div_iff hβ).mpr
  change divisorialResidueMap p z.val * _ = _
  have hmap (r : R) : divisorialResidueMap p (algebraMap R B r) = algebraMap R p.asIdeal.ResidueField r :=
    IsLocalization.lift_eq _ _
  rw [← hmap,← hmap,← map_mul,he]

/-- On a nonzero regular element of a one-dimensional Noetherian domain,
the fraction order is the length of its principal quotient. -/
theorem log_ordFrac_regular {A : Type*} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    [Ring.KrullDimLE 1 A] {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (a : A) (ha : a ≠ 0) :
    WithZero.log (Ring.ordFrac A (algebraMap A F a)) = ((Ring.ord A a).toNat : ℤ) := by
  have h := Ring.ordMonoidWithZeroHom_eq_coe A (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
    (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha))).symm
  rw [Ring.ordFrac_eq_ord A ha,h]
  rfl

theorem divisorialLocalRing_krullDimLE (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1) :
    Ring.KrullDimLE 1 (divisorialLocalRing (K := K) p) := Ring.krullDimLE_iff.mpr (by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (divisorialLocalRing (K := K) p),hp]; rfl)

/-- Order of a nonzero fraction in the actual height-one localized domain. -/
def heightOneFractionOrder (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1) (x : K) : ℤ := by
  let B := divisorialLocalRing (K := K) p
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing p.asIdeal.primeCompl B inferInstance
  let := IsLocalization.AtPrime.isLocalRing B p.asIdeal
  have := divisorialLocalRing_krullDimLE (K := K) p hp
  exact WithZero.log (Ring.ordFrac B x)

theorem heightOneFractionOrder_of_fraction (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    heightOneFractionOrder p hp (algebraMap R K a / algebraMap R K b) =
      ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a)).toNat : ℤ) -
        ((Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ b)).toNat : ℤ) := by
  let B := divisorialLocalRing (K := K) p
  let A := Localization.AtPrime p.asIdeal
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing p.asIdeal.primeCompl B inferInstance
  let := IsLocalization.AtPrime.isLocalRing B p.asIdeal
  have := divisorialLocalRing_krullDimLE (K := K) p hp
  let e : B ≃ₐ[R] A := IsLocalization.algEquiv p.asIdeal.primeCompl B A
  have he (r : R) : Ring.ord B (algebraMap R B r) = Ring.ord A (algebraMap R A r) := by
    rw [← e.commutes r]
    exact (order_ringEquiv e.toRingEquiv _).symm
  have hu (r : R) (hr : r ≠ 0) :
      WithZero.log (Ring.ordFrac B (algebraMap R K r)) = ((Ring.ord A (algebraMap R A r)).toNat : ℤ) := by
    rw [← he]
    apply log_ordFrac_regular (F := K) (algebraMap R B r)
    exact fun h ↦ hr (IsFractionRing.injective R K (by simpa using congrArg Subtype.val h))
  have hn (r : R) (hr : r ≠ 0) : Ring.ordFrac B (algebraMap R K r) ≠ 0 :=
    (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr)
  change WithZero.log (Ring.ordFrac B (algebraMap R K a / algebraMap R K b)) = _
  rw [map_div₀,WithZero.log_div (hn a ha) (hn b hb),hu a ha,hu b hb]

section Second
variable [IsLocalRing R]

theorem surfacePrimeQuotient_krullDimLE (hd : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) : Ring.KrullDimLE 1 (R ⧸ p.asIdeal) := by
  obtain ⟨a,ha,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one hp)
  let I : Ideal R := Ideal.span {a}
  have hI : I ≤ p.asIdeal := p.asIdeal.span_singleton_le_iff_mem.mpr ha
  let hquot := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hI) (Ideal.Quotient.factor_surjective hI)
  exact Ring.krullDimLE_iff.mpr (hquot.trans (principalQuotient_dimension_one hd h₀
    (IsLocalRing.le_maximalIdeal p.isPrime.ne_top ha)).le)

/-- Order on the integral prime divisor of the true residue of a rational
function which is a unit at its generic point. -/
def residueFractionOrder (hd : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) (x : K) (hx : isLocalFractionUnit p x) : ℤ := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  exact WithZero.log (Ring.ordFrac (R ⧸ p.asIdeal) (divisorialResidue p x hx).val)

theorem residueFractionOrder_of_fraction (hd : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) {a b : R} (ha : a ∉ p.asIdeal) (hb : b ∉ p.asIdeal) :
    residueFractionOrder hd p hp (algebraMap R K a/algebraMap R K b)
        (localFractionUnit_of_presentation p a b ha hb) =
      ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk _ a)).toNat : ℤ) -
        ((Ring.ord (R ⧸ p.asIdeal) (Ideal.Quotient.mk _ b)).toNat : ℤ) := by
  have := surfacePrimeQuotient_krullDimLE hd p hp
  let A := R ⧸ p.asIdeal
  let F := p.asIdeal.ResidueField
  have hlocal : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective
  have he (r : R) (hr : r ∉ p.asIdeal) :
      WithZero.log (Ring.ordFrac A (algebraMap R F r)) = ((Ring.ord A (Ideal.Quotient.mk p.asIdeal r)).toNat : ℤ) := by
    let v := Ideal.Quotient.mk p.asIdeal r
    have hv : v ≠ 0 := fun hz ↦ hr (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hmap : algebraMap R F r = algebraMap A F v := IsScalarTower.algebraMap_apply R A F r
    rw [hmap]
    exact log_ordFrac_regular (A := A) (F := F) v hv
  have hn (r : R) (hr : r ∉ p.asIdeal) : Ring.ordFrac A (algebraMap R F r) ≠ 0 :=
    (map_ne_zero _).mpr (fun h ↦ hr (Ideal.algebraMap_residueField_eq_zero.mp h))
  change WithZero.log (Ring.ordFrac A (divisorialResidue p (algebraMap R K a / algebraMap R K b)
    (localFractionUnit_of_presentation p a b ha hb)).val) = _
  rw [divisorialResidue_of_fraction p ha hb,map_div₀,WithZero.log_div (hn a ha) (hn b hb),he a ha,he b hb]

/-- Contribution of a height-one divisor to a meromorphic intersection at
the closed point. A first equation which is a local unit contributes zero;
the unused residue at a pole of the second is never evaluated. -/
def meromorphicFlagOrder (hd : ringKrullDim R = 2) (p : PrimeSpectrum R) (x y : K) : ℤ :=
  if hp : p.asIdeal.height = 1 then
    if hy : isLocalFractionUnit p y then heightOneFractionOrder p hp x * residueFractionOrder hd p hp y hy else 0
  else 0

private theorem order_zero_if_avoids (p : PrimeSpectrum R) {a : R} (h : a ∉ p.asIdeal) :
    Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ a) = 0 := by
  exact length_quotient_unit_zero _ ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p.asIdeal)
    p.asIdeal a).mpr h)

theorem meromorphicFlagOrder_of_fraction (hd : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (hp : p.asIdeal.height = 1) {a b c d : R} (ha : a ≠ 0) (hb : b ≠ 0)
    (hproper : a ∈ p.asIdeal ∨ b ∈ p.asIdeal → c ∉ p.asIdeal ∧ d ∉ p.asIdeal) :
    meromorphicFlagOrder hd p (algebraMap R K a/algebraMap R K b) (algebraMap R K c/algebraMap R K d) =
      signedMeromorphicBranchTerm p a b c d := by
  unfold meromorphicFlagOrder signedMeromorphicBranchTerm
  rw [dite_eq_left hp]
  by_cases h : c ∉ p.asIdeal ∧ d ∉ p.asIdeal
  · rw [dite_eq_left (localFractionUnit_of_presentation p c d h.1 h.2),
      residueFractionOrder_of_fraction hd p hp h.1 h.2,heightOneFractionOrder_of_fraction p hp ha hb]
  · have ha' : a ∉ p.asIdeal := fun h' ↦ h (hproper (Or.inl h'))
    have hb' : b ∉ p.asIdeal := fun h' ↦ h (hproper (Or.inr h'))
    split <;> simp only [heightOneFractionOrder_of_fraction p hp ha hb,order_zero_if_avoids p ha',
      order_zero_if_avoids p hb',ENat.toNat_zero,Nat.cast_zero,sub_self,zero_mul]

theorem meromorphicFlagOrder_zero_of_first_unit (hd : ringKrullDim R = 2) (p : PrimeSpectrum R)
    (x y : K) (hx : x ≠ 0) (hu : isLocalFractionUnit p x) : meromorphicFlagOrder hd p x y = 0 := by
  obtain ⟨a,b,ha,hb,hab,hp⟩ := avoid_primes_fraction x hx {p} (Set.finite_singleton p) (by simpa)
  obtain ⟨ha',hb'⟩ := hp p (by simp)
  unfold meromorphicFlagOrder
  split <;> rename_i hp'
  · split
    · rw [← hab,heightOneFractionOrder_of_fraction p hp' ha hb,order_zero_if_avoids p ha',
        order_zero_if_avoids p hb']; simp
    · rfl
  · rfl

private theorem meromorphicFlagOrder_finsum_eq_of_avoids (hd : ringKrullDim R = 2) (x y : K)
    (hx : x ≠ 0) (S : Finset (PrimeSpectrum R))
    (hu : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 → p ∉ S → isLocalFractionUnit p x) :
    ∑ᶠ p, meromorphicFlagOrder hd p x y = ∑ p ∈ S, meromorphicFlagOrder hd p x y := by
  apply finsum_eq_sum_of_support_subset
  intro p hn
  by_contra hp
  by_cases hc : p.asIdeal.height = 1
  · exact hn (meromorphicFlagOrder_zero_of_first_unit hd p x y hx (hu p hc hp))
  · exact hn (by simp [meromorphicFlagOrder,hc])

/-- Reciprocity for two arbitrary nonzero meromorphic equations on a local
integral surface whose *actual nonunit loci* have no common height-one point.
There are no chosen presentations, multiplicity-one assumptions, finite lists,
or regularity hypotheses in the statement. -/
theorem properMeromorphicFlagReciprocity (hd : ringKrullDim R = 2) (x y : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
      isLocalFractionUnit p x ∨ isLocalFractionUnit p y) :
    ∑ᶠ p, meromorphicFlagOrder hd p x y = ∑ᶠ p, meromorphicFlagOrder hd p y x := by
  classical
  obtain ⟨a,b,c,d,ha,hb,hc,hd',hx',hy',hproper⟩ := properFractionPairPresentation x y hx hy h
  let V (a : R) := {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ a ∈ p.asIdeal}
  let P := ((V a ∪ V b) ∪ V c) ∪ V d
  have hP : P.Finite := (((finite_heightOne_through_equation ha).union
    (finite_heightOne_through_equation hb)).union (finite_heightOne_through_equation hc)).union
    (finite_heightOne_through_equation hd')
  let S := hP.toFinset
  have hs (p : PrimeSpectrum R) : p ∈ S ↔ p.asIdeal.height = 1 ∧
      (a ∈ p.asIdeal ∨ b ∈ p.asIdeal ∨ c ∈ p.asIdeal ∨ d ∈ p.asIdeal) := by
    simp only [S,Set.Finite.mem_toFinset,P,V,Set.mem_union,Set.mem_setOf_eq]
    tauto
  have hs' (p) (hp : p ∈ S) := ((hs p).mp hp).1
  have hcontains (p) (hp : p.asIdeal.height = 1) (hmem) := (hs p).mpr ⟨hp,hmem⟩
  have hu (p : PrimeSpectrum R) (hp : p.asIdeal.height = 1) (hn : p ∉ S) :
      a ∉ p.asIdeal ∧ b ∉ p.asIdeal ∧ c ∉ p.asIdeal ∧ d ∉ p.asIdeal := by
    rw [hs] at hn; tauto
  rw [meromorphicFlagOrder_finsum_eq_of_avoids hd x y hx S (fun p hp hn ↦
    hx' ▸ localFractionUnit_of_presentation p a b (hu p hp hn).1 (hu p hp hn).2.1),
    meromorphicFlagOrder_finsum_eq_of_avoids hd y x hy S (fun p hp hn ↦
    hy' ▸ localFractionUnit_of_presentation p c d (hu p hp hn).2.2.1 (hu p hp hn).2.2.2)]
  rw [← hx',← hy']
  calc
    _ = ∑ p ∈ S, signedMeromorphicBranchTerm p a b c d := Finset.sum_congr rfl
      (fun p hp ↦ meromorphicFlagOrder_of_fraction hd p (hs' p hp) ha hb (hproper p (hs' p hp)))
    _ = ∑ p ∈ S, signedMeromorphicBranchTerm p c d a b :=
      signedMeromorphicIntersection_comm hd ha hb hc hd' hproper S hs' hcontains
    _ = _ := (Finset.sum_congr rfl (fun p hp ↦ meromorphicFlagOrder_of_fraction hd p (hs' p hp) hc hd'
      (by have hh := hproper p (hs' p hp); tauto))).symm

end Second
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

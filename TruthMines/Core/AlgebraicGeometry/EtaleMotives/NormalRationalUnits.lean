module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RationalUnitGluing
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.KrullDimension.LocalRing

/-! # Normal schemes: rational units detected at height one
Normality gives a discrete valuation ring in codimension one. The
normal-domain intersection theorem promotes a rational element and
its inverse to regular sections on an affine open. Arbitrary opens
then follow by actual unit gluing. -/

@[expose] public section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order IsLocalRing WithZero
open TruthMines.Core.RingTheory.NormalHeightOne
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem discreteValuationRing_of_normal_dim_one (R : Type u) [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] [IsIntegrallyClosed R] (h : ringKrullDim R = 1) :
    IsDiscreteValuationRing R := by
  have hn : ¬ IsField R := (ringKrullDim_eq_one_iff_of_isLocalRing_isDomain.mp h).1
  have hp : maximalIdeal R ≠ ⊥ := isField_iff_maximalIdeal_eq.not.mp hn
  have hdim : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr h.le
  have H : IsIntegrallyClosed R ∧ ∃! P : Ideal R, P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨inferInstance,maximalIdeal R,⟨hp,inferInstance⟩,?_⟩
    intro P hP
    exact IsLocalRing.eq_maximalIdeal ((Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim) P hP.1 hP.2)
  exact ((IsDiscreteValuationRing.TFAE R hn).out 4 1).1 H

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem stalkUnit_of_ord_zero (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {x : X} (hx : coheight x = 1) (q : X.functionFieldˣ) (hq : X.ord q.val x = 0) :
    q ∈ stalkRationalUnits X x := by
  let R := X.presheaf.stalk x
  letI : IsIntegrallyClosed R := hn x
  have hd : ringKrullDim R = 1 := by rw [ringKrullDim_stalk_eq_coheight, hx]; rfl
  letI : IsDiscreteValuationRing R := discreteValuationRing_of_normal_dim_one R hd
  have hh := (X.ord_eq_iff hx q.ne_zero).1 hq
  change Ring.ordFrac R q.val = 1 at hh
  have hm : q.val ∈ (MonoidHom.mker (Ring.ordFrac R : X.functionField →*₀ ℤᵐ⁰)) := hh
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hm
  obtain ⟨r,hr,hrr⟩ := hm
  obtain ⟨a,ha⟩ := hr
  refine ⟨a,?_⟩
  apply Units.ext
  change algebraMap R X.functionField a.val = q.val
  rw [ha]
  exact hrr

/-- Height of the affine prime equals the actual Krull codimension
of the corresponding point in the scheme. -/
theorem affinePrime_height (U : X.Opens) (hU : IsAffineOpen U) (P : PrimeSpectrum Γ(X,U)) :
    P.asIdeal.height = coheight (hU.fromSpec P) := by
  let x : U := hU.isoSpec.inv P
  letI : Algebra Γ(X,U) (X.presheaf.stalk (hU.fromSpec P)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf x
  letI : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec P)) P.asIdeal :=
    hU.isLocalization_stalk' P x.prop
  have h := IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal
    (X.presheaf.stalk (hU.fromSpec P))
  rw [ringKrullDim_stalk_eq_coheight] at h
  exact WithBot.coe_eq_coe.mp h.symm

theorem affineStalkRegular_mem_atPrime (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    [IsFractionRing Γ(X,U) X.functionField] (P : PrimeSpectrum Γ(X,U)) (a : X.presheaf.stalk (hU.fromSpec P)) :
    algebraMap (X.presheaf.stalk (hU.fromSpec P)) X.functionField a ∈
      atPrimeSubalgebra Γ(X,U) X.functionField P.asIdeal := by
  let x : U := hU.isoSpec.inv P
  letI : IsNoetherianRing Γ(X,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : Algebra Γ(X,U) (X.presheaf.stalk (hU.fromSpec P)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf x
  letI : IsScalarTower Γ(X,U) (X.presheaf.stalk (hU.fromSpec P)) X.functionField :=
    functionField_isScalarTower X U x
  letI : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec P)) P.asIdeal :=
    hU.isLocalization_stalk' P x.prop
  obtain ⟨⟨b,s⟩,he⟩ := IsLocalization.surj P.asIdeal.primeCompl a
  apply (mem_atPrime_iff_denominator Γ(X,U) X.functionField P.asIdeal _).2
  refine ⟨s,s.prop,(mem_denomIdeal _ _ _ _).2 ⟨b,?_⟩⟩
  have H := congrArg (algebraMap (X.presheaf.stalk (hU.fromSpec P)) X.functionField) he
  rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at H
  exact H.symm.trans (mul_comm _ _)

theorem affineUnit_of_ord_zero (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] (q : X.functionFieldˣ)
    (hq : ∀ x ∈ U, coheight x = 1 → X.ord q.val x = 0) :
    ∃ t : Γ(X,U)ˣ, sectionRationalUnit U inferInstance t = q := by
  let R := Γ(X,U)
  let K := X.functionField
  letI : IsFractionRing R K := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : IsIntegrallyClosed R := affineNormal_of_stalkNormal hU (fun x _ => hn x)
  have H (P : PrimeSpectrum R) (hP : P.asIdeal.height = 1) :
      q ∈ stalkRationalUnits X (hU.fromSpec P) := by
    have hx : coheight (hU.fromSpec P) = 1 := (affinePrime_height U hU P).symm.trans hP
    exact stalkUnit_of_ord_zero hn hx q (hq _ (hU.isoSpec.inv P).prop hx)
  obtain ⟨a,ha⟩ := (mem_range_iff_height_one R K q.val).2 (by
    intro P hP
    obtain ⟨b,rfl⟩ := H P hP
    exact affineStalkRegular_mem_atPrime U hU P b.val)
  obtain ⟨b,hb⟩ := (mem_range_iff_height_one R K q.inv).2 (by
    intro P hP
    obtain ⟨b,he⟩ := H P hP
    rw [← he]
    exact affineStalkRegular_mem_atPrime U hU P b.inv)
  have hmul : a*b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul,ha,hb,map_one,q.val_inv]
  exact ⟨⟨a,b,hmul,mul_comm b a ▸ hmul⟩,Units.ext ha⟩

/-- On any nonempty open of a normal integral locally Noetherian
scheme, zero orders along all contained prime divisors characterize
the rational units that extend to units on that open. -/
theorem normalUnit_of_ord_zero (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (q : X.functionFieldˣ)
    (hq : ∀ x ∈ U, coheight x = 1 → X.ord q.val x = 0) :
    ∃ t : Γ(X,U)ˣ, sectionRationalUnit U inferInstance t = q := by
  apply sectionUnit_exists_of_stalkUnit U q
  intro x hx
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx U.isOpen
  letI : Nonempty V := ⟨⟨x,hxV⟩⟩
  obtain ⟨t,ht⟩ := affineUnit_of_ord_zero hn V hV q (fun y hy h => hq y (hVU hy) h)
  exact ht ▸ sectionRationalUnit_local inferInstance t hxV

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardChow

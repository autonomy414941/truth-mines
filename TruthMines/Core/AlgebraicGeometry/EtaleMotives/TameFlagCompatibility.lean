/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HeightOneTameSymbol
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.DiscreteSymbolRelations
/-! # Compare the height-one boundary with the meromorphic intersection flag -/
@[expose] public noncomputable section
open WithZero IsLocalRing
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame
variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
variable (p : PrimeSpectrum A) (hp : p.asIdeal.height = 1)
local notation "T" => Localization.AtPrime (PrimeSpectrum.asIdeal p)
attribute [local instance] fieldAlgebra tameTower tameFraction

theorem symbol_skew (x y : Fˣ) : symbol p hp x y * symbol p hp y x = 1 := by
  letI := discreteValuationRing p hp
  exact DiscreteTame.symbol_skew T x y

theorem symbol_self_neg (x : Fˣ) : symbol p hp x (-x) = 1 := by
  letI := discreteValuationRing p hp
  exact DiscreteTame.symbol_self_neg T x

theorem symbol_steinberg (x y : Fˣ) (h : (x:F)+(y:F)=1) : symbol p hp x y = 1 := by
  letI := discreteValuationRing p hp
  exact DiscreteTame.symbol_steinberg T x y h

/-- Evaluate the signed residue at a height-one prime in the native residue field
for arbitrary unit parts and integer uniformizer powers, including common poles. -/
theorem symbol_uniformizer_zpow (π : T) (hπ : Irreducible π) (u v : Tˣ) (i j : ℤ) :
    let ι := Units.map (algebraMap T F).toMonoidHom
    let r := Units.map (residue T).toMonoidHom
    let t := regularFunction (K := F) π hπ.ne_zero
    symbol p hp (ι u*t^i) (ι v*t^j) = (-1)^(i*j) * (r u)^j / (r v)^i := by
  letI := discreteValuationRing p hp
  apply DiscreteTame.symbol_uniformizer_zpow
  change WithZero.log (Ring.ordFrac T (algebraMap T F π)) = 1
  rw [Ring.ordFrac_irreducible hπ,WithZero.log_exp]

/-- Represent a divisorial unit in the native localized ring, compatibly with its residue. -/
theorem unit_representative (y : Fˣ) (hy : isLocalFractionUnit p (y:F)) :
    ∃ u : Tˣ, Units.map (algebraMap T F).toMonoidHom u = y ∧
      Units.map (residue T).toMonoidHom u = divisorialResidue p (y:F) hy := by
  let B := divisorialLocalRing (K := F) p
  let e := IsLocalization.algEquiv p.asIdeal.primeCompl B T
  let u : Bˣ := hy.choose
  refine ⟨Units.map e.toMonoidHom u,?_,?_⟩
  · apply Units.ext
    have h : (algebraMap T F).comp e.toRingHom = (B.val).toRingHom := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      ext a
      change algebraMap T F (e (algebraMap A B a)) = algebraMap A F a
      rw [e.commutes,←IsScalarTower.algebraMap_apply]
    change (algebraMap T F).comp e.toRingHom (u:B) = (y:F)
    rw [h]; exact hy.choose_spec
  · apply Units.ext
    have h : (residue T).comp e.toRingHom = divisorialResidueMap (K := F) p := by
      apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
      ext a
      change residue T (e (algebraMap A B a)) = divisorialResidueMap p (algebraMap A B a)
      rw [e.commutes]
      have hr : divisorialResidueMap p (algebraMap A B a) = algebraMap A p.asIdeal.ResidueField a := IsLocalization.lift_eq _ _
      rw [hr]; rfl
    exact RingHom.congr_fun h u

variable [IsLocalRing A] (hd : ringKrullDim A = 2)

/-- At a unit of the second argument the tame boundary is the negative
of the old flag order; this verifies the orientation of the common API. -/
theorem flagTerm_eq_neg_meromorphic_of_unit_right (x y : Fˣ)
    (hy : isLocalFractionUnit p (y:F)) :
    flagTerm p hd x y = -meromorphicFlagOrder hd p (x:F) y := by
  classical
  by_cases h : p.asIdeal.height = 1
  · letI := discreteValuationRing p h
    obtain ⟨u,eu,er⟩ := unit_representative p y hy
    have eo : DiscreteTame.order T x = heightOneFractionOrder p h (x:F) := by
      obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (A := A) (x:F)
      have ha : a ≠ 0 := fun H ↦ x.ne_zero (by rw [←e,H,map_zero,zero_div])
      have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
      change WithZero.log (Ring.ordFrac T (x:F)) = _
      rw [←e,heightOneFractionOrder_of_fraction p h ha hb']
      rw [map_div₀,WithZero.log_div ((map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ha))
        ((map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr hb'))]
      rw [IsScalarTower.algebraMap_apply A T F a,IsScalarTower.algebraMap_apply A T F b,
        log_ordFrac_regular (A := T) _ ((map_ne_zero_iff _ (IsLocalization.injective T p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha),
        log_ordFrac_regular (A := T) _ ((map_ne_zero_iff _ (IsLocalization.injective T p.asIdeal.primeCompl_le_nonZeroDivisors)).mpr hb')]
    rw [flagTerm,dite_eq_left h,meromorphicFlagOrder,dite_eq_left h,dite_eq_left hy]
    change residueOrder p h hd (DiscreteTame.symbol T x y) = _
    have hs : DiscreteTame.symbol T x y = (Units.map (residue T).toMonoidHom u)^(-DiscreteTame.order T x) := by
      rw [←eu,DiscreteTame.symbol_unit_right]
    rw [hs,residueOrder_zpow,er,eo]
    change _ * residueFractionOrder hd p h (y:F) hy = _
    ring
  · simp [flagTerm,meromorphicFlagOrder,h]

theorem flagTerm_eq_meromorphic_of_unit_left (x y : Fˣ)
    (hx : isLocalFractionUnit p (x:F)) :
    flagTerm p hd x y = meromorphicFlagOrder hd p (y:F) x := by
  classical
  by_cases h : p.asIdeal.height = 1
  · have hs := congrArg (residueOrder p h hd) (symbol_skew p h x y)
    rw [residueOrder_mul,show residueOrder p h hd 1 = 0 by simp [residueOrder]] at hs
    have he := flagTerm_eq_neg_meromorphic_of_unit_right p hd y x hx
    rw [flagTerm,dite_eq_left h] at he ⊢
    change residueOrder p h hd (symbol p h y x) = _ at he
    change residueOrder p h hd (symbol p h x y) = _
    omega
  · simp [flagTerm,meromorphicFlagOrder,h]

/-- Only height-one primes at which at least one input is a nonunit can contribute. -/
theorem flagTerm_support_subset (x y : Fˣ) :
    Function.support (fun q : PrimeSpectrum A ↦ flagTerm q hd x y) ⊆
      {q | q.asIdeal.height=1 ∧ ¬isLocalFractionUnit q (x:F)} ∪
      {q | q.asIdeal.height=1 ∧ ¬isLocalFractionUnit q (y:F)} := by
  classical
  intro q hq
  by_contra hn
  by_cases hc : q.asIdeal.height = 1
  · exact hq (flagTerm_localUnits q hd x y (by by_contra h; exact hn (Or.inl ⟨hc,h⟩))
      (by by_contra h; exact hn (Or.inr ⟨hc,h⟩)))
  · exact hq (by simp [flagTerm,hc])

/-- Finite support for the full signed boundary on arbitrary rational functions. -/
theorem flagTerm_support_finite (x y : Fˣ) :
    (Function.support (fun q : PrimeSpectrum A ↦ flagTerm q hd x y)).Finite :=
  ((finite_heightOne_nonunit (R := A) (x:F) x.ne_zero).union
    (finite_heightOne_nonunit (R := A) (y:F) y.ne_zero)).subset (flagTerm_support_subset hd x y)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.DivisorTame

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.FiniteInflation
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Finite Galois field-unit inflation–restriction

Hilbert 90 supplies the vanishing hypothesis for the actual field-unit
representation, and the fixed coefficients identify with the actual fixed
field's units. The induced inflation in finite field towers is injective.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

section

open CategoryTheory Rep groupCohomology IntermediateField
open FiniteInflation


namespace FieldTowers

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- Additive notation for the usual Galois action on field units. -/
local instance finiteUnitAction : DistribMulAction Gal(L/K) (Additive Lˣ) where
  smul s a := Additive.ofMul (s • a.toMul)
  one_smul a := congrArg Additive.ofMul (one_smul _ a.toMul)
  mul_smul s t a := congrArg Additive.ofMul (mul_smul s t a.toMul)
  smul_zero s := congrArg Additive.ofMul (smul_one s)
  smul_add s x y := congrArg Additive.ofMul (MulDistribMulAction.smul_mul s x.toMul y.toMul)

/-- Hilbert 90 applied to the actual fixed intermediate field, transported
through the native Galois correspondence, not assumed on a cochain type. -/
theorem hilbert90_of_fixedField (N : Subgroup Gal(L/K))
    (d : N → Additive Lˣ) (hd : IsCocycle₁ d) : IsCoboundary₁ d := by
  let F := IntermediateField.fixedField N
  let e := IntermediateField.subgroupEquivAlgEquiv N
  let u (s : Gal(L/F)) : Lˣ := (d (e.symm s)).toMul
  have he (s : Gal(L/F)) (b : Lˣ) : (e.symm s).val • b = s • b := by
    apply Units.ext
    change (e.symm s).val b.val = s b.val
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_symm_apply N s) b.val
  have hu : IsMulCocycle₁ u := by
    intro s t
    have hd' := congrArg Additive.toMul (hd (e.symm s) (e.symm t))
    have hL : u (s*t) = (d (e.symm s * e.symm t)).toMul := by
      change (d (e.symm (s*t))).toMul = _
      rw [map_mul]
    have hR : (d (e.symm s * e.symm t)).toMul = ((e.symm s).val • u t) * u s := hd'
    exact hL.trans (hR.trans (congrArg (fun x => x * u s) (he s (u t))))
  obtain ⟨b,hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units u hu
  refine ⟨Additive.ofMul b,fun n => ?_⟩
  have hbn : e n • b / b = u (e n) := hb (e n)
  rw [← he (e n) b,e.symm_apply_apply] at hbn
  have hun : u (e n) = (d n).toMul := congrArg (fun m : N => (d m).toMul) (e.symm_apply_apply n)
  exact congrArg Additive.ofMul (hbn.trans hun)


/-- Native H¹ of the restricted field-unit representation vanishes. -/
theorem fixedField_H1_subsingleton (N : Subgroup Gal(L/K)) :
    Subsingleton (H1 (res N.subtype (Rep.ofAlgebraAutOnUnits K L))) := by
  let V := res N.subtype (Rep.ofAlgebraAutOnUnits K L)
  have hzero (x : H1 V) : x = 0 := by
    induction x using H1_induction_on with
    | h z =>
      let d : N → Additive Lˣ := fun n => z n
      have hz : IsCocycle₁ d := (mem_cocycles₁_iff (A := V) z).1 z.prop
      obtain ⟨a,ha⟩ := hilbert90_of_fixedField N d hz
      exact (H1π_eq_zero_iff z).2 ⟨a,funext ha⟩
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end FieldTowers


section TowerMaps

variable {K E L : Type} [Field K] [Field E] [Field L]
variable [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
variable [IsGalois K E]

/-- Native coefficient inclusion accompanying restriction of automorphisms
in a Galois field tower. -/
def towerUnitCoefficient :
    res (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K))
      (Rep.ofAlgebraAutOnUnits K E) ⟶ Rep.ofAlgebraAutOnUnits K L := by
  refine Rep.ofHom ⟨(Units.map (algebraMap E L).toMonoidHom).toAdditive.toIntLinearMap,?_⟩
  intro s
  apply LinearMap.ext
  intro a
  apply congrArg Additive.ofMul
  apply Units.ext
  exact s.restrictNormal_commutes E a.toMul.val

/-- Ordinary inflation on native field-unit degree-two cohomology, using
the actual field inclusion and automorphism restriction. -/
abbrev towerH2Inflation :
    H2 (Rep.ofAlgebraAutOnUnits K E) ⟶ H2 (Rep.ofAlgebraAutOnUnits K L) :=
  groupCohomology.map (AlgEquiv.restrictNormalHom E) towerUnitCoefficient 2

end TowerMaps

end

section

open CategoryTheory Rep groupCohomology IntermediateField
open MixedGauge FiniteInflation
open FieldTowers


namespace FixedUnits

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable (N : Subgroup Gal(L/K))

abbrev FixedField := IntermediateField.fixedField N

/-- The ordinary inclusion of units of the fixed field, in additive notation,
with range restricted to the actual fixed unit module. -/
def fixedFieldUnitsMap : Additive (FixedField N)ˣ →+ ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp N.subtype)) where
  toFun a := ⟨Additive.ofMul (Units.map (algebraMap (FixedField N) L).toMonoidHom a.toMul),by
    intro n
    apply congrArg Additive.ofMul
    apply Units.ext
    change n.val a.toMul.val.val = a.toMul.val.val
    exact (IntermediateField.mem_fixedField_iff N _).1 a.toMul.val.prop n.val n.prop⟩
  map_zero' := by
    apply Subtype.ext
    exact congrArg Additive.ofMul ((Units.map (algebraMap (FixedField N) L).toMonoidHom).map_one)
  map_add' x y := Subtype.ext (congrArg Additive.ofMul
    ((Units.map (algebraMap (FixedField N) L).toMonoidHom).map_mul x.toMul y.toMul))

theorem fixedFieldUnitsMap_bijective : Function.Bijective (fixedFieldUnitsMap N) := by
  constructor
  · intro a b hab
    have hh : (Units.map (algebraMap (FixedField N) L).toMonoidHom a.toMul) =
        Units.map (algebraMap (FixedField N) L).toMonoidHom b.toMul :=
      congrArg (fun z : ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp N.subtype)) => z.val.toMul) hab
    exact congrArg Additive.ofMul (Units.map_injective (algebraMap (FixedField N) L).injective hh)
  · intro a
    have ha : a.val.toMul.val ∈ FixedField N :=
      (IntermediateField.mem_fixedField_iff N _).2 fun n hn =>
        congrArg (fun z : Additive Lˣ => z.toMul.val) (a.prop ⟨n,hn⟩)
    let x : FixedField N := ⟨a.val.toMul.val,ha⟩
    have hx : x ≠ 0 := fun h => a.val.toMul.ne_zero (congrArg (fun r : FixedField N => r.val) h)
    refine ⟨Additive.ofMul (Units.mk0 x hx),Subtype.ext ?_⟩
    apply congrArg Additive.ofMul
    apply Units.ext
    rfl

abbrev fixedFieldUnitsEquiv : Additive (FixedField N)ˣ ≃+ ↥(Representation.invariants ((Rep.ofAlgebraAutOnUnits K L).ρ.comp N.subtype)) :=
  AddEquiv.ofBijective (fixedFieldUnitsMap N) (fixedFieldUnitsMap_bijective N)

section Equivariance

variable [FiniteDimensional K L] [IsGalois K L] [N.Normal]

abbrev fixedFieldGaloisEquiv : Gal(L/K) ⧸ N ≃* Gal(FixedField N/K) :=
  IsGalois.normalAutEquivQuotient N

theorem fixedFieldUnits_equivariant (q : Gal(L/K) ⧸ N) (b : Additive (FixedField N)ˣ) :
    fixedFieldUnitsEquiv N ((Rep.ofAlgebraAutOnUnits K (FixedField N)).ρ (fixedFieldGaloisEquiv N q) b) =
      ((Rep.ofAlgebraAutOnUnits K L).quotientToInvariants N).ρ q (fixedFieldUnitsEquiv N b) := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Subtype.ext
  apply congrArg Additive.ofMul
  apply Units.ext
  change ((fixedFieldGaloisEquiv N (quotientMap N g)) b.toMul.val).val = g b.toMul.val.val
  have he := IsGalois.normalAutEquivQuotient_apply N g
  change fixedFieldGaloisEquiv N (quotientMap N g) = _ at he
  rw [he]
  exact AlgEquiv.restrictNormalHom_apply (FixedField N) g b.toMul.val

/-- The coefficient module on the quotient is precisely the actual
fixed-field field-unit module, under Galois correspondence. -/
def fixedFieldNativeH2Iso :
    H2 (Rep.ofAlgebraAutOnUnits K (FixedField N)) ≅
      H2 ((Rep.ofAlgebraAutOnUnits K L).quotientToInvariants N) :=
  groupCohomology.mapIso (fixedFieldGaloisEquiv N).symm (fixedFieldUnitsEquiv N).toIntLinearEquiv
    (by
      intro s
      apply LinearMap.ext
      intro a
      have h := fixedFieldUnits_equivariant N ((fixedFieldGaloisEquiv N).symm s) a
      rw [MulEquiv.apply_symm_apply] at h
      exact h) 2


private theorem fixedFieldInflation_comparison :
    towerH2Inflation (K := K) (E := FixedField N) (L := L) =
      (fixedFieldNativeH2Iso N).hom ≫ (HInfRes (Rep.ofAlgebraAutOnUnits K L) N 2).f := by
  unfold fixedFieldNativeH2Iso groupCohomology.mapIso
  change groupCohomology.map (AlgEquiv.restrictNormalHom (FixedField N)) towerUnitCoefficient 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext g x
    exact congrArg (fun s : Gal(FixedField N/K) => (s x).val)
      (IsGalois.normalAutEquivQuotient_apply N g).symm
  · ext x
    rfl

/-- Finite Galois field-unit inflation is injective, and its image is exactly
the native restriction kernel. Hilbert 90 proves the required vanishing
for the actual units of the upper field. -/
theorem finite_field_units_H2_inflation_restriction :
    Function.Injective (towerH2Inflation (K := K) (E := FixedField N) (L := L)) ∧
      Function.Exact (towerH2Inflation (K := K) (E := FixedField N) (L := L))
        ((HInfRes (Rep.ofAlgebraAutOnUnits K L) N 2).g) := by
  obtain ⟨hi, he₀⟩ := native_H2_inflation_restriction
    (Rep.ofAlgebraAutOnUnits K L) N (fixedField_H1_subsingleton N)
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 he₀
  rw [fixedFieldInflation_comparison N]
  have hb := ConcreteCategory.bijective_of_isIso (fixedFieldNativeH2Iso N).hom
  refine ⟨fun x y h => hb.1 (hi h), fun x => ?_⟩
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (he x).1 hx
    obtain ⟨z, hz⟩ := hb.2 y
    exact ⟨z, show (HInfRes (Rep.ofAlgebraAutOnUnits K L) N 2).f ((fixedFieldNativeH2Iso N).hom z) = x by
      rw [hz, hy]⟩
  · rintro ⟨y, rfl⟩
    exact (he _).2 ⟨(fixedFieldNativeH2Iso N).hom y, rfl⟩


end Equivariance

end FixedUnits

end

section

open CategoryTheory Rep groupCohomology AlgEquiv
open FieldTowers InflationCochain
open CochainDescent MixedGauge


namespace UnitInflation

attribute [local instance] FieldTowers.finiteUnitAction

section AlgebraMap

variable {E L : Type} [Field E] [Field L] [Algebra E L]

abbrev unitMap : Additive Eˣ →ₗ[ℤ] Additive Lˣ :=
  (Units.map (algebraMap E L).toMonoidHom).toAdditive.toIntLinearMap

theorem unitMap_injective : Function.Injective (unitMap (E := E) (L := L)) := by
  intro a b hab
  apply Additive.toMul.injective
  exact Units.map_injective (algebraMap E L).injective (congrArg Additive.toMul hab)

end AlgebraMap

variable {K E L : Type} [Field K] [Field E] [Field L]
variable [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
variable [IsGalois K E]

abbrev restrictStage : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E

theorem unitMap_equivariant (s : Gal(L/K)) (a : Additive Eˣ) :
    unitMap (E := E) (L := L) ((restrictStage s : Gal(E/K)) • a) =
      s • unitMap a := by
  apply congrArg Additive.ofMul
  apply Units.ext
  exact s.restrictNormal_commutes E a.toMul.val

variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
/-- The native restriction kernel fixes exactly the units of the given
intermediate field, realized via its actual scalar-tower map. -/
theorem unitMap_surjective_to_fixed (b : Additive Lˣ)
    (hb : ∀ s : (restrictStage (K := K) (E := E) (L := L)).ker, s.val • b = b) :
    ∃ a : Additive Eˣ, unitMap a = b := by
  let : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  let sE (s : Gal(L/E)) : Gal(L/K) := s.restrictScalars K
  have hsE (s : Gal(L/E)) : sE s ∈ (restrictStage (K := K) (E := E) (L := L)).ker := by
    change restrictStage (sE s) = (1 : Gal(E/K))
    ext x
    apply (algebraMap E L).injective
    change algebraMap E L ((sE s).restrictNormal E x) = algebraMap E L x
    rw [AlgEquiv.restrictNormal_commutes]
    exact s.commutes x
  have hfix (s : Gal(L/E)) : s • b.toMul.val = b.toMul.val :=
    congrArg (fun x : Additive Lˣ => x.toMul.val) (hb ⟨sE s,hsE s⟩)
  obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := E) (G := Gal(L/E)) b.toMul.val hfix
  have ha' : a ≠ 0 := by
    intro h
    exact b.toMul.ne_zero (ha.symm.trans (h ▸ map_zero _))
  refine ⟨Additive.ofMul (Units.mk0 a ha'),?_⟩
  apply congrArg Additive.ofMul
  apply Units.ext
  exact ha

/-- If the ordinary inflation of a finite-stage unit cocycle has a
primitive upstairs, its original native H² class was already zero. -/
theorem finite_unit_cocycle_zero_of_upstairs_primitive
    (z : cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
    (a : Gal(L/K) → Additive Lˣ)
    (ha : ∀ s t, s • a t - a (s*t) + a s =
      unitMap (z (restrictStage s,restrictStage t))) :
    H2π (Rep.ofAlgebraAutOnUnits K E) z = 0 := by
  let q : Gal(L/K) →* Gal(E/K) := restrictStage
  let N := q.ker
  let ρ : Gal(L/K) ⧸ N →* Gal(E/K) := QuotientGroup.kerLift q
  have hρ (s : Gal(L/K)) : ρ (quotientMap N s) = q s := rfl
  have hq : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := L)
  let d (p : (Gal(L/K) ⧸ N) × (Gal(L/K) ⧸ N)) : Additive Lˣ :=
    unitMap (z (ρ p.1,ρ p.2))
  have hFixed (n : N) (x y : Gal(L/K) ⧸ N) : n.val • d (x,y) = d (x,y) := by
    let b : Additive Eˣ := z (ρ x,ρ y)
    have h := unitMap_equivariant (K := K) (L := L) n.val b
    have hn : q n.val = 1 := n.prop
    change unitMap (q n.val • b) = n.val • unitMap b at h
    rw [hn,one_smul] at h
    exact h.symm
  have hD (s t : Gal(L/K)) :
      delta a (s,t) = d (quotientMap N s,quotientMap N t) := ha s t
  obtain ⟨u,hu,hdu⟩ := descend_coboundary_witness N d hFixed a hD
    (hilbert90_of_fixedField N)
  let e : (Gal(L/K) ⧸ N) ≃* Gal(E/K) := QuotientGroup.quotientKerEquivOfSurjective q hq
  have he (s : Gal(L/K)) : e (quotientMap N s) = q s := rfl
  have hU (v : Gal(E/K)) : ∃ b : Additive Eˣ, unitMap b = u (e.symm v) :=
    unitMap_surjective_to_fixed (K := K) _ (fun n => hu n (e.symm v))
  let b (v : Gal(E/K)) : Additive Eˣ := (hU v).choose
  have hb (v : Gal(E/K)) : unitMap (b v) = u (e.symm v) := (hU v).choose_spec
  have hb' (s : Gal(L/K)) : unitMap (b (q s)) = u (quotientMap N s) := by
    rw [hb,← he,e.symm_apply_apply]
  apply (H2π_eq_zero_iff z).2
  apply (coboundariesOfIsCoboundary₂ (k := ℤ) (G := Gal(E/K)) (A := Additive Eˣ) ?_).prop
  refine ⟨b,fun s t => ?_⟩
  obtain ⟨s,rfl⟩ := hq s
  obtain ⟨t,rfl⟩ := hq t
  apply unitMap_injective (E := E) (L := L)
  change unitMap (q s • b (q t) - b (q s*q t) + b (q s)) = unitMap (z (q s,q t))
  rw [map_add,map_sub,unitMap_equivariant,← q.map_mul,hb',hb',hb']
  exact hdu s t


end UnitInflation

end

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

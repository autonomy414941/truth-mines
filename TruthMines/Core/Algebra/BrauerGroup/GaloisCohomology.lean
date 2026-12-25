/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.GaloisStageNaturality
public import TruthMines.Core.Algebra.CentralSimple.SeparableSplitting
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# The relative Brauer group of an arbitrary Galois extension

For a finite or infinite Galois extension L/K, the relative Brauer
group (the kernel of actual base change) is continuous H² of its
Krull Galois group acting on discrete units. A split matrix
isomorphism over L descends to a finite Galois fixed field in L.
The canonical finite-stage crossed-product maps therefore give
exactly the kernel, and no separable-closure assumption is needed.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open IntermediateField

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L] [IsGalois K L]
local notation "G" => GaloisGroupOf K L
local notation "A" => galoisBrauerUnitRep K L
local notation "I" => FiniteQuotientIndex G
local notation "F" => fun (i j : I) (h : i ≤ j) => ModuleCat.Hom.hom (finiteQuotientCohomologyStageMap A 2 i j h)
local instance : DecidableEq I := Classical.decEq _

set_option backward.isDefEq.respectTransparency false

/-- The Brauer class of a genuine finite-stage cocycle, read additively. -/
def galoisStageBrauerAdd (N : OpenNormalSubgroup G) : H2 (galoisStageRep N) →+ Additive (_root_.BrauerGroup.{u,u} K) where
  toFun x := Additive.ofMul (relativeBrauerMap ((galoisStageH2Iso N).hom x)).val
  map_zero' := by
    rw [map_zero,relativeBrauerMap_zero]
    rfl
  map_add' x y := by
    rw [map_add,relativeBrauerMap_add]
    rfl

/-- The map on finite quotient cohomology as a linear map over the
same universe-lifted integers. -/
def galoisStageBrauerMap (N : OpenNormalSubgroup G) : H2 (galoisStageRep N) →ₗ[(ULift.{u} ℤ)] Additive (_root_.BrauerGroup.{u,u} K) where
  toFun := galoisStageBrauerAdd K L N
  map_add' := map_add (galoisStageBrauerAdd K L N)
  map_smul' r x := by
    rw [RingHom.id_apply]
    have hr : (r.down : ULift.{u} ℤ) = r := rfl
    rw [← hr,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact map_zsmul (galoisStageBrauerAdd K L N) r.down x

theorem galoisStageBrauerMap_injective (N : OpenNormalSubgroup G) :
    Function.Injective (galoisStageBrauerMap K L N) := by
  intro x y h
  apply (galoisStageH2Iso N).toLinearEquiv.injective
  apply relativeBrauerMap_injective (K := K) (L := galoisFixedField N)
  apply Subtype.ext
  exact congrArg (fun a : Additive (_root_.BrauerGroup.{u,u} K) => Additive.toMul a) h

theorem galoisStageBrauerMap_naturality {N M : OpenNormalSubgroup G} (h : M ≤ N)
    (x : H2 (galoisStageRep N)) :
    galoisStageBrauerMap K L M (groupCohomology.map (openNormalTransition N M h : _ →* _)
      (finiteQuotientCoeffTransition A N M h) 2 x) = galoisStageBrauerMap K L N x := by
  change Additive.ofMul (relativeBrauerMap ((galoisStageH2Iso M).hom _)).val =
    Additive.ofMul (relativeBrauerMap ((galoisStageH2Iso N).hom x)).val
  rw [galoisStageH2Iso_naturality h,galoisFixedFieldBrauer_naturality h]

/-- The genuine directed-limit map to the ground-field Brauer group,
induced by the finite-stage crossed-product maps. -/
def galoisBrauerLimitMap : finiteQuotientCohomologyLimit A 2 →+ Additive (_root_.BrauerGroup.{u,u} K) :=
  (Module.DirectLimit.lift (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
    (fun i => galoisStageBrauerMap K L (OrderDual.ofDual i))
    (fun i j h x => galoisStageBrauerMap_naturality K L (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h) x)).toAddMonoidHom

@[simp] theorem galoisBrauerLimitMap_of (i : I) (x : finiteQuotientCohomologyStage A 2 i) :
    galoisBrauerLimitMap K L (Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x) =
      galoisStageBrauerMap K L (OrderDual.ofDual i) x := by
  simp [galoisBrauerLimitMap]

theorem galoisBrauerLimitMap_injective : Function.Injective (galoisBrauerLimitMap K L) := by
  intro x y h
  obtain ⟨i,a,b,ha,hb⟩ := Module.DirectLimit.exists_of₂ x y
  rw [← ha,← hb] at h ⊢
  rw [galoisBrauerLimitMap_of,galoisBrauerLimitMap_of] at h
  rw [galoisStageBrauerMap_injective K L (OrderDual.ofDual i) h]

/-- Every class in the kernel of base change to the algebraic
extension occurs at a finite Galois intermediate stage. -/
theorem exists_galoisBrauerLimitMap_preimage
    (x : Additive (_root_.BrauerGroup.{u,u} K))
    (hx : brauerBaseChange (K := K) (L := L) x.toMul = 1) :
    ∃ y, galoisBrauerLimitMap K L y = x := by
  obtain ⟨B,hB⟩ := Quotient.exists_rep x.toMul
  have hs : brauerBaseChange (K := K) (L := L) (Quotient.mk _ B) = 1 := by
    rw [hB]
    exact hx
  obtain ⟨n,hn,⟨e⟩⟩ := (brauerBaseChange_eq_one_iff_split B).1 hs
  obtain ⟨D,hD,⟨eD⟩⟩ := exists_finite_split_intermediateField K B L n e
  letI : FiniteDimensional K D := hD
  let E := IntermediateField.normalClosure K D L
  letI : Algebra D E := (IntermediateField.inclusion (IntermediateField.le_normalClosure D)).toAlgebra
  letI : IsScalarTower K D E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hE : FiniteDimensional K E := inferInstance
  have hG : IsGalois K E := inferInstance
  let e := extendSplitting (N := E) eD
  let : FiniteDimensional K E := hE
  let : IsGalois K E := hG
  let N : OpenNormalSubgroup G := {
    toOpenSubgroup := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
    isNormal' := (InfiniteGalois.normal_iff_isGalois E).2 hG }
  have hf : galoisFixedField N = E := InfiniteGalois.fixedField_fixingSubgroup E
  have hs : brauerBaseChange (K := K) (L := E) x.toMul = 1 := by
    rw [← hB]
    exact (brauerBaseChange_eq_one_iff_split B).2 ⟨n,hn,⟨e⟩⟩
  have hfix : brauerBaseChange (K := K) (L := galoisFixedField N) x.toMul = 1 := by
    rw [hf]
    exact hs
  let r : relativeBrauerGroup K (galoisFixedField N) := ⟨x.toMul,hfix⟩
  let : FiniteDimensional K (galoisFixedField N) := galoisFixedField_finite N
  obtain ⟨z,hz⟩ := relativeBrauerMap_surjective (K := K) (L := galoisFixedField N) r
  let i : I := OrderDual.toDual N
  let y : finiteQuotientCohomologyStage A 2 i := (galoisStageH2Iso N).toLinearEquiv.symm z
  refine ⟨Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i y,?_⟩
  refine (galoisBrauerLimitMap_of K L i y).trans ?_
  change Additive.ofMul (relativeBrauerMap ((galoisStageH2Iso N).toLinearEquiv y)).val = x
  rw [show (galoisStageH2Iso N).toLinearEquiv y = z from LinearEquiv.apply_symm_apply _ _,hz]
  rfl

/-- The canonical map has image exactly the actual relative Brauer group. -/
theorem galoisBrauerLimitMap_killed (y : finiteQuotientCohomologyLimit A 2) :
    brauerBaseChange (K := K) (L := L) (galoisBrauerLimitMap K L y).toMul = 1 := by
  obtain ⟨i,x,rfl⟩ := Module.DirectLimit.exists_of y
  rw [galoisBrauerLimitMap_of]
  let z := relativeBrauerMap ((galoisStageH2Iso (OrderDual.ofDual i)).hom x)
  change brauerBaseChange (K := K) (L := L) z.val = 1
  rw [← brauerBaseChange_comp (L := galoisFixedField (OrderDual.ofDual i)),MonoidHom.comp_apply]
  exact (congrArg (brauerBaseChange (K := galoisFixedField (OrderDual.ofDual i)) (L := L)) z.prop).trans (map_one _)

/-- The actual relative Brauer group is the range of the directed
limit of finite-stage crossed-product classes. -/
def relativeGaloisBrauerLimitMap : finiteQuotientCohomologyLimit A 2 →+ Additive (relativeBrauerGroup K L) where
  toFun y := Additive.ofMul ⟨(galoisBrauerLimitMap K L y).toMul,galoisBrauerLimitMap_killed K L y⟩
  map_zero' := Subtype.ext (map_zero (galoisBrauerLimitMap K L))
  map_add' x y := Subtype.ext (map_add (galoisBrauerLimitMap K L) x y)

/-- The genuine directed limit of finite Galois cohomologies is the
actual relative Brauer group of the extension. -/
def relativeGaloisBrauerLimitEquiv : finiteQuotientCohomologyLimit A 2 ≃+ Additive (relativeBrauerGroup K L) := by
  apply AddEquiv.ofBijective (relativeGaloisBrauerLimitMap K L)
  constructor
  · intro x y h
    apply galoisBrauerLimitMap_injective K L
    exact congrArg (fun a : Additive (relativeBrauerGroup K L) => Additive.ofMul a.toMul.val) h
  · intro x
    obtain ⟨y,hy⟩ := exists_galoisBrauerLimitMap_preimage K L (Additive.ofMul x.toMul.val) x.toMul.prop
    exact ⟨y,Subtype.ext hy⟩

/-- The relative Brauer group of any Galois extension is continuous
H² of its actual Krull group with actual discrete units. -/
def relativeGaloisBrauerAddEquiv : continuousCohomology 2 (galoisBrauerUnitTop K L) ≃+ Additive (relativeBrauerGroup K L) := by
  letI : Module (ULift.{u} ℤ) ↥(continuousCohomology 2 (galoisBrauerUnitTop K L)) :=
    (continuousCohomology 2 (galoisBrauerUnitTop K L)).toModuleCat.isModule
  letI : Module (ULift.{u} ℤ) (finiteQuotientCohomologyLimit A 2) :=
    Module.DirectLimit.module (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
  exact (finiteQuotientCohomologyEquiv A 2).symm.toAddEquiv.trans (relativeGaloisBrauerLimitEquiv K L)

/-- At a finite stage the comparison gives the genuine crossed-product
Brauer class in the ground field. -/
theorem relativeGaloisBrauerAddEquiv_stage (i : I) (x : finiteQuotientCohomologyStage A 2 i) :
    (relativeGaloisBrauerAddEquiv K L
      (finiteQuotientCohomologyEquiv A 2 (Module.DirectLimit.of (ULift.{u} ℤ) I
        (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x))).toMul.val =
      (relativeBrauerMap ((galoisStageH2Iso (OrderDual.ofDual i)).hom x)).val := by
  let : Module (ULift.{u} ℤ) ↥(continuousCohomology 2 (galoisBrauerUnitTop K L)) :=
    (continuousCohomology 2 (galoisBrauerUnitTop K L)).toModuleCat.isModule
  let : Module (ULift.{u} ℤ) (finiteQuotientCohomologyLimit A 2) :=
    Module.DirectLimit.module (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
  change (galoisBrauerLimitMap K L ((finiteQuotientCohomologyEquiv A 2).symm
    (finiteQuotientCohomologyEquiv A 2 (Module.DirectLimit.of (ULift.{u} ℤ) I
      (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x)))).toMul = _
  rw [LinearEquiv.symm_apply_apply,galoisBrauerLimitMap_of]
  rfl

end TruthMines.Core.Algebra.BrauerGroup

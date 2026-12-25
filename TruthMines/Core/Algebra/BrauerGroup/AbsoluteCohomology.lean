/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.BrauerGroup.AbsoluteStageNaturality
public import TruthMines.Core.Algebra.CentralSimple.SeparableSplitting
public import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# The Brauer group of any field is continuous second Galois cohomology

Every central simple algebra splits over a genuine finite Galois
subfield of the separable closure. The finite relative cohomology
isomorphisms agree under actual refinement, and the native continuous
cohomology is the directed limit of the actual finite quotient groups.
The resulting equivalence is the ordinary cohomological Brauer group
comparison, over arbitrary fields including imperfect ones.
-/

@[expose] public noncomputable section

open CategoryTheory Rep groupCohomology
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.CentralSimple.CrossedProduct
open TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
open IntermediateField

namespace TruthMines.Core.Algebra.BrauerGroup

universe u
variable (K : Type u) [Field K]
local notation "G" => SepGal K
local notation "A" => absoluteBrauerUnitRep K
local notation "I" => FiniteQuotientIndex G
local notation "F" => fun (i j : I) (h : i ≤ j) => ModuleCat.Hom.hom (finiteQuotientCohomologyStageMap A 2 i j h)
local instance : DecidableEq I := Classical.decEq _

set_option backward.isDefEq.respectTransparency false

/-- The Brauer class of a genuine finite-stage cocycle, read additively. -/
def absoluteStageBrauerAdd (N : OpenNormalSubgroup G) : H2 (absoluteStageRep N) →+ Additive (_root_.BrauerGroup.{u,u} K) where
  toFun x := Additive.ofMul (relativeBrauerMap ((absoluteStageH2Iso N).hom x)).val
  map_zero' := by
    rw [map_zero,relativeBrauerMap_zero]
    rfl
  map_add' x y := by
    rw [map_add,relativeBrauerMap_add]
    rfl

/-- The map on finite quotient cohomology as a linear map over the
same universe-lifted integers. -/
def absoluteStageBrauerMap (N : OpenNormalSubgroup G) : H2 (absoluteStageRep N) →ₗ[(ULift.{u} ℤ)] Additive (_root_.BrauerGroup.{u,u} K) where
  toFun := absoluteStageBrauerAdd K N
  map_add' := map_add (absoluteStageBrauerAdd K N)
  map_smul' r x := by
    rw [RingHom.id_apply]
    have hr : (r.down : ULift.{u} ℤ) = r := rfl
    rw [← hr,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact map_zsmul (absoluteStageBrauerAdd K N) r.down x

theorem absoluteStageBrauerMap_injective (N : OpenNormalSubgroup G) :
    Function.Injective (absoluteStageBrauerMap K N) := by
  intro x y h
  apply (absoluteStageH2Iso N).toLinearEquiv.injective
  apply relativeBrauerMap_injective (K := K) (L := absoluteFixedField N)
  apply Subtype.ext
  exact congrArg (fun a : Additive (_root_.BrauerGroup.{u,u} K) => Additive.toMul a) h

theorem absoluteStageBrauerMap_naturality {N M : OpenNormalSubgroup G} (h : M ≤ N)
    (x : H2 (absoluteStageRep N)) :
    absoluteStageBrauerMap K M (groupCohomology.map (openNormalTransition N M h : _ →* _)
      (finiteQuotientCoeffTransition A N M h) 2 x) = absoluteStageBrauerMap K N x := by
  change Additive.ofMul (relativeBrauerMap ((absoluteStageH2Iso M).hom _)).val =
    Additive.ofMul (relativeBrauerMap ((absoluteStageH2Iso N).hom x)).val
  rw [absoluteStageH2Iso_naturality h,absoluteFixedFieldBrauer_naturality h]

/-- The genuine directed-limit map to the ground-field Brauer group,
induced by the finite-stage crossed-product maps. -/
def absoluteBrauerLimitMap : finiteQuotientCohomologyLimit A 2 →+ Additive (_root_.BrauerGroup.{u,u} K) :=
  (Module.DirectLimit.lift (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
    (fun i => absoluteStageBrauerMap K (OrderDual.ofDual i))
    (fun i j h x => absoluteStageBrauerMap_naturality K (show OrderDual.ofDual j ≤ OrderDual.ofDual i from h) x)).toAddMonoidHom

@[simp] theorem absoluteBrauerLimitMap_of (i : I) (x : finiteQuotientCohomologyStage A 2 i) :
    absoluteBrauerLimitMap K (Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x) =
      absoluteStageBrauerMap K (OrderDual.ofDual i) x := by
  simp [absoluteBrauerLimitMap]

theorem absoluteBrauerLimitMap_injective : Function.Injective (absoluteBrauerLimitMap K) := by
  intro x y h
  obtain ⟨i,a,b,ha,hb⟩ := Module.DirectLimit.exists_of₂ x y
  rw [← ha,← hb] at h ⊢
  rw [absoluteBrauerLimitMap_of,absoluteBrauerLimitMap_of] at h
  rw [absoluteStageBrauerMap_injective K (OrderDual.ofDual i) h]

/-- Every actual Brauer class occurs at a finite Galois stage of
the separable closure, using the genuine finite splitting theorem. -/
theorem absoluteBrauerLimitMap_surjective : Function.Surjective (absoluteBrauerLimitMap K) := by
  intro x
  obtain ⟨B,hB⟩ := Quotient.exists_rep x.toMul
  obtain ⟨E,hE,hG,n,hn,⟨e⟩⟩ := centralSimple_exists_finiteGalois_splittingField K B
  let : FiniteDimensional K E := hE
  let : IsGalois K E := hG
  let N : OpenNormalSubgroup G := {
    toOpenSubgroup := ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen⟩
    isNormal' := (InfiniteGalois.normal_iff_isGalois E).2 hG }
  have hf : absoluteFixedField N = E := InfiniteGalois.fixedField_fixingSubgroup E
  have hs : brauerBaseChange (K := K) (L := E) x.toMul = 1 := by
    rw [← hB]
    exact (brauerBaseChange_eq_one_iff_split B).2 ⟨n,hn,⟨e⟩⟩
  have hfix : brauerBaseChange (K := K) (L := absoluteFixedField N) x.toMul = 1 := by
    rw [hf]
    exact hs
  let r : relativeBrauerGroup K (absoluteFixedField N) := ⟨x.toMul,hfix⟩
  let : FiniteDimensional K (absoluteFixedField N) := absoluteFixedField_finite N
  obtain ⟨z,hz⟩ := relativeBrauerMap_surjective (K := K) (L := absoluteFixedField N) r
  let i : I := OrderDual.toDual N
  let y : finiteQuotientCohomologyStage A 2 i := (absoluteStageH2Iso N).toLinearEquiv.symm z
  refine ⟨Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i y,?_⟩
  refine (absoluteBrauerLimitMap_of K i y).trans ?_
  change Additive.ofMul (relativeBrauerMap ((absoluteStageH2Iso N).toLinearEquiv y)).val = x
  rw [show (absoluteStageH2Iso N).toLinearEquiv y = z from LinearEquiv.apply_symm_apply _ _,hz]
  rfl

/-- The true directed limit of finite Galois cohomologies is the
actual ground-field Brauer group. -/
def absoluteBrauerLimitEquiv : finiteQuotientCohomologyLimit A 2 ≃+ Additive (_root_.BrauerGroup.{u,u} K) :=
  AddEquiv.ofBijective (absoluteBrauerLimitMap K)
    ⟨absoluteBrauerLimitMap_injective K,absoluteBrauerLimitMap_surjective K⟩

/-- The continuous cohomology comparison, in additive notation. -/
def absoluteBrauerAddEquiv : continuousCohomology 2 (absoluteBrauerUnitTop K) ≃+ Additive (_root_.BrauerGroup.{u,u} K) := by
  letI : Module (ULift.{u} ℤ) ↥(continuousCohomology 2 (absoluteBrauerUnitTop K)) :=
    (continuousCohomology 2 (absoluteBrauerUnitTop K)).toModuleCat.isModule
  letI : Module (ULift.{u} ℤ) (finiteQuotientCohomologyLimit A 2) :=
    Module.DirectLimit.module (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
  exact (finiteQuotientCohomologyEquiv A 2).symm.toAddEquiv.trans (absoluteBrauerLimitEquiv K)

/-- The Stacks Project, Theorem 59.61.6 (03R7): over every field K, its
actual Brauer group is the continuous H² of the actual absolute
Galois group acting on discrete separable-closure units. This is
the inverse of the canonical crossed-product map. -/
def absoluteBrauerH2Equiv : (_root_.BrauerGroup.{u,u} K) ≃* Multiplicative ↥(continuousCohomology 2 (absoluteBrauerUnitTop K)) :=
  AddEquiv.toMultiplicativeRight (absoluteBrauerAddEquiv K).symm

/-- On every actual finite-stage class, the inverse continuous
comparison is its genuine crossed-product Brauer class. -/
theorem absoluteBrauerH2Equiv_symm_stage (i : I) (x : finiteQuotientCohomologyStage A 2 i) :
    (absoluteBrauerH2Equiv K).symm (Multiplicative.ofAdd
      (finiteQuotientCohomologyEquiv A 2 (Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x))) =
        (relativeBrauerMap ((absoluteStageH2Iso (OrderDual.ofDual i)).hom x)).val := by
  let : Module (ULift.{u} ℤ) ↥(continuousCohomology 2 (absoluteBrauerUnitTop K)) :=
    (continuousCohomology 2 (absoluteBrauerUnitTop K)).toModuleCat.isModule
  let : Module (ULift.{u} ℤ) (finiteQuotientCohomologyLimit A 2) :=
    Module.DirectLimit.module (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F
  change Additive.toMul (absoluteBrauerLimitMap K ((finiteQuotientCohomologyEquiv A 2).symm
      (finiteQuotientCohomologyEquiv A 2 (Module.DirectLimit.of (ULift.{u} ℤ) I (fun i : I => (finiteQuotientCohomologyStage A 2 i : Type u)) F i x)))) = _
  rw [LinearEquiv.symm_apply_apply,absoluteBrauerLimitMap_of]
  rfl

end TruthMines.Core.Algebra.BrauerGroup

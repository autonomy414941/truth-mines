/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.RingTheory.FiniteNormalization.AffineNormalization
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Finite normalization of integral schemes locally of finite type over a field
The relative normalization of the genuine generic-point morphism is finite. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.FiniteNormalization
open TruthMines.Core.RingTheory.FiniteNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem finiteClosure_of_equiv {R B L : Type*} [CommRing R] [CommRing B] [CommRing L]
    [Algebra R B] [Algebra R L] (e : B ≃ₐ[R] L)
    [Module.Finite R (integralClosure R L)] : Module.Finite R (integralClosure R B) := by
  let F : integralClosure R L →ₗ[R] integralClosure R B :=
    (e.symm.toLinearMap.comp (integralClosure R L).val.toLinearMap).codRestrict (integralClosure R B).toSubmodule (fun x ↦ x.prop.map e.symm.toAlgHom)
  apply Module.Finite.of_surjective F
  intro y
  exact ⟨⟨e y, y.prop.map e.toAlgHom⟩, Subtype.ext (e.symm_apply_apply y.val)⟩

private theorem finite_fromNormalization_of_charts {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (h : ∀ (U : Y.Opens) (_ : IsAffineOpen U),
      let := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y,U) (integralClosure Γ(Y,U) Γ(X,f ⁻¹ᵁ U))) :
    IsFinite f.fromNormalization where
  finite_app U hU := by
    rw [f.fromNormalization_app hU, CommRingCat.hom_comp]
    apply RingHom.Finite.comp (RingHom.Finite.of_surjective _ (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.surjective)
    let := (f.app U).hom.toAlgebra
    exact RingHom.finite_algebraMap.mpr (h U hU)

private theorem finite_chart {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] (L : Type u)
    [Field L] [Algebra X.functionField L] [FiniteDimensional X.functionField L]
    (U : X.Opens) (hU : IsAffineOpen U) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ X.fromSpecStalk (genericPoint X)
    let := (f.app U).hom.toAlgebra
    Module.Finite Γ(X,U) (integralClosure Γ(X,U) Γ(Spec (CommRingCat.of L),f ⁻¹ᵁ U)) := by
  let u : X.functionField ⟶ CommRingCat.of L := CommRingCat.ofHom (algebraMap X.functionField L)
  let g := Spec.map u
  let f := g ≫ X.fromSpecStalk (genericPoint X)
  let R := Γ(X,U)
  let V := f ⁻¹ᵁ U
  let B := Γ(Spec (CommRingCat.of L),V)
  let : Algebra R B := (f.app U).hom.toAlgebra
  change Module.Finite R (integralClosure R B)
  by_cases un : Nonempty U
  · have hx : genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using un)
    have hv : V = ⊤ := top_le_iff.mp (fun x _ ↦ by
      change f x ∈ U
      have heq : g x = IsLocalRing.closedPoint X.functionField := @Subsingleton.elim (PrimeSpectrum X.functionField) (inferInstance : Subsingleton (PrimeSpectrum X.functionField)) _ _
      change X.fromSpecStalk (genericPoint X) (g x) ∈ U
      rw [heq, Scheme.fromSpecStalk_closedPoint]; exact hx)
    let t := (Spec (CommRingCat.of L)).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
    have : IsIso t := by
      have : IsIso (homOfLE (show V ≤ ⊤ from le_top)) := ⟨⟨homOfLE hv.ge, rfl, rfl⟩⟩
      infer_instance
    let e : B ≅ CommRingCat.of L := (asIso t).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of L)
    let : Algebra R L := (u.hom.comp (X.germToFunctionField U).hom).toAlgebra
    have : IsScalarTower R X.functionField L := IsScalarTower.of_algebraMap_eq (R := R) (S := X.functionField) (A := L) (fun _ ↦ rfl)
    have he : f.app U ≫ e.hom = X.germToFunctionField U ≫ u := by
      rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app hx]
      simp only [Category.assoc]
      rw [g.naturality_assoc]
      change _ ≫ _ ≫ g.appTop ≫ t ≫ inv t ≫ _ = _
      simp [g, Scheme.germToFunctionField]
    let E : B ≃ₐ[R] L := {
      __ := e.commRingCatIsoToRingEquiv
      commutes' := fun r ↦ congrArg (fun h ↦ CommRingCat.Hom.hom h r) he }
    let a := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U (by simp)).hom
    let : Algebra k R := a.toAlgebra
    have : Algebra.FiniteType k R := (s.finiteType_appLE (isAffineOpen_top _) hU (by simp)).comp
      (RingHom.FiniteType.of_surjective _ (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    have := finite_normalization_fraction_field k R X.functionField L
    exact finiteClosure_of_equiv E
  · have hv : V = ⊥ := by
      apply SetLike.ext; intro x
      exact ⟨fun hx ↦ (un ⟨f x,hx⟩).elim, False.elim⟩
    have : Subsingleton B := CommRingCat.subsingleton_of_isTerminal ((Spec (CommRingCat.of L)).sheaf.isTerminalOfEqEmpty hv)
    infer_instance

/-- For every finite extension of the function field, the canonical relative
normalization along its spectrum is finite. The extension may be inseparable. -/
theorem finite_scheme_normalization_in_extension {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] (L : Type u)
    [Field L] [Algebra X.functionField L] [FiniteDimensional X.functionField L] :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫ X.fromSpecStalk (genericPoint X)).fromNormalization :=
  finite_fromNormalization_of_charts _ (finite_chart s L)

/-- The normalization of an integral scheme locally of finite type over any
field in its actual function field is a finite morphism, with no hypotheses
of properness, separatedness, perfectness or global affineness. -/
theorem finite_scheme_normalization {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] :
    IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization := by
  have h := finite_scheme_normalization_in_extension s X.functionField
  change IsFinite (Spec.map (𝟙 X.functionField) ≫ X.fromSpecStalk (genericPoint X)).fromNormalization at h
  let P (f : Spec X.functionField ⟶ X) : Prop := IsFinite f.fromNormalization
  have he : Spec.map (𝟙 X.functionField) ≫ X.fromSpecStalk (genericPoint X) = X.fromSpecStalk (genericPoint X) := by
    rw [Spec.map_id, Category.id_comp]
  exact (congrArg P he).mp h

end TruthMines.Core.AlgebraicGeometry.FiniteNormalization

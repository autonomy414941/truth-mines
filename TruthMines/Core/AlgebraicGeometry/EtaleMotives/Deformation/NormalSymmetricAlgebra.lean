/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeMaps
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # The canonical symmetric algebra presentation of the normal cone -/

open scoped DirectSum
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The first initial form of an element of the ideal of the closed embedding. -/
def normalLinearInitial : I →ₗ[R] normalRing I :=
  (Ideal.Quotient.mkₐ R _).toLinearMap.comp
    (((Polynomial.monomial 1 : R →ₗ[R] Polynomial R).comp I.subtype).codRestrict
      (reesAlgebra I).toSubmodule (fun a ↦ reesAlgebra.monomial_mem.mpr (by simp)))

theorem normalLinearInitial_eq (a : I) :
    normalLinearInitial I a = coneMonomial I 1 ⟨a.val,by simp⟩ := rfl

theorem normalLinearInitial_zero_iff (a : I) :
    normalLinearInitial I a = 0 ↔ a.val ∈ I^2 := by
  rw [normalLinearInitial_eq,← (conormalGrading I).map_eq_zero_iff,conormalGrading_monomial]
  rw [DFinsupp.single_eq_zero,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

def cotangentInitialOverR : I.Cotangent →ₗ[R] normalRing I :=
  Submodule.liftQ _ (normalLinearInitial I) (fun a ha ↦ by
    apply (normalLinearInitial_zero_iff I a).mpr
    apply I.mem_toCotangent_ker.mp
    change (I • ⊤ : Submodule R I).mkQ a = 0
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ha)

instance quotientConeAlgebra : Algebra (R ⧸ I) (normalRing I) where
  smul r x := normalOverCenter I r * x
  algebraMap := normalOverCenter I
  commutes' r x := mul_comm (normalOverCenter I r) x
  smul_def' _ _ := rfl

instance quotientConeTower : IsScalarTower R (R ⧸ I) (normalRing I) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    change algebraMap R (normalRing I) x = normalOverCenter I (Ideal.Quotient.mk I x)
    rfl

/-- The true conormal module maps linearly over the closed centre into degree one. -/
def cotangentInitial : I.Cotangent →ₗ[R ⧸ I] normalRing I where
  __ := (cotangentInitialOverR I).toAddMonoidHom
  map_smul' b x := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
    change cotangentInitialOverR I ((algebraMap R (R ⧸ I) r) • x) = (algebraMap R (R ⧸ I) r) • _
    rw [IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,map_smul]
    rfl

@[simp] theorem cotangentInitial_mk (a : I) :
    cotangentInitial I (I.toCotangent a) = normalLinearInitial I a := rfl

theorem cotangentInitial_injective : Function.Injective (cotangentInitial I) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := I.toCotangent_surjective x
  exact (I.toCotangent_eq_zero a).mpr ((normalLinearInitial_zero_iff I a).mp hx)

def normalSymmetricPresentation : SymmetricAlgebra (R ⧸ I) I.Cotangent →ₐ[R ⧸ I] normalRing I :=
  SymmetricAlgebra.lift (R := R ⧸ I) (M := I.Cotangent) (A := normalRing I) (cotangentInitial I)

@[simp] theorem normalSymmetricPresentation_generator (a : I) :
    normalSymmetricPresentation I (SymmetricAlgebra.ι (R ⧸ I) I.Cotangent (I.toCotangent a)) =
      coneMonomial I 1 ⟨a.val,by simp⟩ := by
  simp [normalSymmetricPresentation,normalLinearInitial_eq]

/-- For every ideal the canonical conormal symmetric algebra surjects onto the full associated
graded algebra. This gives the natural closed cone in the normal linear space, with no
regularity, finite generation or field assumption. -/
theorem normalSymmetricPresentation_surjective : Function.Surjective (normalSymmetricPresentation I) := by
  let F := Ideal.Quotient.mkₐ R (I.map (algebraMap R (reesAlgebra I)))
  let A := (normalSymmetricPresentation I).range.restrictScalars R
  let B := (A.comap F).map (reesAlgebra I).val
  have h : reesAlgebra I ≤ B := by
    rw [← adjoin_monomial_eq_reesAlgebra]
    apply Algebra.adjoin_le
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨Polynomial.monomial 1 a,reesAlgebra.monomial_mem.mpr (by simpa using ha)⟩, ?_,rfl⟩
    exact ⟨SymmetricAlgebra.ι _ _ (I.toCotangent ⟨a,ha⟩),
      normalSymmetricPresentation_generator I ⟨a,ha⟩⟩
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨q,hq,he⟩ := h p.property
  have e : q = p := Subtype.ext he
  subst q
  exact hq

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

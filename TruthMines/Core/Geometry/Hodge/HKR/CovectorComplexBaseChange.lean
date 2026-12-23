module

public import TruthMines.Core.Geometry.Hodge.HKR.CovectorResolution
public import Mathlib.Algebra.Homology.Additive

/-!
# Categorical scalar extension and reduction of the native Koszul complex

The explicit exterior base change intertwines the native module
extension functor. Reducing a covector that lands in the kernel of
scalar extension gives the zero-differential exterior complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings
open TensorProduct TruthMines.Core.Geometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.Geometry.Hodge.Hochschild

universe u

variable {D B V : Type u} [CommRing D] [CommRing B] [Algebra D B] [AddCommGroup V] [Module D V]

/-- Actual categorical extension of scalars written as the usual tensor
product with the given algebra. -/
def extendScalarsTensorIso (M : ModuleCat.{u} D) :
    (ModuleCat.extendScalars (algebraMap D B)).obj M ≅ ModuleCat.of B (B ⊗[D] M) := by
  let X := (ModuleCat.restrictScalars (algebraMap D B)).obj (ModuleCat.of B B)
  letI : Module B X := inferInstanceAs (Module B B)
  letI : IsScalarTower D B X :=
    ⟨fun d b x => by
      change (d • b) * (show B from x) = algebraMap D B d * (b * (show B from x))
      rw [Algebra.smul_def, mul_assoc]⟩
  let e : X ≃ₗ[B] B :=
    { AddEquiv.refl B with map_smul' := fun _ _ => rfl }
  exact (AlgebraTensorModule.congr e (LinearEquiv.refl D M)).toModuleIso

@[simp] theorem extendScalarsTensorIso_tmul (M : ModuleCat.{u} D) (b : B) (m : M) :
    (extendScalarsTensorIso (B := B) M).hom (b ⊗ₜ[D,algebraMap D B] m) = b ⊗ₜ[D] m :=
  rfl

/-- Categorical scalar extension of the regular module identifies with the
target ring via the right tensor unitor. -/
def extendScalarsRegularIso :
    (ModuleCat.extendScalars.{u,u,u} (algebraMap D B)).obj (ModuleCat.of D D) ≅
      ModuleCat.of B B :=
  extendScalarsTensorIso (B := B) (ModuleCat.of D D) ≪≫
    (AlgebraTensorModule.rid D B B).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- The regular-module scalar-extension isomorphism acts by the algebra
map on a unit tensor. -/
theorem extendScalarsRegularIso_one (x : D) :
    (extendScalarsRegularIso (D := D) (B := B)).hom
      ((1 : B) ⊗ₜ[D,algebraMap D B] (show ModuleCat.of D D from x)) = algebraMap D B x := by
  change (AlgebraTensorModule.rid D B B)
    ((extendScalarsTensorIso (B := B) (ModuleCat.of D D)).hom
      ((1 : B) ⊗ₜ[D,algebraMap D B] (show ModuleCat.of D D from x))) = _
  rw [extendScalarsTensorIso_tmul, AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

set_option backward.isDefEq.respectTransparency false in
/-- The extended covector gives the entire scalar-extended Koszul complex. -/
def extendCovectorComplex (f : V →ₗ[D] D) :
    ((ModuleCat.extendScalars (algebraMap D B)).mapHomologicalComplex _).obj
        (covectorComplex f) ≅ covectorComplex (extendCovector B f) := by
  let e (n : ℕ) :=
    extendScalarsTensorIso (B := B) ((covectorComplex f).X n) ≪≫
      (exteriorBaseChange D B V n).toModuleIso
  refine HomologicalComplex.Hom.isoOfComponents e ?_
  intro i j hj
  change j + 1 = i at hj
  subst i
  simp only [Functor.mapHomologicalComplex_obj_d, covectorComplex_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change contract (extendCovector B f) j ((exteriorBaseChange D B V (j + 1))
      ((extendScalarsTensorIso (B := B) ((covectorComplex f).X (j + 1))).hom z)) =
    exteriorBaseChange D B V j ((extendScalarsTensorIso (B := B)
      ((covectorComplex f).X j)).hom ((ModuleCat.extendScalars (algebraMap D B)).map
        (ModuleCat.ofHom (contract f j)) z))
  rw [← exteriorBaseChange_contract]
  congr 1
  change TensorProduct D
    ((ModuleCat.restrictScalars (algebraMap D B)).obj (ModuleCat.of B B))
    (⋀[D]^(j + 1) V) at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    change (AlgebraTensorModule.lTensor B B (contract f j))
          ((extendScalarsTensorIso (B := B) ((covectorComplex f).X (j + 1))).hom.hom (x + y)) =
        (extendScalarsTensorIso (B := B) ((covectorComplex f).X j)).hom.hom
          (((ModuleCat.extendScalars (algebraMap D B)).map
            (ModuleCat.ofHom (contract f j))).hom (x + y))
    rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b v => rfl

/-- The extended covector vanishes after killing its image. -/
theorem extendCovector_eq_zero (f : V →ₗ[D] D) (h : ∀ v, algebraMap D B (f v) = 0) :
    extendCovector B f = 0 := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b v => simp [h v]
  | add x y hx hy => simp [hx, hy]

theorem covectorZero_d (i j : ℕ) : (covectorComplex (0 : V →ₗ[D] D)).d i j = 0 := by
  by_cases h : (ComplexShape.down ℕ).Rel i j
  · change j + 1 = i at h
    subst i
    rw [covectorComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ambientContract (0 : V →ₗ[D] D) x = 0
    have hh := map_zero (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm D V)))
    rw [show ambientContract (0 : V →ₗ[D] D) = 0 from hh]
    rfl
  · exact (covectorComplex (0 : V →ₗ[D] D)).shape _ _ h

end TruthMines.Core.Geometry.Hodge.Hochschild

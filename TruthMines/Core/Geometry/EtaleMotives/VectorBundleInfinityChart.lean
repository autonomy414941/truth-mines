/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveGradedQuotient
public import TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
public import TruthMines.Core.Geometry.EtaleMotives.AugmentedVectorFrames

/-! # The projective hyperplane of a split scalar summand
The closed map on chart schemes is induced by the actual quotient on module
sections. It commutes with restriction even if independently chosen frames
have unrelated coordinates. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.Geometry.EtaleMotives.Projectivization
namespace TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace
universe u
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

/-- The graded algebra homomorphism of symmetric algebras attached to an
arbitrary linear map. No projectivity or choice of bases is used. -/
def linearGraded (f : M →ₗ[R] N) : gradedPiece R M →+*ᵍ gradedPiece R N where
  __ := (SymmetricAlgebra.lift ((ι R N).comp f)).toRingHom
  map_mem := by
    intro n a ha
    let F := SymmetricAlgebra.lift ((ι R N).comp f)
    have H : ((ι R M).range).map F.toLinearMap ≤ (ι R N).range := by
      rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨f v,(SymmetricAlgebra.lift_ι_apply ((ι R N).comp f) v).symm⟩
    have Hn : ((ι R M).range^n).map F.toLinearMap ≤ (ι R N).range^n := by
      rw [Submodule.map_pow _ F]; exact pow_le_pow_left' H n
    exact Hn ⟨a,ha,rfl⟩

@[simp] theorem linearGraded_generator (f : M →ₗ[R] N) (v : M) :
    linearGraded f (ι R M v) = ι R N (f v) := SymmetricAlgebra.lift_ι_apply _ _

@[simp] theorem linearGraded_scalar (f : M →ₗ[R] N) (a : R) :
    linearGraded f (algebraMap R _ a) = algebraMap R _ a := AlgHom.commutes _ _

theorem linearGraded_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Surjective (linearGraded f) := by
  intro z
  induction z using SymmetricAlgebra.induction with
  | algebraMap a => exact ⟨algebraMap R _ a,linearGraded_scalar f a⟩
  | ι x => obtain ⟨v,rfl⟩ := hf x; exact ⟨ι R M v,linearGraded_generator f v⟩
  | mul a b ha hb => obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x*y,map_mul _ _ _⟩
  | add a b ha hb => obtain ⟨x,rfl⟩ := ha; obtain ⟨y,rfl⟩ := hb; exact ⟨x+y,map_add _ _ _⟩

variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ)

abbrev cutLinear (U : X.Opens) : Γ(augmented E,U) →ₗ[Γ(X,U)] Γ(E,U) :=
  ((biprod.fst : augmented E ⟶ E).val.app (op U)).hom

theorem cutLinear_surjective (U : X.Opens) : Function.Surjective (cutLinear E U) := by
  intro z
  refine ⟨(biprod.inl : E ⟶ augmented E).val.app (op U) z,?_⟩
  exact congrArg (fun f : E ⟶ E ↦ f.val.app (op U) z) (biprod.inl_fst (X := E) (Y := SheafOfModules.unit X.ringCatSheaf))

def cutOn (U : FramedAffine E d) :=
  Proj.map (linearGraded (cutLinear E U.val.val))
    (ProjectiveSpace.quotient_irrelevant _ (linearGraded_surjective _ (cutLinear_surjective E U.val.val)))

instance (U : FramedAffine E d) : IsClosedImmersion (cutOn E d U) :=
  ProjectiveSpace.isClosedImmersion_projMap _ (linearGraded_surjective _ (cutLinear_surjective E U.val.val))

theorem cut_chart_commutes {U V : FramedAffine E d} (h : U ≤ V) :
    (chartGraded E d h).comp (linearGraded (cutLinear E V.val.val)) =
      (linearGraded (cutLinear E U.val.val)).comp
        (chartGraded (augmented E) (d+1) (U := augmentOpen E d U) (V := augmentOpen E d V) h) := by
  apply DFunLike.ext
  intro z
  change chartGraded E d h (linearGraded _ z) = linearGraded (cutLinear E U.val.val) (chartGraded (augmented E) (d+1) (U := augmentOpen E d U) (V := augmentOpen E d V) h z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap a =>
    rw [linearGraded_scalar,chart_scalar]
    exact (congrArg (linearGraded (cutLinear E U.val.val)) (chart_scalar (augmented E) (d+1)
      (U := augmentOpen E d U) (V := augmentOpen E d V) h a)).trans (linearGraded_scalar _ _) |>.symm
  | ι v =>
    rw [linearGraded_generator,chart_generator]
    have T := congrArg (linearGraded (cutLinear E U.val.val)) (chart_generator (augmented E) (d+1)
      (U := augmentOpen E d U) (V := augmentOpen E d V) h v)
    apply Eq.trans _ ((T.trans (linearGraded_generator _ _)).symm)
    exact congrArg (ι _ _) (PresheafOfModules.naturality_apply (biprod.fst : augmented E ⟶ E).val
      (homOfLE (show U.val.val ≤ V.val.val from h)).op v).symm
  | mul _ _ ha hb => simp only [map_mul,ha,hb]
  | add _ _ ha hb => simp only [map_add,ha,hb]

end TruthMines.Core.Geometry.EtaleMotives.VectorTotalSpace

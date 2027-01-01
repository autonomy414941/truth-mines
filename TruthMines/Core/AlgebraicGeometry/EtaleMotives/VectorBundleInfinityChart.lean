/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGradedQuotient
public import TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AugmentedVectorFrames

/-! # The projective hyperplane of a split scalar summand
The closed map on chart schemes is induced by the actual quotient on module
sections. It commutes with restriction even if independently chosen frames
have unrelated coordinates. -/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SymmetricAlgebra
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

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

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace

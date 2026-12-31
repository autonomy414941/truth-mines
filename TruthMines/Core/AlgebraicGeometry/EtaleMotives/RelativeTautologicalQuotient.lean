/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeTautologicalSections
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ModuleSectionPullback

/-! # The universal degree-one map on the genuine projectivization

This map is constructed on the relative scheme from its sheaf of vectors. Its
affine formula is independent of frames: the vector is its own symmetric
degree-one section. -/

open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionModule)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry SymmetricAlgebra TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative
universe u
variable {X : Scheme.{u}} (E : X.Modules) (d : ℕ) (he : HasLocalFrames E d)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev frameDomain (U : FramedAffine E d) : X.Opens := U.val.val

abbrev twistDirectImage := (Scheme.Modules.pushforward (projection E d he)).obj (twist E d he 1)

def basisTransformation : (inducedFunctor (frameDomain E d)).op ⋙ E.presheaf ⟶
    (inducedFunctor (frameDomain E d)).op ⋙ (twistDirectImage E d he).presheaf where
  app U := basisComponent E d he U.unop
  naturality {U V} f := by
    apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro z
    exact (basisComponent_restrict E d he (U := U.unop) (V := V.unop) (leOfHom f.unop.hom) z).symm

/-- Sending actual sections to their homogeneous linear functions. -/
def tautologicalAdjoint : E ⟶ twistDirectImage E d he :=
  ChartDescent.moduleMapOfBasis (frameDomain E d) (isBasis_framedAffines E d he) E (twistDirectImage E d he)
    (basisTransformation E d he) (basisComponent_smul E d he)

theorem tautologicalAdjoint_app (U : FramedAffine E d) :
    (tautologicalAdjoint E d he).app U.val.val = basisComponent E d he U :=
  ChartDescent.moduleMapOfBasis_app (frameDomain E d) (isBasis_framedAffines E d he) E
    (twistDirectImage E d he) (basisTransformation E d he) (basisComponent_smul E d he) U

/-- The tautological morphism from the pullback of the given locally free sheaf,
in the quotient convention for projectivization. -/
def tautologicalQuotient : (Scheme.Modules.pullback (projection E d he)).obj E ⟶ twist E d he 1 :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (projection E d he)).homEquiv _ _).symm
    (tautologicalAdjoint E d he)

theorem tautologicalQuotient_section (U : FramedAffine E d) (v : sectionModule E d U) :
    (tautologicalQuotient E d he).app (vertical E d he U)
      (pullModuleSection (projection E d he) E U.val.val v) = basisComponent E d he U v := by
  let π := projection E d he
  let adj := Scheme.Modules.pullbackPushforwardAdjunction π
  have h : adj.unit.app E ≫ (Scheme.Modules.pushforward π).map (tautologicalQuotient E d he) =
      tautologicalAdjoint E d he := (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  exact (congrArg (fun f : E ⟶ twistDirectImage E d he ↦ f.app U.val.val v) h).trans
    (congrArg (fun g : sectionModule E d U ⟶ Γ(twistDirectImage E d he,U.val.val) ↦ g v)
      (tautologicalAdjoint_app E d he U))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Relative

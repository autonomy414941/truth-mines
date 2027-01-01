/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorBaseChangeCover
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackBasis
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeProjectivization

/-! # Affine comparison for projectivization along an arbitrary morphism

On compatible affine opens the map of symmetric algebras sends a generator
to the pullback of that very section, independently of the frames used
to prove that Proj is Cartesian. These maps commute with refinement.
-/
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (localBasis chartGraded chart_scalar chart_generator)
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry SymmetricAlgebra HomogeneousIdeal
open TruthMines.Core.Algebra.SymmetricGrading
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase
universe u
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {E : Y.Modules} {d : ℕ}
set_option backward.isDefEq.respectTransparency false

abbrev Pair.scalar (A : Pair f E d) := (f.appLE A.target.val.val A.source.val A.property).hom

def Pair.graded (A : Pair f E d) :
    gradedPiece Γ(Y,A.target.val.val) Γ(E,A.target.val.val) →+*ᵍ
      gradedPiece Γ(X,A.source.val) Γ((Scheme.Modules.pullback f).obj E,A.source.val) :=
  framedGraded A.scalar (localBasis E d (le_refl A.target))
    ((pulledSectionBasis f A.target.property.choose_spec.2.some A.target.property.choose_spec.1
      A.property).reindex Equiv.ulift.symm)

@[simp] theorem Pair.graded_scalar (A : Pair f E d) (r : Γ(Y,A.target.val.val)) :
    A.graded (algebraMap Γ(Y,A.target.val.val) _ r) =
      algebraMap Γ(X,A.source.val) _ (A.scalar r) := framedGraded_scalar ..

@[simp] theorem Pair.graded_generator (A : Pair f E d) (m : Γ(E,A.target.val.val)) :
    A.graded (ι _ _ m) = ι _ _ (pullSections f A.target.val.val A.source.val A.property m) := by
  apply framedGraded_generator
  intro i
  simp only [localBasis,Module.Basis.reindex_apply,pulledSectionBasis_apply]

theorem Pair.irrelevant (A : Pair f E d) : irrelevant _ ≤ (irrelevant _).map A.graded :=
  framedGraded_irrelevant ..

def Pair.chartMap (A : Pair f E d) : affineProjectivization Γ(X,A.source.val) Γ((Scheme.Modules.pullback f).obj E,A.source.val) ⟶
    affineProjectivization Γ(Y,A.target.val.val) Γ(E,A.target.val.val) :=
  Proj.map A.graded A.irrelevant

private theorem pairBase (A : Pair f E d) :
    Spec.map (f.appLE _ _ A.property) ≫ A.target.val.property.isoSpec.inv =
    A.source.property.isoSpec.inv ≫ f.resLE _ _ A.property := by
  apply (cancel_mono A.target.val.val.ι).mp
  rw [Category.assoc,Category.assoc,Scheme.Hom.resLE_comp_ι]
  exact IsAffineOpen.SpecMap_appLE_fromSpec f A.target.val.property A.source.property A.property

theorem Pair.chartCartesian (A : Pair f E d) :
    IsPullback A.chartMap (Relative.localProjection _ d A.framed) (Relative.localProjection E d A.target)
      (f.resLE _ _ A.property) := by
  have H := framedMap_cartesian A.scalar (localBasis E d (le_refl A.target))
    ((pulledSectionBasis f A.target.property.choose_spec.2.some A.target.property.choose_spec.1
      A.property).reindex Equiv.ulift.symm)
  apply H.of_iso (Iso.refl _) (Iso.refl _) A.source.property.isoSpec.symm A.target.val.property.isoSpec.symm
  · simp; rfl
  · simp
  · simp
  · exact pairBase A

theorem Pair.graded_refine {A B : Pair f E d} (h : A ≤ B) :
    A.graded.comp (chartGraded E d (show A.target ≤ B.target from h.2)) =
      (chartGraded _ d (show A.framed ≤ B.framed from h.1)).comp B.graded := by
  apply DFunLike.ext
  intro z
  change A.graded (chartGraded E d (U:=A.target) (V:=B.target) (show A.target ≤ B.target from h.2) z) =
    chartGraded ((Scheme.Modules.pullback f).obj E) d (U:=A.framed) (V:=B.framed) (show A.framed ≤ B.framed from h.1) (B.graded z)
  induction z using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [chart_scalar,Pair.graded_scalar,Pair.graded_scalar,chart_scalar]
    congr 1
    exact congrArg (fun m : Γ(Y,B.target.val.val) ⟶ Γ(X,A.source.val) ↦ m r)
      ((f.map_appLE A.property (homOfLE (show A.target.val.val ≤ B.target.val.val from h.2)).op).trans
        (f.appLE_map B.property (homOfLE (show A.source.val ≤ B.source.val from h.1)).op).symm)
  | ι m =>
    rw [chart_generator,Pair.graded_generator,Pair.graded_generator,chart_generator]
    congr 1
    change ((Scheme.Modules.pullback f).obj E).presheaf.map _ (pullModuleSection f E _
        (E.presheaf.map _ m)) =
      ((Scheme.Modules.pullback f).obj E).presheaf.map _
        (((Scheme.Modules.pullback f).obj E).presheaf.map _ (pullModuleSection f E _ m))
    rw [pullModuleSection_restrict]
    simp only [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  | add _ _ ha hb => simp [map_add,ha,hb]
  | mul _ _ ha hb => simp [map_mul,ha,hb]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChangeBase

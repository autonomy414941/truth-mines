/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PuncturedDoubleCut

/-! # Double cuts in an arbitrary grading of the same closed support -/
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
universe u
variable {X Y T : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
  [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian T]
variable (j : T ⟶ X) [IsClosedImmersion j] (δ : CycleDimensionFunction X)
  (η : CycleDimensionFunction T) (hj : ∀ z,δ.dim (j z) = η.dim z)

def normalizedDoubleCut (a b : Γ(X,⊤)) (n : ℤ) :
    degreeCycles δ (n+1+1) →+ ChowGroup η n :=
  (QuotientAddGroup.mk' _).comp ((restrictGraded η δ n ⟨j,j.isClosedEmbedding.injective⟩ hj).comp
    ((gradedScalarCut a δ n).comp (gradedScalarCut b δ (n+1))))

theorem regrade_supportedDoubleCut (i : T ⟶ X) [IsClosedImmersion i]
    (hij : i=j) (hη : δ.onClosed i = η) (a b : Γ(X,⊤)) (n : ℤ) (v : degreeCycles δ (n+1+1)) :
    specializationChowRegrade hη n (supportedDoubleCut i a b δ n v) =
      normalizedDoubleCut j δ η hj a b n v := by subst j; subst η; rfl

variable (i : Y ⟶ X) [IsClosedImmersion i] (e : Y ≅ T) (he : e.hom ≫ j = i)

def normalizedClosedTransport (n : ℤ) : ChowGroup (δ.onClosed i) n →+ ChowGroup η n :=
  closedChowPushCompatible e.hom (δ.onClosed i) η n (fun y ↦ (hj (e.hom y)).symm.trans
    (congrArg δ.dim (congrArg (fun m : Y ⟶ X ↦ m y) he)))

theorem normalizedClosedTransport_cut (a b : Γ(X,⊤)) (n : ℤ) (v : degreeCycles δ (n+1+1)) :
    normalizedClosedTransport j δ η hj i e he n (supportedDoubleCut i a b δ n v) =
      normalizedDoubleCut j δ η hj a b n v := by
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences η n))
  apply Subtype.ext
  let H : Y ↪ T := ⟨e.hom,e.hom.injective⟩
  let I : Y ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let J : T ↪ X := ⟨j,j.isClosedEmbedding.injective⟩
  let C := scalarCut a (scalarCut b v.val)
  change cycleExtend H (cycleRestrict I C) = cycleRestrict J C
  ext z
  obtain ⟨y,rfl⟩ := e.hom.surjective z
  change cycleExtend H _ (H y) = C (j (e.hom y))
  rw [cycleExtend_apply_image,show j (e.hom y) = i y from congrArg (fun m : Y ⟶ X ↦ m y) he]
  rfl
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

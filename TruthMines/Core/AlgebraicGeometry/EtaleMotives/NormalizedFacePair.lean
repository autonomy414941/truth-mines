/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalizedDoubleCut
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PresentedDoubleCap

/-! # Two presented supported Chow maps in an intrinsic target grading -/
open _root_.AlgebraicGeometry CategoryTheory
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {X D E : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian D] [_root_.AlgebraicGeometry.IsNoetherian E]
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : Γ(X,⊤)) (i : D ⟶ X) [IsClosedImmersion i]
  (e : sectionZeroScheme scalarLineRankOne (scalarLineSection t) ≅ D)
  (he : e.hom ≫ i = sectionZeroImmersion scalarLineRankOne (scalarLineSection t))
  (a : Γ(X,⊤)) (l : E ⟶ D) [IsClosedImmersion l]
  (e' : sectionZeroScheme scalarLineRankOne (scalarLineSection (i.appTop a)) ≅ E)
  (he' : e'.hom ≫ l = sectionZeroImmersion scalarLineRankOne (scalarLineSection (i.appTop a)))
  (δ : CycleDimensionFunction X) (η : CycleDimensionFunction E) (hη : (δ.onClosed i).onClosed l = η)

/-- The literal composition of the two cuts, followed by the chosen grading
identification. Taking normal forms in this generality avoids unfolding the
category or the residue-field maps of any particular deformation. -/
def normalizedFacePair (n : ℤ) : ChowGroup δ (n+1+1) →+ ChowGroup η n :=
  (specializationChowRegrade hη n).comp
    ((presentedPrincipalCap (i ≫ s) (i.appTop a) l e' he' (δ.onClosed i) n).comp
      (presentedPrincipalCap s t i e he δ (n+1)))

theorem normalizedFacePair_mk (j : E ⟶ X) [IsClosedImmersion j] (hj : ∀ y,δ.dim (j y) = η.dim y)
    (hl : l ≫ i = j) (n : ℤ) (v : degreeCycles δ (n+1+1)) :
    normalizedFacePair s t i e he a l e' he' δ η hη n (QuotientAddGroup.mk v) =
      normalizedDoubleCut j δ η hj a t n v :=
  (congrArg (specializationChowRegrade hη n) (presentedDoubleCap_mk s t i e he a l e' he' δ n v)).trans
    (regrade_supportedDoubleCut j δ η hj (l ≫ i) hl hη a t n v)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

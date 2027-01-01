/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PresentedPrincipalCap

/-! # Conjugating supported scalar Chow maps to actual closed presentations
The input is an isomorphism over the ambient scheme, not an intersection
formula. Its evaluation on graded cycle representatives is intrinsic. -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty
variable {k : Type u} [Field k]
variable {X D : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian D]
variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (t : Γ(X,⊤)) (i : D ⟶ X) [IsClosedImmersion i]
local notation "Z₀" => sectionZeroScheme scalarLineRankOne (scalarLineSection t)
local notation "j₀" => sectionZeroImmersion scalarLineRankOne (scalarLineSection t)
local instance : _root_.AlgebraicGeometry.IsNoetherian (Z₀) := noetherian_of_immersion (j₀)
variable (e : sectionZeroScheme scalarLineRankOne (scalarLineSection t) ≅ D)
  (he : e.hom ≫ i = sectionZeroImmersion scalarLineRankOne (scalarLineSection t))


include he in
/-- Forgetting the presentation of the zero scheme does not change its
underlying supported cycle. -/
theorem scalarCut_presented_restrict (c : AlgebraicCycle X ℤ) :
    let B : D ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
    cycleExtend B (cycleRestrict B (scalarCut t c)) = scalarCut t c := by
  let H : _ ↪ X := ⟨j₀,(j₀).isClosedEmbedding.injective⟩
  let C := scalarCut t c
  have hC : cycleExtend H (cycleRestrict H C) = C := scalarCut_extend_restrict t c
  apply cycleExtend_restrict_of_support
  intro x hx
  by_contra hn
  have hbad : x ∉ Set.range H := by
    rintro ⟨v,rfl⟩
    exact hn ⟨e.hom v,congrArg (fun m : Z₀ ⟶ X ↦ m v) he⟩
  have hzero := cycleExtend_apply_outside H (cycleRestrict H C) hbad
  exact hx ((congrArg (fun z : AlgebraicCycle X ℤ ↦ z x) hC).symm.trans hzero)

/-- The actual cut on a face after the cut defining that face is represented
by restriction of the twice-cut ambient cycle into the actual corner. -/
theorem presentedDoubleCap_mk {E : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian E]
    (a : Γ(X,⊤)) (l : E ⟶ D) [IsClosedImmersion l]
    (e' : sectionZeroScheme scalarLineRankOne (scalarLineSection (i.appTop a)) ≅ E)
    (he' : e'.hom ≫ l = sectionZeroImmersion scalarLineRankOne (scalarLineSection (i.appTop a)))
    (δ : CycleDimensionFunction X) (n : ℤ) (c : degreeCycles δ (n+1+1)) :
    presentedPrincipalCap (i ≫ s) (i.appTop a) l e' he' (δ.onClosed i) n
        (presentedPrincipalCap s t i e he δ (n+1) (QuotientAddGroup.mk c)) =
      supportedDoubleCut (l ≫ i) a t δ n c := by
  rw [presentedPrincipalCap_mk,presentedPrincipalCap_mk]
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences (δ.onClosed (l ≫ i)) n))
  apply Subtype.ext
  let B : D ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
  let L : E ↪ D := ⟨l,l.isClosedEmbedding.injective⟩
  let J : E ↪ X := ⟨l ≫ i,(l ≫ i).isClosedEmbedding.injective⟩
  let C := scalarCut t c.val
  change cycleRestrict L (scalarCut (i.appTop a) (cycleRestrict B C)) = cycleRestrict J (scalarCut a C)
  have hC : cycleExtend B (cycleRestrict B C) = C := scalarCut_presented_restrict t i e he c.val
  have ha : scalarCut a C = cycleExtend B (scalarCut (i.appTop a) (cycleRestrict B C)) := by
    conv_lhs => rw [←hC]
    exact scalarCut_closed i a _
  rw [ha]
  ext z
  change _ = cycleExtend B _ (B (L z))
  rw [cycleExtend_apply_image]
  rfl

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame

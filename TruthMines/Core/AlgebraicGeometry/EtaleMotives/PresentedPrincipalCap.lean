/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrincipalChowInterchange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ScalarCutFlat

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

def presentedPrincipalCap (δ : CycleDimensionFunction X) (n : ℤ) :
    ChowGroup δ (n+1) →+ ChowGroup (δ.onClosed i) n :=
  (closedChowPushCompatible e.hom (δ.onClosed (j₀)) (δ.onClosed i) n
    (fun z ↦ by
      change δ.dim (i (e.hom z)) = δ.dim ((j₀) z)
      exact congrArg δ.dim (congrArg (fun m : Z₀ ⟶ X ↦ m z) he))).comp (principalSupportChowCap t s δ n)

theorem presentedPrincipalCap_mk (δ : CycleDimensionFunction X) (n : ℤ) (c : degreeCycles δ (n+1)) :
    presentedPrincipalCap s t i e he δ n (QuotientAddGroup.mk c) =
      QuotientAddGroup.mk (restrictGraded (δ.onClosed i) δ n ⟨i,i.isClosedEmbedding.injective⟩
        (fun _ ↦ rfl) (gradedScalarCut t δ n c)) := by
  unfold presentedPrincipalCap
  simp only [AddMonoidHom.comp_apply,principalSupportChowCap_mk,scalarSupportCap_representation]
  apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences (δ.onClosed i) n))
  apply Subtype.ext
  let H : Z₀ ↪ D := ⟨e.hom,e.hom.injective⟩
  let C := scalarCut t c.val
  change cycleExtend H (cycleRestrict ⟨j₀,(j₀).isClosedEmbedding.injective⟩ C) = cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ C
  ext z
  obtain ⟨w,rfl⟩ := e.hom.surjective z
  change cycleExtend H _ (H w) = C (i (e.hom w))
  rw [cycleExtend_apply_image,show i (e.hom w) = (j₀) w from congrArg (fun m : Z₀ ⟶ X ↦ m w) he]
  rfl

private theorem fiberPullCycle_open_eq {U : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U]
    (f : U ⟶ X) [IsOpenImmersion f] (c : AlgebraicCycle X ℤ) :
    fiberPullCycle f c = cycleRestrict ⟨f,f.isOpenEmbedding.injective⟩ c := by
  ext u; exact fiberPullCycle_apply_open f c u

include s in
theorem scalarCut_open {U : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian U]
    (f : U ⟶ X) [IsOpenImmersion f] (c : AlgebraicCycle X ℤ) :
    cycleRestrict ⟨f,f.isOpenEmbedding.injective⟩ (scalarCut t c) =
      scalarCut (f.appTop t) (cycleRestrict ⟨f,f.isOpenEmbedding.injective⟩ c) := by
  rw [←fiberPullCycle_open_eq,←fiberPullCycle_open_eq]
  exact scalarCut_flat f s (ChowPush.quasiFinite_pureDimension_zero f) t c

/-- Compatibility with restriction to an open chart in both the ambient
scheme and the true support. It is an identity in the Chow group of the
restricted support, not after forgetting it. -/
theorem presentedPrincipalCap_open {U E : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian E]
    (f : U ⟶ X) [IsOpenImmersion f] (g : E ⟶ D) [IsOpenImmersion g]
    (l : E ⟶ U) [IsClosedImmersion l] (hw : g ≫ i = l ≫ f)
    (e' : sectionZeroScheme scalarLineRankOne (scalarLineSection (f.appTop t)) ≅ E)
    (he' : e'.hom ≫ l = sectionZeroImmersion scalarLineRankOne (scalarLineSection (f.appTop t)))
    (δ : CycleDimensionFunction X) (n : ℤ) (x : ChowGroup δ (n+1)) :
    openChowRestrictCompatible g (δ.onClosed i) ((δ.onOpen f).onClosed l) n
      (fun z ↦ congrArg (fun m : E ⟶ X ↦ δ.dim (m z)) hw) (presentedPrincipalCap s t i e he δ n x) =
    presentedPrincipalCap (f ≫ s) (f.appTop t) l e' he' (δ.onOpen f) n (openChowRestrict f δ (n+1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [presentedPrincipalCap_mk]
    change QuotientAddGroup.mk _ = presentedPrincipalCap _ _ _ _ _ _ _ (QuotientAddGroup.mk _)
    rw [presentedPrincipalCap_mk]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences ((δ.onOpen f).onClosed l) n))
    apply Subtype.ext
    change cycleRestrict ⟨g,g.isOpenEmbedding.injective⟩
      (cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (scalarCut t c.val)) =
      cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩
        (scalarCut (f.appTop t) (cycleRestrict ⟨f,f.isOpenEmbedding.injective⟩ c.val))
    rw [←scalarCut_open s t f]
    ext z
    exact congrArg (fun m : E ⟶ X ↦ (scalarCut t c.val) (m z)) hw

/-- Closed push commutes with a presented principal cap, already in the actual
support via the genuine closed Cartesian square. -/
theorem presentedPrincipalCap_closed {Y E : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian E]
    (f : Y ⟶ X) [IsClosedImmersion f] (g : E ⟶ D) [IsClosedImmersion g]
    (l : E ⟶ Y) [IsClosedImmersion l] (sq : CategoryTheory.IsPullback l g f i)
    (e' : sectionZeroScheme scalarLineRankOne (scalarLineSection (f.appTop t)) ≅ E)
    (he' : e'.hom ≫ l = sectionZeroImmersion scalarLineRankOne (scalarLineSection (f.appTop t)))
    (δ : CycleDimensionFunction X) (n : ℤ) (x : ChowGroup (δ.onClosed f) (n+1)) :
    presentedPrincipalCap s t i e he δ n (closedChowPush f δ (n+1) x) =
    closedChowPushCompatible g ((δ.onClosed f).onClosed l) (δ.onClosed i) n
      (fun z ↦ congrArg (fun m : E ⟶ X ↦ δ.dim (m z)) sq.w.symm)
      (presentedPrincipalCap (f ≫ s) (f.appTop t) l e' he' (δ.onClosed f) n x) := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    rw [presentedPrincipalCap_mk]
    change presentedPrincipalCap _ _ _ _ _ _ _ (QuotientAddGroup.mk _) = QuotientAddGroup.mk _
    rw [presentedPrincipalCap_mk]
    apply congrArg (QuotientAddGroup.mk (s := rationalEquivalences (δ.onClosed i) n))
    apply Subtype.ext
    change cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (scalarCut t (cycleExtend ⟨f,f.isClosedEmbedding.injective⟩ c.val)) =
      cycleExtend ⟨g,g.isClosedEmbedding.injective⟩ (cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩ (scalarCut (f.appTop t) c.val))
    rw [scalarCut_closed]
    exact cycleRestrict_extend_closed_square sq _

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
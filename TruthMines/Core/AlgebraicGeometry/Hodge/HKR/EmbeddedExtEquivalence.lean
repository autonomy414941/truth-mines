module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DiagonalEnvelopeEpi
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalExt

/-! # Actual Ext groups across a flat ringed subspace

Direct image along a closed embedding with unchanged or localized stalk
coefficients identifies Ext of arbitrary modules in every degree. In
particular this compares Ext of diagonal modules on the geometric square
with Ext on its ring of inverse-image germs and on the tensor envelope. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{u}}

/-- The canonical Ext comparison for a closed topological embedding whose
coefficient maps are flat epimorphisms at the stalks (not necessarily isomorphisms). -/
def flatClosedDirectImageExt (f : X ⟶ Y) {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (hf : Topology.IsClosedEmbedding f)
    (hflat : ∀ x : X, (coefficientStalkMap f g x).hom.Flat)
    (hepi : ∀ x : X, Epi (coefficientStalkMap f g x))
    (M N : ringModules S) (i : ℕ) :
    Abelian.Ext.{u} ((coefficientPushforward f g).obj M) ((coefficientPushforward f g).obj N) i ≃+
      Abelian.Ext.{u} M N i := by
  let F := coefficientPullback f g
  let G := coefficientPushforward f g
  let A : F ⊣ G := SheafOfModules.pullbackPushforwardAdjunction _
  have : IsIso (A.counit.app M) := moduleEmbeddedCounit_isIso f g hf.isInducing
    (fun x => by have := hepi x; exact restrictScalars_full_of_epi _) M
  let e : F.obj (G.obj M) ≅ M := asIso (A.counit.app M)
  exact (flatClosedRingedExtEquiv f g hf hflat (G.obj M) N i).symm.trans
    (((Abelian.extFunctor (C := ringModules S) i).mapIso e.symm.op).app N).addCommGroupIsoToAddEquiv

/-- All diagonal-germ Ext can be computed over the tensor envelope, on
the actual restricted modules, even without smoothness or separation. -/
def geometricEnvelopeExt {X S : Scheme.{u}} (R : CommRingCat.{u}) (e : Spec R ≅ S) (f : X ⟶ S)
    (M N : ringModules (inverseImageStructureRing (pullback.diagonal f))) (i : ℕ) :
    let g := scalarMapOverId (envelopeToDiagonalGerms f)
    Abelian.Ext.{u} ((coefficientPushforward (𝟙 (X : TopCat)) g).obj M)
        ((coefficientPushforward (𝟙 (X : TopCat)) g).obj N) i ≃+ Abelian.Ext.{u} M N i := by
  intro g
  apply flatClosedDirectImageExt
  · exact Topology.IsClosedEmbedding.id
  · intro x
    rw [coefficientStalkMap_id]
    exact (geometricEnvelope_stalk_flat_epi R e f x).1
  · intro x
    rw [coefficientStalkMap_id]
    exact (geometricEnvelope_stalk_flat_epi R e f x).2

/-- With inverse-image coefficients on a closed scheme subspace,
passing to the ambient module category preserves all Ext groups. -/
def schemeClosedGermExt {X Y : Scheme.{u}} (s : X ⟶ Y) [IsClosedImmersion s]
    (M N : ringModules (inverseImageStructureRing s)) (i : ℕ) :
    let g := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf
    Abelian.Ext.{u} ((coefficientPushforward s.base g).obj M) ((coefficientPushforward s.base g).obj N) i ≃+
      Abelian.Ext.{u} M N i := by
  intro g
  apply flatClosedDirectImageExt
  · exact s.isClosedEmbedding
  · intro x
    change ((stalkFunctor CommRingCat (s x)).map _ ≫
      stalkPushforward CommRingCat s.base (inverseImageStructureRing s).obj x).hom.Flat
    rw [← inverseImageStructureRingStalkIso_hom]
    exact RingHom.Flat.of_bijective ((inverseImageStructureRingStalkIso s x).commRingCatIsoToRingEquiv.bijective)
  · intro x
    change Epi ((stalkFunctor CommRingCat (s x)).map _ ≫
      stalkPushforward CommRingCat s.base (inverseImageStructureRing s).obj x)
    rw [← inverseImageStructureRingStalkIso_hom]
    infer_instance

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

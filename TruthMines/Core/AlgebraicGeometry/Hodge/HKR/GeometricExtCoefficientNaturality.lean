module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricDiagonalChangeOfRings

/-! # Coefficient maps in the geometric change of rings -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf CategoryTheory.Abelian
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

/-- Changing the first Ext argument by an isomorphism commutes with postcomposition. -/
theorem extChangeFirst_natural {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A B M N : C} (e : A ≅ B) (g : M ⟶ N) (j : ℕ) (y : Ext.{w} B M j) :
    (((extFunctor.{w} (C := C) j).mapIso e.op).app N).addCommGroupIsoToAddEquiv
      (y.comp (Ext.mk₀ g) (add_zero j)) =
    ((((extFunctor.{w} (C := C) j).mapIso e.op).app M).addCommGroupIsoToAddEquiv y).comp
      (Ext.mk₀ g) (add_zero j) := by
  change (Ext.mk₀ e.hom).comp (y.comp (Ext.mk₀ g) (add_zero j)) (zero_add j) =
    ((Ext.mk₀ e.hom).comp y (zero_add j)).comp (Ext.mk₀ g) (add_zero j)
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ _).symm

/-- Changing the second Ext argument along a commuting square of isomorphisms commutes with postcomposition. -/
theorem extChangeSecond_natural {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A B B' D D' : C} (b : B ≅ B') (d : D ≅ D') (g : B ⟶ D) (g' : B' ⟶ D')
    (h : g ≫ d.hom = b.hom ≫ g') (j : ℕ) (y : Ext.{w} A B j) :
    ((extFunctorObj.{w} A j).mapIso d).addCommGroupIsoToAddEquiv (y.comp (Ext.mk₀ g) (add_zero j)) =
    (((extFunctorObj.{w} A j).mapIso b).addCommGroupIsoToAddEquiv y).comp (Ext.mk₀ g') (add_zero j) := by
  change (y.comp (Ext.mk₀ g) (add_zero j)).comp (Ext.mk₀ d.hom) (add_zero j) =
    (y.comp (Ext.mk₀ b.hom) (add_zero j)).comp (Ext.mk₀ g') (add_zero j)
  simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

variable {X Y : TopCat.{u}} (f : X ⟶ Y) {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (hf : Topology.IsClosedEmbedding f)
    (hflat : ∀ x : X, (coefficientStalkMap f g x).hom.Flat)
    (hepi : ∀ x : X, Epi (coefficientStalkMap f g x))

/-- The exact closed-subspace comparison is covariant in arbitrary
coefficients. It is enough that the stalk maps be flat epimorphisms. -/
theorem flatClosedDirectImageExt_postcomp (M : ringModules S) {N N' : ringModules S}
    (k : N ⟶ N') (i : ℕ)
    (x : Ext.{u} ((coefficientPushforward f g).obj M) ((coefficientPushforward f g).obj N) i) :
    flatClosedDirectImageExt f g hf hflat hepi M N' i
      (x.comp (Ext.mk₀ ((coefficientPushforward f g).map k)) (add_zero i)) =
      (flatClosedDirectImageExt f g hf hflat hepi M N i x).comp (Ext.mk₀ k) (add_zero i) := by
  unfold flatClosedDirectImageExt flatClosedRingedExtEquiv
  simp only [AddEquiv.trans_apply, Adjunction.extEquiv_symm_naturality_right₀]
  apply extChangeFirst_natural

private theorem geometricEnvelopeExt_postcomp {X S : Scheme.{u}}
    (R : CommRingCat.{u}) (eS : Spec R ≅ S) (f : X ⟶ S)
    (M : ringModules (inverseImageStructureRing (pullback.diagonal f)))
    {N N' : ringModules (inverseImageStructureRing (pullback.diagonal f))}
    (k : N ⟶ N') (i : ℕ) :
    let G := coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))
    ∀ y : Ext.{u} (G.obj M) (G.obj N) i,
      geometricEnvelopeExt R eS f M N' i (y.comp (Ext.mk₀ (G.map k)) (add_zero i)) =
        (geometricEnvelopeExt R eS f M N i y).comp (Ext.mk₀ k) (add_zero i) := by
  intro G y
  unfold geometricEnvelopeExt
  exact flatClosedDirectImageExt_postcomp _ _ _ _ _ M k i y

/-- The native Hochschild Ext changes to tensor-envelope Ext naturally in
the coefficient sheaf. The pushforward on both sides is the original one. -/
theorem geometricDiagonalExtOverEnvelope_postcomp {X S : Scheme.{u}}
    (R : CommRingCat.{u}) (eS : Spec R ≅ S) (f : X ⟶ S) [IsSeparated f]
    (M : X.Modules) {N N' : X.Modules} (k : N ⟶ N') (i : ℕ)
    (x : Ext.{u} ((diagonalPushforward f).obj M) ((diagonalPushforward f).obj N) i) :
    geometricDiagonalExtOverEnvelope R eS f M N' i
      (x.comp (Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) =
      (geometricDiagonalExtOverEnvelope R eS f M N i x).comp
        (Ext.mk₀ ((envelopeRestriction f).map k)) (add_zero i) := by
  let s := pullback.diagonal f
  let G := coefficientPushforward s.base
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf)
  let b := schemeGermPushIso s
  let D := Abelian.extFunctor (C := (pullback f f).Modules) i
  let T := (germRestriction s).obj M
  let r := (germRestriction s).map k
  let bM := (b.app M).symm
  let t (L : X.Modules) (v : Ext.{u} ((diagonalPushforward f).obj M) ((diagonalPushforward f).obj L) i) :=
    (((D.obj (op (G.obj T))).mapIso (b.app L).symm).addCommGroupIsoToAddEquiv)
      ((((D.mapIso bM.symm.op).app ((diagonalPushforward f).obj L)).addCommGroupIsoToAddEquiv) v)
  have ht : t N' (x.comp (Ext.mk₀ ((diagonalPushforward f).map k)) (add_zero i)) =
      (t N x).comp (Ext.mk₀ (G.map r)) (add_zero i) := by
    dsimp only [t]
    rw [extChangeFirst_natural]
    exact extChangeSecond_natural (b.app N).symm (b.app N').symm _ _ (b.inv.naturality k) i _
  change (geometricEnvelopeExt R eS f _ _ i).symm (schemeClosedGermExt s _ _ i
    (t N' (x.comp (Ext.mk₀ _) (add_zero i)))) = _
  rw [ht]
  apply (geometricEnvelopeExt R eS f _ _ i).injective
  rw [AddEquiv.apply_symm_apply]
  let H := coefficientPushforward (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))
  let y := (geometricEnvelopeExt R eS f T ((germRestriction s).obj N) i).symm
    (schemeClosedGermExt s T ((germRestriction s).obj N) i (t N x))
  change schemeClosedGermExt s T _ i ((t N x).comp (Ext.mk₀ (G.map r)) (add_zero i)) =
    geometricEnvelopeExt R eS f T _ i (y.comp (Ext.mk₀ (H.map r)) (add_zero i))
  rw [geometricEnvelopeExt_postcomp R eS f T r i y]
  dsimp only [y]
  rw [AddEquiv.apply_symm_apply]
  unfold schemeClosedGermExt
  exact flatClosedDirectImageExt_postcomp _ _ _ _ _ T r i (t N x)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

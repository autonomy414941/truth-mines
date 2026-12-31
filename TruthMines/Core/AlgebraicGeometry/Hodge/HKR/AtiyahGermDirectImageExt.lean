module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricAtiyahRealization
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricExtCoefficientNaturality

/-! # Genuine exact direct image computes the closed-support Ext comparison

The comparison on the square does not send the first neighborhood through
the reduced diagonal. On modules over the complete germ ring its inverse
is exactly application of the closed pushforward to an extension. This
also applies to restriction from the flat-epimorphic tensor envelope.
-/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open CategoryTheory.Abelian
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open GlobalHKR ZariskiHKR
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem closedExtFormula {C D : Type*} [Category C] [Category D]
    [CategoryTheory.Abelian C] [CategoryTheory.Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    {F : C ⥤ D} {G : D ⥤ C} (a : F ⊣ G)
    [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {M N : D} [IsIso (a.counit.app M)] {i : ℕ} (x : Ext.{u} M N i) :
    (Ext.mk₀ (inv (a.counit.app M))).comp
      (a.extEquiv.symm (x.mapExactFunctor G)) (zero_add i) = x := by
  let t : Ext.{u} (F.obj (G.obj M)) M 0 := Ext.mk₀ (a.counit.app M)
  let z : Ext.{u} (G.obj M) (G.obj M) 0 := a.extEquiv t
  have h : a.extEquiv (t.comp x (zero_add i)) = z.comp (x.mapExactFunctor G) (zero_add i) :=
    a.extEquiv_naturality_right t x (zero_add i)
  have hy : z = Ext.mk₀ (𝟙 (G.obj M)) := by
    dsimp only [z, t]
    simp only [Adjunction.extEquiv_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, a.right_triangle_components]
  rw [hy, Ext.mk₀_id_comp] at h
  rw [← h, AddEquiv.symm_apply_apply, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    IsIso.inv_hom_id, Ext.mk₀_id_comp]

/-- The standard comparison from ambient Ext of closed pushforwards
recovers *the same* extension after exact direct image, not only an
abstractly isomorphic Ext group. -/
theorem flatClosedDirectImageExt_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (hf : Topology.IsClosedEmbedding f)
    (hflat : ∀ x : X, (coefficientStalkMap f g x).hom.Flat)
    (hepi : ∀ x : X, Epi (coefficientStalkMap f g x))
    [(coefficientPushforward f g).Additive] [PreservesFiniteColimits (coefficientPushforward f g)]
    {M N : ringModules S} {i : ℕ} (x : Ext.{u} M N i) :
    flatClosedDirectImageExt f g hf hflat hepi M N i (x.mapExactFunctor (coefficientPushforward f g)) = x := by
  let F := coefficientPullback f g
  let G := coefficientPushforward f g
  let A : F ⊣ G := SheafOfModules.pullbackPushforwardAdjunction _
  have : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F (by rw [rightExactFunctor_iff]; infer_instance)
  have hp := flatModulePullback_preservesHomology S f g hflat
  have : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  have : IsIso (A.counit.app M) := moduleEmbeddedCounit_isIso f g hf.isInducing
    (fun x => by have := hepi x; exact restrictScalars_full_of_epi _) M
  exact closedExtFormula A x


/-- Native pushforward of an Ext class of modules supported on a closed
subset. The pushforward is exact on all modules over the inverse-image
coefficient ring, not only on vector bundles. -/
def closedPushExt {X Y : TopCat.{u}} (f : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S)
    (hf : Topology.IsClosedEmbedding f) {M N : ringModules S} {i : ℕ} (x : Ext.{u} M N i) :
    Ext.{u} ((coefficientPushforward f g).obj M) ((coefficientPushforward f g).obj N) i := by
  let G := coefficientPushforward f g
  have : G.Additive := { map_add := rfl }
  have hp := closedPushforward_preservesHomology f hf
    (R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj S)
    (S := (sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat.{u} RingCat.{u})).obj R)
    (underlyingScalarMap f g)
  have := G.preservesFiniteColimits_of_preservesHomology
  exact x.mapExactFunctor G

theorem closedPushExt_recover {X Y : TopCat.{u}} (f : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (hf : Topology.IsClosedEmbedding f)
    (hflat : ∀ x : X, (coefficientStalkMap f g x).hom.Flat)
    (hepi : ∀ x : X, Epi (coefficientStalkMap f g x))
    {M N : ringModules S} {i : ℕ} (x : Ext.{u} M N i) :
    flatClosedDirectImageExt f g hf hflat hepi M N i (closedPushExt f g hf x) = x := by
  let G := coefficientPushforward f g
  have : G.Additive := { map_add := rfl }
  have hp := closedPushforward_preservesHomology f hf
    (R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj S)
    (S := (sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat.{u} RingCat.{u})).obj R)
    (underlyingScalarMap f g)
  have := G.preservesFiniteColimits_of_preservesHomology
  exact flatClosedDirectImageExt_map f g hf hflat hepi x

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

/-- Place an extension of germ modules on the geometric square by exact
closed pushforward, then use the true scheme-direct-image endpoints. -/
def germClassOnSquare {M N : X.Modules} {i : ℕ}
    (x : Ext.{u} ((germRestriction (pullback.diagonal f)).obj M) ((germRestriction (pullback.diagonal f)).obj N) i) :
    Ext.{u} ((diagonalPushforward f).obj M) ((diagonalPushforward f).obj N) i := by
  let s := pullback.diagonal f
  let g := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf
  let p := schemeGermPushIso s
  let D := extFunctor (C := (pullback f f).Modules) i
  let α := ((D.mapIso (p.app M).op).app ((diagonalPushforward f).obj N)).addCommGroupIsoToAddEquiv
  let β := ((D.obj (op ((pushAmbientGerms f).obj ((germRestriction s).obj M)))).mapIso (p.app N).symm).addCommGroupIsoToAddEquiv
  exact α.symm (β.symm (closedPushExt s.base g s.isClosedEmbedding x))

/-- Changing the ambient extension back to the tensor envelope is literally
restriction of the original germ extension. No arbitrary identification of
Yoneda products or representatives enters this equality. -/
theorem geometricDiagonalExtOverEnvelope_germ (R : CommRingCat.{u}) (eS : Spec R ≅ S)
    {M N : X.Modules} {i : ℕ}
    (x : Ext.{u} ((germRestriction (pullback.diagonal f)).obj M) ((germRestriction (pullback.diagonal f)).obj N) i) :
    geometricDiagonalExtOverEnvelope R eS f M N i (germClassOnSquare f x) =
      closedPushExt (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))
        Topology.IsClosedEmbedding.id x := by
  let s := pullback.diagonal f
  let g := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf
  let j := scalarMapOverId (envelopeToDiagonalGerms f)
  let p := schemeGermPushIso s
  let D := extFunctor (C := (pullback f f).Modules) i
  let α := ((D.mapIso (p.app M).op).app ((diagonalPushforward f).obj N)).addCommGroupIsoToAddEquiv
  let β := ((D.obj (op ((pushAmbientGerms f).obj ((germRestriction s).obj M)))).mapIso (p.app N).symm).addCommGroupIsoToAddEquiv
  change (geometricEnvelopeExt R eS f _ _ i).symm (schemeClosedGermExt s _ _ i
    (β (α (α.symm (β.symm (closedPushExt s.base g s.isClosedEmbedding x)))))) = _
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  apply (geometricEnvelopeExt R eS f _ _ i).injective
  rw [AddEquiv.apply_symm_apply]
  have ha : schemeClosedGermExt s _ _ i (closedPushExt s.base g s.isClosedEmbedding x) = x := by
    unfold schemeClosedGermExt
    exact closedPushExt_recover _ _ _ _ _ x
  have hb : geometricEnvelopeExt R eS f _ _ i (closedPushExt (𝟙 (X : TopCat)) j
      Topology.IsClosedEmbedding.id x) = x := by
    unfold geometricEnvelopeExt
    exact closedPushExt_recover _ _ _ _ _ x
  exact ha.trans hb.symm

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah

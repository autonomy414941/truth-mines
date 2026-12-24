module

public import TruthMines.Core.Geometry.Hodge.HKR.ModuleFlatPullback
public import TruthMines.Core.Geometry.Hodge.HKR.DiagonalEnvelopeFlat
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! # Geometric exact change of coefficients at the diagonal

Both exact functors needed for the geometric Ext comparison act on all
module sheaves: inverse image to the diagonal germs of the product, and
extension from the sheaf tensor envelope to those same germs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf

namespace TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Regard a morphism of coefficient sheaves as a morphism of ringed
spaces over the identity, without identifying isomorphic functors by fiat. -/
def scalarMapOverId {X : TopCat.{u}} {R S : X.Sheaf CommRingCat.{u}} (g : R ⟶ S) :
    R ⟶ (TopCat.Sheaf.pushforward CommRingCat (𝟙 X)).obj S :=
  ⟨g.hom ≫ (TopCat.Presheaf.Pushforward.id S.obj).inv⟩

theorem coefficientStalkMap_id {X : TopCat.{u}} {R S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ S) (x : X) :
    coefficientStalkMap (𝟙 X) (scalarMapOverId g) x = (stalkFunctor CommRingCat x).map g.hom := by
  change (stalkFunctor CommRingCat x).map (g.hom ≫ _) ≫ stalkPushforward _ (𝟙 X) S.obj x = _
  rw [Functor.map_comp, Category.assoc, stalkPushforward.id, ← Functor.map_comp]
  simp

/-- The flat base change from the tensor envelope to the actual
diagonal germs is exact even for non-quasi-coherent modules. -/
theorem geometricEnvelopeScalarExtension_exact {X S : Scheme.{u}} (R : CommRingCat.{u})
    (e : Spec R ≅ S) (f : X ⟶ S) :
    (coefficientPullback (𝟙 (X : TopCat)) (scalarMapOverId (envelopeToDiagonalGerms f))).PreservesHomology := by
  apply flatModulePullback_preservesHomology
  intro x
  rw [coefficientStalkMap_id]
  exact (geometricEnvelope_stalk_flat_epi R e f x).1

/-- Restricting from a scheme to its inverse-image structure ring
is an exact functor on all module sheaves. -/
theorem inverseImageGermPullback_exact {X Y : Scheme.{u}} (s : X ⟶ Y) :
    (coefficientPullback s.base
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf)).PreservesHomology := by
  apply flatModulePullback_preservesHomology
  intro x
  change ((stalkFunctor CommRingCat (s x)).map _ ≫
    stalkPushforward CommRingCat s.base (inverseImageStructureRing s).obj x).hom.Flat
  rw [← inverseImageStructureRingStalkIso_hom]
  exact RingHom.Flat.of_bijective ((inverseImageStructureRingStalkIso s x).commRingCatIsoToRingEquiv.bijective)

local instance modulesHasExt {X : TopCat.{u}} (R : X.Sheaf CommRingCat.{u}) :
    HasExt.{u} (ringModules R) := IsGrothendieckAbelian.hasExt _

/-- The genuine Ext adjunction for a closed embedded ringed subspace with
flat stalk maps. Neither module sheaf need be quasi-coherent. -/
def flatClosedRingedExtEquiv {X Y : TopCat.{u}} (f : X ⟶ Y)
    {R : Y.Sheaf CommRingCat.{u}} {S : X.Sheaf CommRingCat.{u}}
    (g : R ⟶ (TopCat.Sheaf.pushforward CommRingCat f).obj S) (h : Topology.IsClosedEmbedding f)
    (hg : ∀ x : X, (coefficientStalkMap f g x).hom.Flat)
    (M : ringModules R) (N : ringModules S) (i : ℕ) :
    Abelian.Ext.{u} ((coefficientPullback f g).obj M) N i ≃+
      Abelian.Ext.{u} M ((SheafOfModules.pushforward.{u} (F := Opens.map f) (underlyingScalarMap f g)).obj N) i := by
  let F := coefficientPullback f g
  let G : ringModules S ⥤ ringModules R :=
    SheafOfModules.pushforward.{u} (F := Opens.map f) (underlyingScalarMap f g)
  let adj : F ⊣ G := SheafOfModules.pullbackPushforwardAdjunction _
  have : F.Additive := rightExactFunctor_le_additiveFunctor _ _ F (by
    rw [rightExactFunctor_iff]; infer_instance)
  have : G.Additive := { map_add := rfl }
  have hF := flatModulePullback_preservesHomology S f g hg
  have hG := closedPushforward_preservesHomology f h
    (R := (sheafCompose (Opens.grothendieckTopology X) (forget₂ CommRingCat.{u} RingCat.{u})).obj S)
    (S := (sheafCompose (Opens.grothendieckTopology Y) (forget₂ CommRingCat.{u} RingCat.{u})).obj R) (underlyingScalarMap f g)
  have := F.preservesFiniteLimits_of_preservesHomology
  have := G.preservesFiniteColimits_of_preservesHomology
  exact adj.extEquiv

end TruthMines.Core.Geometry.Hodge.Hochschild.GlobalHKR

module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricEnvelopeSheaf

/-!
# Maps on geometric diagonal germs

Track the canonical map of rings on stalks, not just the isomorphism
classes of its source and target.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open TopCat.Presheaf
open scoped AlgebraicGeometry

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- After identifying the native inverse image with the sheafified
presheaf inverse image, the unit is the presheaf unit followed by the
sheafification unit. -/
theorem inverseImage_unit_comp (s : X ⟶ Y) (F : TopCat.Sheaf CommRingCat.{u} Y) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app F).hom ≫
      (TopCat.Presheaf.pushforward CommRingCat s.base).map
        (((TopCat.Sheaf.pullbackIso CommRingCat s.base).app F).hom.hom) =
    (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app F.obj ≫
      (TopCat.Presheaf.pushforward CommRingCat s.base).map
        (toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback CommRingCat s.base).obj F.obj)) := by
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base
  let a' := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map s.base)
    CommRingCat (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let E := TopCat.Sheaf.pullbackIso CommRingCat s.base
  let V := sheafToPresheaf (Opens.grothendieckTopology Y) CommRingCat.{u}
  have h : a.unit.app F ≫ (TopCat.Sheaf.pushforward CommRingCat s.base).map
      ((E.app F).hom) = a'.unit.app F :=
    Adjunction.unit_leftAdjointUniq_hom_app a a' F
  trans V.map (a'.unit.app F)
  · exact congrArg (fun z => V.map z) h
  change (sheafToPresheaf _ _).map ((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map s.base) CommRingCat _ _).unit.app F) = _
  simp only [Functor.sheafPullbackConstruction.sheafAdjunctionContinuous,
    Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app,
    Iso.refl_hom, NatTrans.id_app]
  rfl

/-- Moving a presheaf map through a direct-image stalk is natural in
the coefficient rings. -/
private theorem stalkPush_natural (s : X ⟶ Y) {F G : TopCat.Presheaf CommRingCat.{u} X}
    (v : F ⟶ G) (x : X) :
    (stalkFunctor CommRingCat.{u} (s x)).map ((TopCat.Presheaf.pushforward _ s.base).map v) ≫
      G.stalkPushforward _ s.base x =
    F.stalkPushforward _ s.base x ≫ (stalkFunctor CommRingCat.{u} x).map v := by
  apply stalk_hom_ext
  intro V hxV
  simp

/-- The stalk comparison's forward arrow is precisely the unit of
sheaf inverse image followed by the stalk restriction. -/
theorem inverseImageStructureRingStalkIso_hom (s : X ⟶ Y) (x : X) :
    (inverseImageStructureRingStalkIso s x).hom =
      (stalkFunctor CommRingCat.{u} (s x)).map
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf).hom ≫
      TopCat.Presheaf.stalkPushforward CommRingCat s.base (inverseImageStructureRing s).obj x := by
  let E := (TopCat.Sheaf.pullbackIso CommRingCat s.base).app Y.sheaf
  let V := TopCat.Sheaf.forget CommRingCat X ⋙ stalkFunctor CommRingCat.{u} x
  rw [← cancel_mono (V.map E.hom)]
  have h := congrArg (fun g => (stalkFunctor CommRingCat.{u} (s x)).map g)
    (inverseImage_unit_comp s Y.sheaf)
  simp only [Functor.map_comp] at h
  simp only [inverseImageStructureRingStalkIso, Iso.trans_hom, asIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  change _ = _ ≫ _ ≫ (stalkFunctor CommRingCat.{u} x).map E.hom.hom
  rw [← stalkPush_natural]
  rw [reassoc_of% h]
  have cancel : V.map E.inv ≫ V.map E.hom = 𝟙 _ := by rw [← V.map_comp, E.inv_hom_id, V.map_id]
  dsimp only [V, E] at cancel ⊢
  simp only [Category.assoc, cancel, TopCat.Presheaf.stalkPullbackIso,
    TopCat.Presheaf.stalkPullbackHom]
  exact congrArg (_ ≫ ·) (stalkPush_natural s (toSheafify (Opens.grothendieckTopology X)
    ((TopCat.Presheaf.pullback CommRingCat s.base).obj Y.presheaf)) x).symm

private theorem sectionDirectRingIso_germ (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X)
    (R : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X) (x : X) (hx : x ∈ U)
    (hy : r (s x) ∈ U) :
    (sectionDirectRingIso s r h R).hom.hom.app (op U) ≫ germ (X := (X : TopCat)) R.obj U x hx =
      germ (X := (X : TopCat)) R.obj (s ⁻¹ᵁ (r ⁻¹ᵁ U)) x hy := by
  let e : s.base ≫ r.base = 𝟙 _ := congrArg (fun (g : X ⟶ X) => g.base) h
  change (((TopCat.Presheaf.Pushforward.comp s.base r.base R.obj).inv.app (op U) ≫
    (TopCat.Presheaf.pushforwardEq e R.obj).hom.app (op U) ≫
    (TopCat.Presheaf.Pushforward.id R.obj).hom.app (op U))) ≫ _ = _
  simp
  exact TopCat.Presheaf.germ_res' (X := (X : TopCat)) R.obj _ x hx

/-- The stalk of the left or right endpoint in the inverse-image
structure ring is the corresponding scheme projection on stalks.
The only transport comes from the actual equality that defines a section. -/
theorem retractionToInverseImage_stalk (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) (x : X) :
    (X.presheaf.stalkCongr (.of_eq (show r (s x) = x from congrArg (fun (g : X ⟶ X) => g x) h))).hom ≫
      (stalkFunctor CommRingCat.{u} x).map (retractionToInverseImage s r h).hom =
    r.stalkMap (s x) ≫ (inverseImageStructureRingStalkIso s x).hom := by
  rw [inverseImageStructureRingStalkIso_hom]
  apply stalk_hom_ext
  intro U hu
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.germ_stalkSpecializes_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ, Scheme.Hom.germ_stalkMap_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  change (r.app U ≫ _ ≫ (sectionDirectRingIso s r h _).hom.hom.app (op U)) ≫ _ = _
  simp only [Category.assoc]
  rw [sectionDirectRingIso_germ s r h _ U x _ hu]
  exact congrArg (r.app U ≫ ·) (congrArg
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app Y.sheaf).hom.app
      (op (r ⁻¹ᵁ U)) ≫ ·) (TopCat.Presheaf.stalkPushforward_germ CommRingCat s.base
        (inverseImageStructureRing s).obj (r ⁻¹ᵁ U) x hu).symm)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

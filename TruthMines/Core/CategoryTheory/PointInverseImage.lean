module
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Continuous
/-!
# Inverse image and geometric fibers

For a continuous functor of sites, compatible points with an identified
fiber functor yield naturally isomorphic stalk functors under inverse image.
The comparison is the adjoint mate of reindexing the actual skyscraper
products. Its germ formula identifies the actual unit map, and the unit
and counit stalk equations follow for a direct image comparison with
the indicated germ formula. This is the point comparison underlying
Stacks, Theorem 59.29.10 and Proposition 59.46.4.
-/

@[expose] public section
open CategoryTheory Limits Opposite
universe u v w u' v' u'' v''
noncomputable section
namespace TruthMines.Core.CategoryTheory.PointInverseImage
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {B : Type u} [Category.{v} B] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology B} {K : GrothendieckTopology D}
  (G : B ⥤ D) [G.IsContinuous J K]
  (Φ : J.Point.{w}) (Ψ : K.Point.{w}) (e : G ⋙ Ψ.fiber ≅ Φ.fiber)
  {A : Type u''} [Category.{v''} A] [HasProducts.{w} A] [HasColimitsOfSize.{w,w} A]
  {L : Sheaf J A ⥤ Sheaf K A}
  (adj : L ⊣ G.sheafPushforwardContinuous A J K)

/-- Reindex the actual skyscraper products using the fiber identification. -/
def skyPresheafIso (M : A) :
    G.op ⋙ Ψ.skyscraperPresheaf M ≅ Φ.skyscraperPresheaf M :=
  (Functor.associator G.op Ψ.fiber.op (piConst.obj M)).symm ≪≫
    Functor.isoWhiskerRight (NatIso.op e.symm) (piConst.obj M)

/-- Natural skyscraper comparison for direct image. -/
def skyIso :
    Ψ.skyscraperSheafFunctor (A := A) ⋙ G.sheafPushforwardContinuous A J K ≅
      Φ.skyscraperSheafFunctor :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (skyPresheafIso G Φ Ψ e M)) (by
    intro M N f
    ext : 1
    apply NatTrans.ext
    funext V
    apply Pi.hom_ext
    intro t
    simp [skyPresheafIso, piConst])

/-- The inverse-image stalk comparison obtained as the mate of the skyscraper isomorphism. -/
def invStalkIso : L ⋙ Ψ.sheafFiber (A := A) ≅ Φ.sheafFiber :=
  (conjugateIsoEquiv Φ.skyscraperSheafAdjunction
      (adj.comp Ψ.skyscraperSheafAdjunction)).symm (skyIso G Φ Ψ e).symm

private lemma skyUnitAt {C : Type*} [Category C]
    {J' : GrothendieckTopology C} (Ξ : J'.Point.{w})
    (F : Sheaf J' A) (V : C) (y : Ξ.fiber.obj V) :
    (Ξ.skyscraperSheafAdjunction.unit.app F).hom.app (op V) ≫
      Pi.π (fun _ : Ξ.fiber.obj V => Ξ.sheafFiber.obj F) y = Ξ.toPresheafFiber V y F.obj := by
  have h : Ξ.skyscraperSheafAdjunction.homEquiv F (Ξ.sheafFiber.obj F) (𝟙 _) =
      Ξ.skyscraperSheafAdjunction.unit.app F := by simp [Adjunction.homEquiv_unit]
  rw [← h]
  erw [Ξ.skyscraperSheafAdjunction_homEquiv_apply_hom, Ξ.skyscraperPresheafHomEquiv_app_π]
  exact Category.comp_id _

omit [HasColimitsOfSize.{w,w} A] in
lemma skyInvProjection (M : A) (V : B) (x : Ψ.fiber.obj (G.obj V)) :
    ((skyIso G Φ Ψ e).inv.app M).hom.app (op V) ≫
        Pi.π (fun _ : Ψ.fiber.obj (G.obj V) => M) x =
      Pi.π (fun _ : Φ.fiber.obj V => M) (e.hom.app V x) := by
  simp [skyIso, skyPresheafIso, piConst]

/-- The comparison sends a germ of the adjunction unit to the corresponding original germ. -/
lemma invStalkIso_germ (F : Sheaf J A) (V : B) (x : Ψ.fiber.obj (G.obj V)) :
    (adj.unit.app F).hom.app (op V) ≫ Ψ.toPresheafFiber (G.obj V) x (L.obj F).obj ≫
        (invStalkIso G Φ Ψ e adj).hom.app F =
      Φ.toPresheafFiber V (e.hom.app V x) F.obj := by
  have h := unit_conjugateEquiv_symm Φ.skyscraperSheafAdjunction
    (adj.comp Ψ.skyscraperSheafAdjunction) (skyIso G Φ Ψ e).inv F
  rw [Adjunction.comp_unit_app] at h
  have q := congrArg (fun f => f.hom.app (op V)) h
  have q' :
      (Φ.skyscraperSheafAdjunction.unit.app F).hom.app (op V) ≫
        ((skyIso G Φ Ψ e).inv.app (Φ.sheafFiber.obj F)).hom.app (op V) =
      (adj.unit.app F).hom.app (op V) ≫
        (Ψ.skyscraperSheafAdjunction.unit.app (L.obj F)).hom.app (op (G.obj V)) ≫
        (Ψ.skyscraperSheafFunctor.map ((invStalkIso G Φ Ψ e adj).hom.app F)).hom.app (op (G.obj V)) := by
    simpa only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.comp_map,
      Category.assoc, invStalkIso, Functor.sheafPushforwardContinuous_map_hom_app,
      conjugateIsoEquiv_symm_apply_hom, Iso.symm_hom, unop_op] using q
  have q'' := congrArg (fun f => f ≫ Pi.π (fun _ : Ψ.fiber.obj (G.obj V) =>
      Φ.sheafFiber.obj F) x) q'
  simp only [Category.assoc] at q''
  rw [skyInvProjection, skyUnitAt] at q''
  change _ = _ ≫ _ ≫ Limits.Pi.map (fun _ => (invStalkIso G Φ Ψ e adj).hom.app F) ≫ _ at q''
  erw [Limits.Pi.map_π, reassoc_of% skyUnitAt Ψ (L.obj F) (G.obj V) x] at q''
  simpa only [Category.assoc] using q''.symm


abbrev P := G.sheafPushforwardContinuous A J K
variable (θ : (P (A := A) (J := J) (K := K) G ⋙ Φ.sheafFiber) ≅ Ψ.sheafFiber)
variable (hθ : ∀ (F : Sheaf K A) (V : B) (x : Ψ.fiber.obj (G.obj V)),
  Φ.toPresheafFiber V (e.hom.app V x) ((P (J := J) (K := K) G).obj F).obj ≫ θ.hom.app F =
  Ψ.toPresheafFiber (G.obj V) x F.obj)

lemma invStalkIso_germ_inv (F : Sheaf J A) (V : B) (x : Ψ.fiber.obj (G.obj V)) :
    Φ.toPresheafFiber V (e.hom.app V x) F.obj ≫ (invStalkIso G Φ Ψ e adj).inv.app F =
      (adj.unit.app F).hom.app (op V) ≫ Ψ.toPresheafFiber (G.obj V) x (L.obj F).obj := by
  rw [← invStalkIso_germ G Φ Ψ e adj F V x]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  change _ ≫ Ψ.toPresheafFiber (G.obj V) x (L.obj F).obj ≫
    𝟙 (Ψ.presheafFiber.obj (L.obj F).obj) = _
  rw [Category.comp_id]

include hθ in
/-- The genuine counit on stalks is given by the two compatible stalk comparisons. -/
lemma counitStalk (F : Sheaf K A) :
    (invStalkIso G Φ Ψ e adj).inv.app ((P (J := J) (K := K) G).obj F) ≫
      Ψ.sheafFiber.map (adj.counit.app F) = θ.hom.app F := by
  apply Φ.presheafFiber_hom_ext
  intro V x
  let y := e.inv.app V x
  have hy : e.hom.app V y = x := by
    change ((e.app V).inv ≫ (e.app V).hom) x = x
    rw [Iso.inv_hom_id]
    rfl
  change Φ.toPresheafFiber V x ((P (J := J) (K := K) G).obj F).obj ≫ _ = _
  rw [← hy, ← Category.assoc, invStalkIso_germ_inv G Φ Ψ e adj]
  rw [Category.assoc]
  change _ ≫ Ψ.toPresheafFiber (G.obj V) y _ ≫ Ψ.presheafFiber.map (adj.counit.app F).hom = _
  rw [Ψ.toPresheafFiber_naturality, ← Category.assoc]
  have h := congrArg (fun f => f.hom.app (op V)) (adj.right_triangle_components F)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.sheafPushforwardContinuous_map_hom_app, unop_op] at h
  change (adj.unit.app ((P (J := J) (K := K) G).obj F)).hom.app (op V) ≫
    (adj.counit.app F).hom.app (op (G.obj V)) = 𝟙 (F.obj.obj (op (G.obj V))) at h
  rw [h]
  change 𝟙 (F.obj.obj (op (G.obj V))) ≫ Ψ.toPresheafFiber (G.obj V) y F.obj = _
  rw [Category.id_comp]
  exact (hθ F V y).symm

include hθ in
/-- The genuine unit on stalks is given by the inverse of the inverse-image comparison. -/
lemma unitStalk (F : Sheaf J A) :
    Φ.sheafFiber.map (adj.unit.app F) ≫ θ.hom.app (L.obj F) =
      (invStalkIso G Φ Ψ e adj).inv.app F := by
  apply Φ.presheafFiber_hom_ext
  intro V x
  let y := e.inv.app V x
  have hy : e.hom.app V y = x := by
    change ((e.app V).inv ≫ (e.app V).hom) x = x
    rw [Iso.inv_hom_id]
    rfl
  rw [← hy, ← Category.assoc]
  change (Φ.toPresheafFiber V (e.hom.app V y) F.obj ≫ Φ.presheafFiber.map (adj.unit.app F).hom) ≫ _ = _
  rw [Φ.toPresheafFiber_naturality, Category.assoc]
  change (adj.unit.app F).hom.app (op V) ≫ Φ.toPresheafFiber V (e.hom.app V y)
    ((P (J := J) (K := K) G).obj (L.obj F)).obj ≫ θ.hom.app (L.obj F) =
    Φ.toPresheafFiber V (e.hom.app V y) F.obj ≫ (invStalkIso G Φ Ψ e adj).inv.app F
  rw [hθ (L.obj F) V y]
  exact (invStalkIso_germ_inv G Φ Ψ e adj F V y).symm

end TruthMines.Core.CategoryTheory.PointInverseImage

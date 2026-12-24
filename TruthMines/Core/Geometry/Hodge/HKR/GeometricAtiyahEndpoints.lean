module

public import TruthMines.Core.Geometry.Hodge.HKR.GeometricAtiyahGermJet
public import TruthMines.Core.Geometry.Hodge.HKR.EnvelopeCoefficientSquare

/-! # The ambient germ action recovers both geometric endpoints
Equality of the underlying opens is used only to restrict sections,
never to identify the two ring maps of the nonreduced neighborhood.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X Y S : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem retract_le (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X) (V : X.Opens) :
    V ≤ s ⁻¹ᵁ (r ⁻¹ᵁ V) := by
  intro x hx
  change r (s x) ∈ V
  have e : r (s x) = x := congrArg (fun (g : X ⟶ X) => g x) h
  rwa [e]

private theorem sectionRing_restrict (s : X ⟶ Y) (r : Y ⟶ X) (h : s ≫ r = 𝟙 X)
    (R : TopCat.Sheaf CommRingCat.{u} X) (V : X.Opens) :
    (sectionDirectRingIso s r h R).hom.hom.app (op V) =
      R.obj.map (homOfLE (retract_le s r h V)).op := by
  let e : s.base ≫ r.base = 𝟙 _ := congrArg (fun (g : X ⟶ X) => g.base) h
  change (TopCat.Presheaf.Pushforward.comp s.base r.base R.obj).inv.app (op V) ≫
    (TopCat.Presheaf.pushforwardEq e R.obj).hom.app (op V) ≫
    (TopCat.Presheaf.Pushforward.id R.obj).hom.app (op V) = _
  simp only [TopCat.Presheaf.Pushforward.comp_inv_app, TopCat.Presheaf.pushforwardEq_hom_app,
    TopCat.Presheaf.Pushforward.id_hom_app, Category.id_comp, Category.comp_id]
  congr 1

variable (f : X ⟶ S) [IsSeparated f]

/-- Taking an ambient germ and then restricting to the genuine jets gives
the actual first-neighborhood pullback of every projection section. -/
theorem germJet_retraction (r : pullback f f ⟶ X) (hr : pullback.diagonal f ≫ r = 𝟙 X)
    (V : X.Opens) (hV : firstJetRight f ⁻¹ᵁ V ≤ (firstNeighborhoodι f ≫ r) ⁻¹ᵁ V) :
    (retractionToInverseImage (pullback.diagonal f) r hr ≫ germToSourceJetRing f).hom.app (op V) =
      (firstNeighborhoodι f ≫ r).appLE V _ hV := by
  let s := pullback.diagonal f
  let W := r ⁻¹ᵁ V
  let T := s ⁻¹ᵁ W
  let i : V ⟶ T := homOfLE (retract_le s r hr V)
  let G := inverseImageStructureRing s
  let u := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat s.base).unit.app (pullback f f).sheaf
  let t := germToSourceJetRing f
  let J := sourceJetRing f
  have ht : u.hom.app (op W) ≫ t.hom.app (op T) =
      (firstNeighborhoodι f).app W ≫ (sourceToAmbientJets f W).inv :=
    congrArg (fun g : (pullback f f).sheaf ⟶
      (TopCat.Sheaf.pushforward CommRingCat s.base).obj J => g.hom.app (op W))
      (germToSourceJetRing_triangle f)
  change (r.app V ≫ u.hom.app (op W) ≫ (sectionDirectRingIso s r hr G).hom.hom.app (op V)) ≫
      t.hom.app (op V) = _
  rw [sectionRing_restrict, Category.assoc, Category.assoc]
  change r.app V ≫ u.hom.app (op W) ≫ G.obj.map i.op ≫ t.hom.app (op V) = _
  rw [t.hom.naturality, ← Category.assoc (u.hom.app (op W))]
  change r.app V ≫ (u.hom.app (op W) ≫ t.hom.app (op T)) ≫ J.obj.map i.op = _
  rw [ht, Category.assoc]
  change r.app V ≫ (firstNeighborhoodι f).app W ≫
    (geometricFirstNeighborhood f).presheaf.map _ ≫ (geometricFirstNeighborhood f).presheaf.map _ = _
  rw [← Functor.map_comp, Scheme.Hom.app_eq_appLE (firstNeighborhoodι f),
    Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE r, Scheme.Hom.appLE_comp_appLE]

theorem leftGermJet (V : X.Opens) :
    (diagonalLeftGerm f ≫ germToSourceJetRing f).hom.app (op V) = leftScalars f V :=
  germJet_retraction f (pullback.fst f f) (pullback.diagonal_fst f) V (firstJet_preimages_eq f V).ge

end TruthMines.Core.Geometry.Hodge.Hochschild.Atiyah

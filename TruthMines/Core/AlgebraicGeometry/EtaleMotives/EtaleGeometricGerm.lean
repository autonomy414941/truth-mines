module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
public import Mathlib.AlgebraicGeometry.Stalk
/-!
# Maps from the geometric étale structure germ

The natural map from the ordinary local ring is constructed using
actual Zariski open neighborhoods. For a henselian local target,
the genuine étale lifting theorem gives a compatible morphism to
every pointed étale neighborhood, hence a ring map out of the
geometric germ. This is the general scheme form of the lifting
construction used in strict henselization (Stacks 59.32.8, 59.33.1).
-/
@[expose] public section
open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open GrothendieckTopology TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureSheaf
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleHenselianLocal
noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
variable (x : X) (hs : s (default : Spec (.of Ω)) = x)
abbrev R := X.presheaf.stalk x
include hs
abbrev openEtale (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι
def openPoint (U : X.Opens) (hu : x ∈ U) : (Φ s).fiber.obj (openEtale U) :=
  Over.homMk (IsOpenImmersion.lift U.ι s (by
    rintro _ ⟨p,rfl⟩
    have hp : p = (default : Spec (.of Ω)) := @Subsingleton.elim (Spec (.of Ω)) inferInstance p _
    change s p ∈ Set.range U.ι
    rw [hp]
    rw [hs,Scheme.Opens.range_ι]
    exact hu)) (by apply IsOpenImmersion.lift_fac)

theorem openPoint_fac (U : X.Opens) (hu : x ∈ U) :
    (openPoint s x hs U hu).left ≫ U.ι = s := Over.w _

def openGerm (U : X.Opens) (hu : x ∈ U) : Γ(X,U) ⟶ germRing s :=
  U.topIso.inv ≫ (Φ s).toPresheafFiber (openEtale U) (openPoint s x hs U hu) (structurePresheaf X)

theorem openGerm_res {U V : X.Opens} (h : U ≤ V) (hu : x ∈ U) :
    X.presheaf.map (homOfLE h).op ≫ openGerm s x hs U hu = openGerm s x hs V (h hu) := by
  let g : openEtale U ⟶ openEtale V := MorphismProperty.Over.homMk (X.homOfLE h) (Scheme.homOfLE_ι _ _)
  have hg : (Φ s).fiber.map g (openPoint s x hs U hu) = openPoint s x hs V (h hu) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono V.ι).1
    change ((openPoint s x hs U hu).left ≫ X.homOfLE h) ≫ V.ι = (openPoint s x hs V (h hu)).left ≫ V.ι
    rw [Category.assoc,Scheme.homOfLE_ι,openPoint_fac,openPoint_fac]
  have hc : X.presheaf.map (homOfLE h).op ≫ U.topIso.inv =
      V.topIso.inv ≫ (X.homOfLE h).appTop := by
    have hn := X.restrictFunctorΓ.inv.naturality (homOfLE h).op
    exact hn
  unfold openGerm
  rw [← Category.assoc,hc,Category.assoc]
  change _ ≫ (structurePresheaf X).map g.op ≫ _ = _
  rw [Point.toPresheafFiber_w,hg]

/-- The ordinary Zariski local ring maps to the actual étale geometric germ. -/
def ordinaryGermMap : R x ⟶ germRing s :=
  colimit.desc _ { pt := germRing s
                   ι := { app := fun U => openGerm s x hs U.unop.1 U.unop.2
                          naturality := by
                            intro U V g
                            change X.presheaf.map (homOfLE g.unop.le : V.unop.1 ⟶ U.unop.1).op ≫
                              openGerm s x hs V.unop.1 V.unop.2 =
                                openGerm s x hs U.unop.1 U.unop.2 ≫ 𝟙 _
                            rw [Category.comp_id]
                            exact openGerm_res s x hs g.unop.le V.unop.2 } }

@[reassoc] theorem ordinaryGermMap_germ (U : X.Opens) (hu : x ∈ U) :
    X.presheaf.germ U x hu ≫ ordinaryGermMap s x hs = openGerm s x hs U hu :=
  colimit.ι_desc _ _

section BaseEvaluation
variable (r : R x ⟶ CommRingCat.of Ω) (hr : s = Spec.map r ≫ X.fromSpecStalk x)
include hr
theorem openPoint_eq (U : X.Opens) (hu : x ∈ U) :
    (openPoint s x hs U hu).left = Spec.map r ≫ U.fromSpecStalkOfMem x hu := by
  apply (cancel_mono U.ι).1
  rw [openPoint_fac,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,← hr]

theorem ordinaryGermMap_evaluation :
    ordinaryGermMap s x hs ≫ evaluation s = r := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hu
  rw [ordinaryGermMap_germ_assoc]
  unfold openGerm
  rw [Category.assoc,evaluation_germ]
  apply Spec.map_injective
  change Spec.map ((Scheme.Opens.topIso (X:=X) U).inv ≫ (openPoint s x hs U hu).left.appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom) = _
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,SpecMap_ΓSpecIso_hom,
    ← Scheme.toSpecΓ_naturality_assoc]
  change (openPoint s x hs U hu).left ≫ Scheme.Opens.toSpecΓ (X:=X) U = _
  rw [openPoint_eq s x hs r hr,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,Spec.map_comp]

theorem ordinaryGermMap_isLocalHom [IsLocalHom r.hom] :
    IsLocalHom (ordinaryGermMap s x hs).hom := by
  constructor
  intro a h
  apply isUnit_of_map_unit r.hom
  have hu := h.map (evaluation s).hom
  change IsUnit ((ordinaryGermMap s x hs ≫ evaluation s) a) at hu
  rwa [ordinaryGermMap_evaluation s x hs r hr] at hu

end BaseEvaluation

omit hs
section ExtendScheme
open IsLocalRing
variable {S : Type u} [CommRing S] [HenselianLocalRing S]
variable (q : Spec (.of S) ⟶ X)
variable (t : Spec (.of (ResidueField S)) ⟶ Spec (.of Ω))
variable (ht : t ≫ s = closedResidueMap S ≫ q)
include ht
theorem schemeNeighborhoodLift_exists {V : X.Etale} (v : (Φ s).fiber.obj V) :
    ∃ l : Spec (.of S) ⟶ V.left, l ≫ V.hom = q ∧ closedResidueMap S ≫ l = t ≫ v.left := by
  let T := pullback q V.hom
  let p := pullback.fst q V.hom
  have h : closedResidueMap S ≫ q = (t ≫ v.left) ≫ V.hom := by
    have hv : v.left ≫ V.hom = s := Over.w v
    rw [Category.assoc,hv,ht]
  let y := pullback.lift (closedResidueMap S) (t ≫ v.left) h
  obtain ⟨l,hl,hy⟩ := etaleResidualPointSection p y (pullback.lift_fst _ _ _)
  refine ⟨l ≫ pullback.snd q V.hom,?_,?_⟩
  · rw [Category.assoc,← pullback.condition,← Category.assoc,hl,Category.id_comp]
  · rw [← Category.assoc,hy,pullback.lift_snd]

def schemeNeighborhoodLift {V : X.Etale} (v : (Φ s).fiber.obj V) : Spec (.of S) ⟶ V.left :=
  (schemeNeighborhoodLift_exists s q t ht v).choose

theorem schemeNeighborhoodLift_over {V : X.Etale} (v : (Φ s).fiber.obj V) :
    schemeNeighborhoodLift s q t ht v ≫ V.hom = q :=
  (schemeNeighborhoodLift_exists s q t ht v).choose_spec.1

theorem schemeNeighborhoodLift_residue {V : X.Etale} (v : (Φ s).fiber.obj V) :
    closedResidueMap S ≫ schemeNeighborhoodLift s q t ht v = t ≫ v.left :=
  (schemeNeighborhoodLift_exists s q t ht v).choose_spec.2

omit ht in
theorem schemeNeighborhoodLift_unique {V : X.Etale} (v : (Φ s).fiber.obj V)
    {l l' : Spec (.of S) ⟶ V.left}
    (hl : l ≫ V.hom = q) (hl' : l' ≫ V.hom = q)
    (hr : closedResidueMap S ≫ l = t ≫ v.left) (hr' : closedResidueMap S ≫ l' = t ≫ v.left) : l = l' := by
  let T := pullback q V.hom
  let p := pullback.fst q V.hom
  let k := pullback.lift (𝟙 (Spec (.of S))) l (by rw [Category.id_comp,hl])
  let k' := pullback.lift (𝟙 (Spec (.of S))) l' (by rw [Category.id_comp,hl'])
  let y := closedResidueMap S ≫ k
  have hres : closedResidueMap S ≫ k' = y := by
    apply pullback.hom_ext
    · simp [k,k',y]
    · simpa [k,k',y,Category.assoc] using hr'.trans hr.symm
  have h := etaleSection_unique p y (σ := k) (τ := k') (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) rfl hres
  have h' := congrArg (fun m : Spec (.of S) ⟶ T => m ≫ pullback.snd q V.hom) h
  simpa only [k,k',pullback.lift_snd] using h'

theorem schemeNeighborhoodLift_natural {V W : X.Etale} (v : (Φ s).fiber.obj V) (g : V ⟶ W) :
    schemeNeighborhoodLift s q t ht v ≫ g.left =
      schemeNeighborhoodLift s q t ht ((Φ s).fiber.map g v) := by
  apply schemeNeighborhoodLift_unique s q t ((Φ s).fiber.map g v)
  · rw [Category.assoc,MorphismProperty.Over.w g,schemeNeighborhoodLift_over]
  · exact schemeNeighborhoodLift_over s q t ht _
  · rw [← Category.assoc,schemeNeighborhoodLift_residue,Category.assoc]
    rfl
  · exact schemeNeighborhoodLift_residue s q t ht _

def extendOverScheme : germRing s ⟶ CommRingCat.of S :=
  (Φ s).presheafFiberDesc
    (fun V v => (schemeNeighborhoodLift s q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) (by
      intro V W g v
      change g.left.appTop ≫ (schemeNeighborhoodLift s q t ht v).appTop ≫ _ =
        (schemeNeighborhoodLift s q t ht ((Φ s).fiber.map g v)).appTop ≫ _
      have hh : g.left.appTop ≫ (schemeNeighborhoodLift s q t ht v).appTop =
          (schemeNeighborhoodLift s q t ht v ≫ g.left).appTop :=
        (Scheme.Hom.comp_appTop _ _).symm
      rw [reassoc_of% hh,schemeNeighborhoodLift_natural])

@[reassoc] theorem extendOverScheme_germ {V : X.Etale} (v : (Φ s).fiber.obj V) :
    (Φ s).toPresheafFiber V v (structurePresheaf X) ≫ extendOverScheme s q t ht =
      (schemeNeighborhoodLift s q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

theorem extendOverScheme_residue :
    extendOverScheme s q t ht ≫ CommRingCat.ofHom (residue S) =
      evaluation s ≫ Spec.preimage t := by
  apply (Φ s).presheafFiber_hom_ext
  intro V v
  rw [extendOverScheme_germ_assoc, evaluation_germ_assoc s v]
  change (schemeNeighborhoodLift s q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫
      CommRingCat.ofHom (residue S) = v.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom ≫ Spec.preimage t
  have h := congrArg (fun k : Spec (.of (ResidueField S)) ⟶ V.left => k.appTop)
    (schemeNeighborhoodLift_residue s q t ht v)
  have h' : (closedResidueMap S).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫ CommRingCat.ofHom (residue S) :=
    Scheme.ΓSpecIso_naturality _
  have ht' := Scheme.ΓSpecIso_naturality (Spec.preimage t)
  rw [Spec.map_preimage] at ht'
  calc
    _ = (closedResidueMap S ≫ schemeNeighborhoodLift s q t ht v).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom := by
      rw [Scheme.Hom.comp_appTop,Category.assoc,h']
    _ = (t ≫ v.left).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom := by rw [h]
    _ = _ := by rw [Scheme.Hom.comp_appTop,Category.assoc,ht']

include hs in
theorem extendOverScheme_base (k : R x ⟶ CommRingCat.of S)
    (hq : q = Spec.map k ≫ X.fromSpecStalk x) :
    ordinaryGermMap s x hs ≫ extendOverScheme s q t ht = k := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hu
  rw [ordinaryGermMap_germ_assoc]
  unfold openGerm
  rw [Category.assoc,extendOverScheme_germ]
  have hl : schemeNeighborhoodLift s q t ht (openPoint s x hs U hu) =
      Spec.map k ≫ Scheme.Opens.fromSpecStalkOfMem (X:=X) U x hu := by
    apply (cancel_mono (Scheme.Opens.ι (X:=X) U)).1
    change schemeNeighborhoodLift s q t ht (openPoint s x hs U hu) ≫ (openEtale U).hom = _
    rw [schemeNeighborhoodLift_over,Category.assoc,Scheme.Opens.fromSpecStalkOfMem_ι,← hq]
  rw [hl]
  apply Spec.map_injective
  rw [Spec.map_comp,Spec.map_comp,Category.assoc,SpecMap_ΓSpecIso_hom,
    ← Scheme.toSpecΓ_naturality_assoc]
  change (Spec.map k ≫ Scheme.Opens.fromSpecStalkOfMem U x hu) ≫ Scheme.Opens.toSpecΓ U = _
  rw [Category.assoc,Scheme.Opens.fromSpecStalkOfMem_toSpecΓ,Spec.map_comp]

end ExtendScheme


end TruthMines.Core.AlgebraicGeometry.EtaleMotives.GeometricStrictHenselization

module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleSeparatedShriekDirect
/-!
# Pointed neighborhood refinement under finite base change

The actual small étale fiber functor is compatible with base change, and geometric
lifts of a point correspond to those over a pointed étale neighborhood of that point.
Finite families of affine étale neighborhoods can be combined by their true
scheme coproduct. The affine-stage pullback identifications respect both projections
and the prescribed geometric lifts.
-/

@[expose] public section
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.ClosedImmersionDirectImage
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineEtalePointColimit
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteAffineNeighborhoods
noncomputable section
universe u
set_option maxHeartbeats 40000
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsAlgClosed Ω]
  (s : Spec (.of Ω) ⟶ X) (f : Y ⟶ X)

section BaseLifts
open ClosedImmersionDirectImage
variable {V : X.Etale} (v : (Φ s).fiber.obj V)

def baseLift (z : Lift s f) :
    (Φ z.left).fiber.obj ((etaleBase f).obj V) :=
  (pointBaseFiberIso f z.left).inv.app V
    (Over.homMk v.left ((Over.w v).trans (Over.w z).symm))

@[simp,reassoc] theorem baseLift_fst (z : Lift s f) :
    (baseLift s f v z).left ≫ pullback.fst V.hom f = v.left := by
  exact pullback.lift_fst _ _ _

@[simp,reassoc] theorem baseLift_snd (z : Lift s f) :
    (baseLift s f v z).left ≫ pullback.snd V.hom f = z.left := by
  exact Over.w (baseLift s f v z)

theorem baseLift_natural {W : X.Etale} (h : V ⟶ W) (z : Lift s f) :
    (Φ z.left).fiber.map ((etaleBase f).map h) (baseLift s f v z) =
      baseLift s f ((Φ s).fiber.map h v) z := by
  let v' : (Φ (z.left ≫ f)).fiber.obj V :=
    Over.homMk v.left ((Over.w v).trans (Over.w z).symm)
  let w' : (Φ (z.left ≫ f)).fiber.obj W :=
    Over.homMk ((Φ s).fiber.map h v).left
      ((Over.w ((Φ s).fiber.map h v)).trans (Over.w z).symm)
  have hh : (Φ (z.left ≫ f)).fiber.map h v' = w' := by
    apply Over.OverMorphism.ext
    rfl
  have hn := ConcreteCategory.congr_hom ((pointBaseFiberIso f z.left).inv.naturality h) v'
  change (pointBaseFiberIso f z.left).inv.app W ((Φ (z.left ≫ f)).fiber.map h v') =
    (Φ z.left).fiber.map ((etaleBase f).map h) (baseLift s f v z) at hn
  exact hn.symm.trans (congrArg (fun t => (pointBaseFiberIso f z.left).inv.app W t) hh)

abbrev locallyLift (z : Lift s f) : Lift v.left (pullback.fst V.hom f) :=
  Over.homMk (baseLift s f v z).left (baseLift_fst s f v z)

def globallyLift (z : Lift v.left (pullback.fst V.hom f)) : Lift s f :=
  Over.homMk (z.left ≫ pullback.snd V.hom f) (by
    change (z.left ≫ pullback.snd V.hom f) ≫ f = s
    have hz : z.left ≫ pullback.fst V.hom f = v.left := Over.w z
    have hv : v.left ≫ V.hom = s := Over.w v
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => z.left ≫ t) pullback.condition.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ V.hom) hz).trans hv))))

@[simp] theorem globallyLift_locallyLift (z : Lift s f) :
    globallyLift s f v (locallyLift s f v z) = z := by
  apply Over.OverMorphism.ext
  exact baseLift_snd s f v z

@[simp] theorem locallyLift_globallyLift (z : Lift v.left (pullback.fst V.hom f)) :
    locallyLift s f v (globallyLift s f v z) = z := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (baseLift_fst s f v (globallyLift s f v z)).trans (Over.w z).symm
  · exact baseLift_snd s f v (globallyLift s f v z)

end BaseLifts


section SigmaNeighborhood
variable {ι : Type u} (V : ι → Y.Etale)

def sigmaEtale : Y.Etale := by
  let q := Sigma.desc (fun i => (V i).hom)
  letI : HasRingHomProperty (@_root_.AlgebraicGeometry.Etale.{u}) @RingHom.Etale := inferInstance
  letI : IsZariskiLocalAtSource (@_root_.AlgebraicGeometry.Etale.{u}) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@_root_.AlgebraicGeometry.Etale.{u}) @RingHom.Etale inferInstance
  letI : Etale q := by
    apply (IsZariskiLocalAtSource.iff_of_openCover (P := @_root_.AlgebraicGeometry.Etale.{u})
      (sigmaOpenCover (fun i => (V i).left))).2
    intro i
    change Etale (Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc (fun i => (V i).hom))
    exact (Sigma.ι_comp_desc (fun i => (V i).hom) i).symm ▸ (inferInstance : Etale (V i).hom)
  exact Scheme.Etale.mk q

def sigmaEtaleInclusion (i : ι) : V i ⟶ sigmaEtale V :=
  MorphismProperty.Over.homMk (Sigma.ι (fun i => (V i).left) i) (by
    change Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc (fun i => (V i).hom) = (V i).hom
    exact Sigma.ι_comp_desc (fun i => (V i).hom) i)

local instance sigmaEtaleAffine [Finite ι] [∀ i, IsAffine (V i).left] :
    IsAffine (sigmaEtale V).left := by
  change IsAffine (∐ fun i => (V i).left)
  infer_instance

def sigmaEtaleDesc {W : Y.Etale} (a : ∀ i, V i ⟶ W) : sigmaEtale V ⟶ W :=
  MorphismProperty.Over.homMk (Sigma.desc fun i => (a i).left) (by
    apply Sigma.hom_ext
    intro i
    change Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc (fun i => (a i).left) ≫ W.hom =
      Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc (fun i => (V i).hom)
    exact (Sigma.ι_comp_desc_assoc _ _ _).trans ((MorphismProperty.Over.w (a i)).trans
      (Sigma.ι_comp_desc (fun i => (V i).hom) i).symm))

@[reassoc, simp] theorem sigmaEtaleInclusion_desc {W : Y.Etale}
    (a : ∀ i, V i ⟶ W) (i : ι) :
    sigmaEtaleInclusion V i ≫ sigmaEtaleDesc V a = a i := by
  apply MorphismProperty.Over.Hom.ext
  change Sigma.ι (fun i => (V i).left) i ≫ Sigma.desc (fun i => (a i).left) = (a i).left
  exact Sigma.ι_comp_desc (fun i => (a i).left) i

def sigmaEtaleSections (F : Sheaf Y.smallEtaleTopology Ab.{u}) :
    (F.obj.obj (op (sigmaEtale V)) : Type u) ≃+ (∀ i, F.obj.obj (op (V i))) :=
  EtaleSeparatedShriekDirect.splitSectionsEquiv V (sigmaEtaleInclusion V)
    (Iso.refl _) (by
      intro i
      change Sigma.ι (fun i => (V i).left) i ≫ 𝟙 _ = Sigma.ι (fun i => (V i).left) i
      exact Category.comp_id _) F
end SigmaNeighborhood


section RefinedStage
variable [IsFinite f]
variable {V : X.Etale} [IsAffine V.left] (v : (Φ s).fiber.obj V)
abbrev localF := pullback.fst V.hom f
local instance localFinite : IsFinite (localF (V:=V) f) := inferInstance
local instance localSourceAffine : IsAffine (pullback V.hom f) := by
  letI : IsAffineHom (pullback.fst V.hom f) := inferInstance
  exact @isAffine_of_isAffineHom _ _ (pullback.fst V.hom f) inferInstance (show IsAffine V.left from inferInstance)

variable (P : (affinePointed v.left)ᵒᵖ)

def refinedBase : X.Etale := by
  let W := stageScheme v.left P
  have hW : Etale W.hom := W.prop
  have hV : Etale V.hom := V.prop
  have h : Etale (W.hom ≫ V.hom) :=
    @_root_.AlgebraicGeometry.Etale.etale_comp W.left V.left W.hom X V.hom hW hV
  exact @Scheme.Etale.mk _ _ (W.hom ≫ V.hom) h

def refinedArrow : refinedBase s v P ⟶ V :=
  MorphismProperty.Over.homMk (stageScheme v.left P).hom rfl

def refinedPoint : (Φ s).fiber.obj (refinedBase s v P) :=
  Over.homMk (stagePoint v.left P) (by
    change stagePoint v.left P ≫ (stageScheme v.left P).hom ≫ V.hom = s
    have h : stagePoint v.left P ≫ (stageScheme v.left P).hom = v.left := Over.w P.unop.val
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ V.hom) h).trans (Over.w v)))

theorem refinedPoint_map :
    (Φ s).fiber.map (refinedArrow s v P) (refinedPoint s v P) = v := by
  apply Over.OverMorphism.ext
  exact Over.w P.unop.val

def localStagePullback :
    IsPullback (stageToEtale v.left (localF (V:=V) f) P) (stageSchemeMap v.left (localF (V:=V) f) P)
      (stageScheme v.left P).hom (localF (V:=V) f) := by
  let hA : IsAffine ((Etale.forget X).obj V).left := (show IsAffine V.left from inferInstance)
  let hC : IsAffine (pullback V.hom f) := localSourceAffine (V:=V) f
  exact @stageIsPullback V.left Ω inferInstance inferInstance v.left (pullback V.hom f)
      (localF (V:=V) f) hA hC P

def refinedPullbackIso : Spec (stageRing v.left (localF (V:=V) f) P) ≅
    ((etaleBase f).obj (refinedBase s v P)).left :=
  (localStagePullback s f v P).isoPullback ≪≫
    pullbackRightPullbackFstIso V.hom f (stageScheme v.left P).hom

@[reassoc] theorem refinedPullbackIso_fst :
    (refinedPullbackIso s f v P).hom ≫ pullback.fst (refinedBase s v P).hom f =
      stageToEtale v.left (localF (V:=V) f) P := by
  let L := (localStagePullback s f v P).isoPullback
  let R := pullbackRightPullbackFstIso V.hom f (stageScheme v.left P).hom
  have h₁ := Category.assoc L.hom R.hom (pullback.fst ((stageScheme v.left P).hom ≫ V.hom) f)
  have h₂ := congrArg (fun t => L.hom ≫ t)
    (pullbackRightPullbackFstIso_hom_fst V.hom f (stageScheme v.left P).hom)
  have h₃ := (localStagePullback s f v P).isoPullback_hom_fst
  exact h₁.trans (h₂.trans h₃)

@[reassoc] theorem refinedPullbackIso_snd :
    (refinedPullbackIso s f v P).hom ≫ pullback.snd (refinedBase s v P).hom f =
      stageSchemeMap v.left (localF (V:=V) f) P ≫ pullback.snd V.hom f := by
  let L := (localStagePullback s f v P).isoPullback
  let R := pullbackRightPullbackFstIso V.hom f (stageScheme v.left P).hom
  have h₁ := Category.assoc L.hom R.hom (pullback.snd ((stageScheme v.left P).hom ≫ V.hom) f)
  have h₂ := congrArg (fun t => L.hom ≫ t)
    (pullbackRightPullbackFstIso_hom_snd V.hom f (stageScheme v.left P).hom)
  have h₃ := (Category.assoc L.hom (pullback.snd (stageScheme v.left P).hom (localF (V:=V) f))
    (pullback.snd V.hom f)).symm
  have h₄ := congrArg (fun t => t ≫ pullback.snd V.hom f)
    (localStagePullback s f v P).isoPullback_hom_snd
  exact h₁.trans (h₂.trans (h₃.trans h₄))

end RefinedStage


section BaseMapProjections
variable {V W : X.Etale} (h : V ⟶ W)
set_option backward.isDefEq.respectTransparency false in
theorem etaleBase_map_fst :
    ((etaleBase f).map h).left ≫ pullback.fst W.hom f = pullback.fst V.hom f ≫ h.left := by
  rw [MorphismProperty.Over.pullback_map_left]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem etaleBase_map_snd :
    ((etaleBase f).map h).left ≫ pullback.snd W.hom f = pullback.snd V.hom f := by
  rw [MorphismProperty.Over.pullback_map_left]
  simp
end BaseMapProjections


section RefinedTransport
variable [IsFinite f]
variable {V : X.Etale} [IsAffine V.left] (v : (Φ s).fiber.obj V)
local instance finiteHere : IsFinite (localF (V:=V) f) := localFinite (V:=V) f
local instance affineSourceHere : IsAffine (pullback V.hom f) := localSourceAffine (V:=V) f
local instance affineForget : IsAffine ((Etale.forget X).obj V).left := ‹IsAffine V.left›
variable (P : (affinePointed v.left)ᵒᵖ)

theorem refinedPullbackIso_map :
    (refinedPullbackIso s f v P).hom ≫ ((etaleBase f).map (refinedArrow s v P)).left =
      stageSchemeMap v.left (localF (V:=V) f) P := by
  let E := refinedPullbackIso s f v P
  let h := refinedArrow s v P
  let g := ((etaleBase f).map h).left
  apply pullback.hom_ext
  · have h₁ := Category.assoc E.hom g (pullback.fst V.hom f)
    have h₂ := congrArg (fun t => E.hom ≫ t) (etaleBase_map_fst f h)
    have h₃ := (Category.assoc E.hom (pullback.fst (refinedBase s v P).hom f) h.left).symm
    have h₄ := congrArg (fun t => t ≫ h.left) (refinedPullbackIso_fst s f v P)
    have h₅ := (localStagePullback s f v P).w
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))
  · have h₁ := Category.assoc E.hom g (pullback.snd V.hom f)
    have h₂ := congrArg (fun t => E.hom ≫ t) (etaleBase_map_snd f h)
    exact h₁.trans (h₂.trans (refinedPullbackIso_snd s f v P))

abbrev localLimitPoint (z : Lift s f) :
    limitRing v.left (localF (V:=V) f) ⟶ CommRingCat.of Ω :=
  @pointToLimit V.left Ω inferInstance inferInstance v.left (pullback V.hom f)
    (localF (V:=V) f) (show IsAffine V.left from inferInstance)
    (localSourceAffine (V:=V) f) (localFinite (V:=V) f) inferInstance (locallyLift s f v z)

theorem localLimitPoint_stageBase (z : Lift s f) :
    Spec.map (localLimitPoint s f v z) ≫ Spec.map (stageMapToLimit v.left (localF (V:=V) f) P) ≫
      stageToEtale v.left (localF (V:=V) f) P = stagePoint v.left P :=
  @pointToLimit_stageBase V.left Ω inferInstance inferInstance v.left (pullback V.hom f)
      (localF (V:=V) f) (show IsAffine V.left from inferInstance)
      (localSourceAffine (V:=V) f) (localFinite (V:=V) f) inferInstance (locallyLift s f v z) P

theorem localLimitPoint_stage (z : Lift s f) :
    Spec.map (localLimitPoint s f v z) ≫ Spec.map (stageMapToLimit v.left (localF (V:=V) f) P) ≫
      stageSchemeMap v.left (localF (V:=V) f) P = (baseLift s f v z).left :=
  @pointToLimit_stage V.left Ω inferInstance inferInstance v.left (pullback V.hom f)
      (localF (V:=V) f) (show IsAffine V.left from inferInstance)
      (localSourceAffine (V:=V) f) (localFinite (V:=V) f) inferInstance (locallyLift s f v z) P

theorem refinedPointToStage (z : Lift s f) :
    Spec.map (localLimitPoint s f v z) ≫
      Spec.map (stageMapToLimit v.left (localF (V:=V) f) P) ≫
      (refinedPullbackIso s f v P).hom = (baseLift s f (refinedPoint s v P) z).left := by
  let a := Spec.map (localLimitPoint s f v z)
  let b := Spec.map (stageMapToLimit v.left (localF (V:=V) f) P)
  let E := refinedPullbackIso s f v P
  apply pullback.hom_ext
  · let c := pullback.fst (refinedBase s v P).hom f
    have h₁ := (Category.assoc a (b ≫ E.hom) c).trans
      (congrArg (fun t => a ≫ t) (Category.assoc b E.hom c))
    have h₂ := congrArg (fun t => a ≫ b ≫ t) (refinedPullbackIso_fst s f v P)
    have h₃ := localLimitPoint_stageBase s f v P z
    have h₄ := baseLift_fst s f (refinedPoint s v P) z
    exact h₁.trans (h₂.trans (h₃.trans h₄.symm))
  · let c := pullback.snd (refinedBase s v P).hom f
    let k := stageSchemeMap v.left (localF (V:=V) f) P
    let d := pullback.snd V.hom f
    have h₁ := (Category.assoc a (b ≫ E.hom) c).trans
      (congrArg (fun t => a ≫ t) (Category.assoc b E.hom c))
    have h₂ := congrArg (fun t => a ≫ b ≫ t) (refinedPullbackIso_snd s f v P)
    have h₃ := ((Category.assoc a (b ≫ k) d).trans
      (congrArg (fun t => a ≫ t) (Category.assoc b k d))).symm
    have h₄ := congrArg (fun t => t ≫ d) (localLimitPoint_stage s f v P z)
    have h₅ := baseLift_snd s f v z
    have h₆ := baseLift_snd s f (refinedPoint s v P) z
    exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆.symm))))

end RefinedTransport

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteMorphismNeighborhoodRefinement

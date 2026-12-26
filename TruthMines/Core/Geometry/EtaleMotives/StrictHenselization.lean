module
public import TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
public import TruthMines.Core.Geometry.EtaleMotives.EtaleHenselianLocal
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.TensorProduct.Quotient
/-!
# The strict henselization of an arbitrary local ring

Stacks, Lemma 10.155.2 (04GP), Definition 10.155.3 (04GQ), and
the strict-henselization case of Theorem 59.32.8 (03QL).
The ring is the actual geometric structure stalk on the local
spectrum at the canonical separable closure of its residue field.
It is strictly henselian; its residue field is the chosen
separable closure and its local base map is faithfully flat,
with maximal ideal the extension of the original maximal ideal.
The universal property uses actual pointed étale lifting into
any henselian local target with compatible specified residue map.

Flatness is established by the finite equational criterion, and
the maximal-ideal equality by the finite étale residual algebras,
which are reduced Artinian.
-/
@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives
open GrothendieckTopology
noncomputable section
universe u
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureGerm
open TruthMines.Core.Geometry.EtaleMotives.EtaleStructureSheaf
namespace TruthMines.Core.Geometry.EtaleMotives.StrictHenselization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Polynomial
section StrictLocal
open IsLocalRing
variable (R : Type u) [CommRing R] [IsLocalRing R]
abbrev ΩR := SeparableClosure (ResidueField R)
abbrev geometricClosedPoint : Spec (.of (ΩR R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom ((algebraMap (ResidueField R) (ΩR R)).comp (residue R)))
abbrev strictHenselization := germRing (geometricClosedPoint R)
abbrev strictEvaluation := evaluation (geometricClosedPoint R)
abbrev V₀ := terminalEtale (Spec (.of R))
def v₀ : (Φ (geometricClosedPoint R)).fiber.obj (V₀ R) :=
  Over.homMk (geometricClosedPoint R) (by simp [V₀])
abbrev baseResidue : Γ(Spec (.of R),⊤) →+* ResidueField R :=
  (residue R).comp (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom

theorem baseResidue_surj : Function.Surjective (baseResidue R) := by
  exact residue_surjective.comp (fun r => ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv r,
    by change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom) r = _
       rw [Iso.inv_hom_id]; rfl⟩)

theorem evalNeighborhood_v₀ : (evalNeighborhood (geometricClosedPoint R) (v₀ R)).hom =
    (algebraMap (ResidueField R) (ΩR R)).comp (baseResidue R) := by
  change ((geometricClosedPoint R).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ΩR R))).hom).hom = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

theorem strictEvaluation_surjective : Function.Surjective (strictEvaluation R) := by
  intro a
  let m := minpoly (ResidueField R) a
  have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have hroot : aeval a m = 0 := minpoly.aeval _ _
  have hder : aeval a m.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable (ResidueField R) a).aeval_derivative_ne_zero hroot
  have hL : m ∈ Polynomial.lifts (baseResidue R) :=
    mem_lifts_of_surjective (baseResidue_surj R) _
  obtain ⟨q,hq,-,hqmonic⟩ := lifts_and_natDegree_eq_and_monic hL hm
  have hqa : q.eval₂ (evalNeighborhood (geometricClosedPoint R) (v₀ R)).hom a = 0 := by
    rw [evalNeighborhood_v₀,← Polynomial.eval₂_map,hq]
    exact hroot
  have hqd : q.derivative.eval₂ (evalNeighborhood (geometricClosedPoint R) (v₀ R)).hom a ≠ 0 := by
    rw [evalNeighborhood_v₀,← Polynomial.eval₂_map]
    have hdm : q.derivative.map (baseResidue R) = m.derivative :=
      (Polynomial.derivative_map q (baseResidue R)).symm.trans (congrArg Polynomial.derivative hq)
    change (q.derivative.map (baseResidue R)).eval₂ (algebraMap (ResidueField R) (ΩR R)) a ≠ 0
    rw [hdm]
    exact hder
  obtain ⟨z,-,hz⟩ := liftSimpleRoot (geometricClosedPoint R) (v₀ R) q hqmonic a hqa hqd
  exact ⟨z,hz⟩

def strictResidueEquiv : ResidueField (strictHenselization R) ≃+* ΩR R :=
  (Ideal.quotEquivOfEq (evaluation_ker_eq_maximalIdeal (geometricClosedPoint R)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (strictEvaluation_surjective R))

theorem strictResidueEquiv_residue (x : strictHenselization R) :
    strictResidueEquiv R (residue _ x) = strictEvaluation R x := by
  rfl

instance strictResidueSepClosed : IsSepClosed (ResidueField (strictHenselization R)) where
  splits_of_separable p hp := by
    let e := strictResidueEquiv R
    have h := IsSepClosed.splits_codomain (f := e.toRingHom) p hp
    have h' := h.map e.symm.toRingHom
    have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by
      ext x
      exact e.symm_apply_apply x
    rw [Polynomial.map_map,he,Polynomial.map_id] at h'
    exact h'

end StrictLocal
section Universal
open IsLocalRing EtaleHenselianLocal
variable (R : Type u) [CommRing R] [IsLocalRing R]

def baseMap : CommRingCat.of R ⟶ strictHenselization R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (Φ (geometricClosedPoint R)).toPresheafFiber (V₀ R) (v₀ R) (structurePresheaf (Spec (.of R)))

theorem baseMap_evaluation :
    baseMap R ≫ strictEvaluation R = CommRingCat.ofHom
      ((algebraMap (ResidueField R) (ΩR R)).comp (residue R)) := by
  unfold baseMap
  rw [Category.assoc,evaluation_germ]
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (geometricClosedPoint R).appTop ≫ _ = _
  rw [Scheme.ΓSpecIso_naturality,← Category.assoc,Iso.inv_hom_id,Category.id_comp]

theorem strictResidueEquiv_base (r : R) :
    strictResidueEquiv R (residue _ (baseMap R r)) =
      algebraMap (ResidueField R) (ΩR R) (residue R r) := by
  rw [strictResidueEquiv_residue]
  change (baseMap R ≫ strictEvaluation R) r = _
  rw [baseMap_evaluation]
  rfl

instance baseMapLocal : IsLocalHom (baseMap R).hom := by
  constructor
  intro a ha
  have hu := ha.map (strictEvaluation R).hom
  change IsUnit ((baseMap R ≫ strictEvaluation R) a) at hu
  rw [baseMap_evaluation] at hu
  have hr : residue R a ≠ 0 := by
    intro h
    apply hu.ne_zero
    change algebraMap (ResidueField R) (ΩR R) (residue R a) = 0
    simp [h]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hr

variable {S : Type u} [CommRing S] [HenselianLocalRing S]
variable (q : Spec (.of S) ⟶ Spec (.of R))
variable (t : Spec (.of (ResidueField S)) ⟶ Spec (.of (ΩR R)))
variable (ht : t ≫ geometricClosedPoint R = closedResidueMap S ≫ q)

variable {V : (Spec (.of R)).Etale}
    (v : (Φ (geometricClosedPoint R)).fiber.obj V)
include ht in
theorem neighborhoodLift_exists :
    ∃ l : Spec (.of S) ⟶ V.left, l ≫ V.hom = q ∧ closedResidueMap S ≫ l = t ≫ v.left := by
  let T := pullback q V.hom
  let p := pullback.fst q V.hom
  have h : closedResidueMap S ≫ q = (t ≫ v.left) ≫ V.hom := by
    have hv : v.left ≫ V.hom = geometricClosedPoint R := Over.w v
    rw [Category.assoc,hv,ht]
  let y := pullback.lift (closedResidueMap S) (t ≫ v.left) h
  obtain ⟨l,hl,hy⟩ := etaleResidualPointSection p y (pullback.lift_fst _ _ _)
  refine ⟨l ≫ pullback.snd q V.hom,?_,?_⟩
  · rw [Category.assoc,← pullback.condition,← Category.assoc,hl,Category.id_comp]
  · rw [← Category.assoc,hy,pullback.lift_snd]

def neighborhoodLift : Spec (.of S) ⟶ V.left :=
  (neighborhoodLift_exists R q t ht v).choose

theorem neighborhoodLift_over : neighborhoodLift R q t ht v ≫ V.hom = q :=
  (neighborhoodLift_exists R q t ht v).choose_spec.1

theorem neighborhoodLift_residue :
    closedResidueMap S ≫ neighborhoodLift R q t ht v = t ≫ v.left :=
  (neighborhoodLift_exists R q t ht v).choose_spec.2

theorem neighborhoodLift_unique {l l' : Spec (.of S) ⟶ V.left}
    (hl : l ≫ V.hom = q) (hl' : l' ≫ V.hom = q)
    (hr : closedResidueMap S ≫ l = t ≫ v.left) (hr' : closedResidueMap S ≫ l' = t ≫ v.left) :
    l = l' := by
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

theorem neighborhoodLift_natural {W : (Spec (.of R)).Etale} (g : V ⟶ W) :
    neighborhoodLift R q t ht v ≫ g.left = neighborhoodLift R q t ht ((Φ (geometricClosedPoint R)).fiber.map g v) := by
  apply neighborhoodLift_unique R q t ((Φ (geometricClosedPoint R)).fiber.map g v)
  · rw [Category.assoc,MorphismProperty.Over.w g,neighborhoodLift_over]
  · exact neighborhoodLift_over R q t ht _
  · rw [← Category.assoc,neighborhoodLift_residue,Category.assoc]
    rfl
  · exact neighborhoodLift_residue R q t ht _

def extendOver : strictHenselization R ⟶ CommRingCat.of S :=
  (Φ (geometricClosedPoint R)).presheafFiberDesc
    (fun V v => (neighborhoodLift R q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom) (by
      intro V W g v
      change g.left.appTop ≫ (neighborhoodLift R q t ht v).appTop ≫ _ =
        (neighborhoodLift R q t ht ((Φ (geometricClosedPoint R)).fiber.map g v)).appTop ≫ _
      have hh : g.left.appTop ≫ (neighborhoodLift R q t ht v).appTop = (neighborhoodLift R q t ht v ≫ g.left).appTop :=
        (Scheme.Hom.comp_appTop _ _).symm
      rw [reassoc_of% hh,neighborhoodLift_natural])

@[reassoc] theorem extendOver_germ :
    (Φ (geometricClosedPoint R)).toPresheafFiber V v (structurePresheaf (Spec (.of R))) ≫ extendOver R q t ht =
      (neighborhoodLift R q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom :=
  Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

theorem extendOver_base :
    baseMap R ≫ extendOver R q t ht = Spec.preimage q := by
  unfold baseMap
  rw [Category.assoc,extendOver_germ]
  have h : neighborhoodLift R q t ht (v₀ R) = q := by
    have h' := neighborhoodLift_over R q t ht (v₀ R)
    change neighborhoodLift R q t ht (v₀ R) ≫ 𝟙 (Spec (.of R)) = q at h'
    exact (Category.comp_id (neighborhoodLift R q t ht (v₀ R))).symm.trans h'
  rw [h]
  nth_rw 1 [← Spec.map_preimage q]
  rw [Scheme.ΓSpecIso_naturality,Iso.inv_hom_id_assoc]

theorem extendOver_residue :
    extendOver R q t ht ≫ CommRingCat.ofHom (residue S) =
      strictEvaluation R ≫ Spec.preimage t := by
  apply (Φ (geometricClosedPoint R)).presheafFiber_hom_ext
  intro V v
  rw [extendOver_germ_assoc, evaluation_germ_assoc (geometricClosedPoint R) v]
  change (neighborhoodLift R q t ht v).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫
      CommRingCat.ofHom (residue S) = v.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ΩR R))).hom ≫ Spec.preimage t
  have h := congrArg (fun k : Spec (.of (ResidueField S)) ⟶ V.left => k.appTop)
    (neighborhoodLift_residue R q t ht v)
  have h' : (closedResidueMap S).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom ≫ CommRingCat.ofHom (residue S) :=
    Scheme.ΓSpecIso_naturality _
  have ht' := Scheme.ΓSpecIso_naturality (Spec.preimage t)
  rw [Spec.map_preimage] at ht'
  calc
    _ = (closedResidueMap S ≫ neighborhoodLift R q t ht v).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom := by
      rw [Scheme.Hom.comp_appTop,Category.assoc,h']
    _ = (t ≫ v.left).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom := by rw [h]
    _ = _ := by rw [Scheme.Hom.comp_appTop,Category.assoc,ht']

/-- The homomorphism of the universal property is itself local. -/
instance extendOver_isLocalHom : IsLocalHom (extendOver R q t ht).hom := by
  constructor
  intro a ha
  have hu := ha.map (residue S)
  change IsUnit ((extendOver R q t ht ≫ CommRingCat.ofHom (residue S)) a) at hu
  rw [extendOver_residue] at hu
  apply evaluation_nonzero_unit
  intro h
  apply hu.ne_zero
  change (Spec.preimage t) (strictEvaluation R a) = 0
  rw [h,map_zero]

theorem baseMap_factor :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop ≫
      (Φ (geometricClosedPoint R)).toPresheafFiber V v (structurePresheaf (Spec (.of R))) = baseMap R := by
  let g : V ⟶ V₀ R := MorphismProperty.Over.homMk V.hom (by
    change V.hom ≫ 𝟙 _ = V.hom
    simp)
  have hg : (Φ (geometricClosedPoint R)).fiber.map g v = v₀ R := by
    apply Over.OverMorphism.ext
    exact Over.w v
  change _ ≫ (structurePresheaf (Spec (.of R))).map g.op ≫ _ = _
  rw [Point.toPresheafFiber_w,hg]
  rfl

theorem affineRefine : ∃ (W : (Spec (.of R)).Etale) (g : W ⟶ V)
    (w : (Φ (geometricClosedPoint R)).fiber.obj W), IsAffine W.left ∧
      (Φ (geometricClosedPoint R)).fiber.map g w = v := by
  let u := V.left.affineCover.f (V.left.affineCover.idx (v.left (default : Spec (.of (ΩR R)))))
  have hr : Set.range v.left ⊆ Set.range u := by
    rintro _ ⟨p,rfl⟩
    have hp : p = (default : Spec (.of (ΩR R))) :=
      @Subsingleton.elim (Spec (.of (ΩR R))) inferInstance p default
    rw [hp]
    exact V.left.affineCover.covers _
  let l := IsOpenImmersion.lift u v.left hr
  have hl : l ≫ u = v.left := IsOpenImmersion.lift_fac _ _ _
  let W := Scheme.Etale.mk (u ≫ V.hom)
  let g : W ⟶ V := MorphismProperty.Over.homMk u rfl
  let w : (Φ (geometricClosedPoint R)).fiber.obj W := Over.homMk l (by
    change l ≫ u ≫ V.hom = geometricClosedPoint R
    rw [← Category.assoc,hl]
    exact Over.w v)
  refine ⟨W,g,w,?_,?_⟩
  · dsimp [W,u]; infer_instance
  · apply Over.OverMorphism.ext
    exact hl

private theorem affineHom_ext {A B : Scheme.{u}} [IsAffine B] {f g : A ⟶ B} (h : f.appTop = g.appTop) :
    f = g := by
  apply (cancel_mono B.toSpecΓ).1
  apply ext_to_Spec
  simp only [Scheme.Γ_map_op,Scheme.Hom.comp_appTop,h]

def affineLift {W : Scheme.{u}} [IsAffine W] (k : Γ(W,⊤) ⟶ CommRingCat.of S) : Spec (.of S) ⟶ W :=
  Spec.map k ≫ W.isoSpec.inv

theorem affineLift_appTop {W : Scheme.{u}} [IsAffine W] (k : Γ(W,⊤) ⟶ CommRingCat.of S) :
    (affineLift k).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom = k := by
  have h : affineLift k ≫ W.toSpecΓ = Spec.map k := by
    change (Spec.map k ≫ W.isoSpec.inv) ≫ W.isoSpec.hom = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  have h' := congrArg (fun m : Spec (.of S) ⟶ Spec (.of Γ(W,⊤)) => m.appTop) h
  rw [Scheme.Hom.comp_appTop,Scheme.toSpecΓ_appTop] at h'
  apply (cancel_epi (Scheme.ΓSpecIso Γ(W,⊤)).hom).1
  rw [← Category.assoc,h',Scheme.ΓSpecIso_naturality]

theorem extendOver_unique (η : strictHenselization R ⟶ CommRingCat.of S)
    (ηbase : baseMap R ≫ η = Spec.preimage q)
    (ηres : η ≫ CommRingCat.ofHom (residue S) = strictEvaluation R ≫ Spec.preimage t) :
    η = extendOver R q t ht := by
  apply (Φ (geometricClosedPoint R)).presheafFiber_hom_ext
  intro V v
  obtain ⟨W,g,w,hW,hw⟩ := affineRefine R v
  letI : IsAffine W.left := hW
  let k : Γ(W.left,⊤) ⟶ CommRingCat.of S :=
    (Φ (geometricClosedPoint R)).toPresheafFiber W w (structurePresheaf (Spec (.of R))) ≫ η
  let l := affineLift k
  have hl : l.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom = k := affineLift_appTop k
  have hover : l ≫ W.hom = q := by
    apply affineHom_ext (B := Spec (.of R))
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of S)).hom).1
    rw [Scheme.Hom.comp_appTop,Category.assoc,hl]
    apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of R)).inv).1
    change (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ W.hom.appTop ≫
        (Φ (geometricClosedPoint R)).toPresheafFiber W w (structurePresheaf (Spec (.of R))) ≫ η = _
    rw [reassoc_of% baseMap_factor R w,ηbase]
    change Spec.preimage q = (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop ≫ _
    have h := Scheme.ΓSpecIso_naturality (Spec.preimage q)
    rw [Spec.map_preimage] at h
    rw [h,Iso.inv_hom_id_assoc]
  have hres : closedResidueMap S ≫ l = t ≫ w.left := by
    apply affineHom_ext
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom).1
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop,Category.assoc,Category.assoc]
    have hρ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (residue S))
    have ht' := Scheme.ΓSpecIso_naturality (Spec.preimage t)
    rw [Spec.map_preimage] at ht'
    change l.appTop ≫ (closedResidueMap S).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (ResidueField S))).hom = _
    rw [hρ,← Category.assoc,hl]
    change ((Φ (geometricClosedPoint R)).toPresheafFiber W w (structurePresheaf (Spec (.of R))) ≫ η) ≫ _ = _
    rw [Category.assoc,ηres,evaluation_germ_assoc,ht']
  have he : l = neighborhoodLift R q t ht w :=
    neighborhoodLift_unique R q t w hover (neighborhoodLift_over R q t ht w) hres (neighborhoodLift_residue R q t ht w)
  have hk : k = (Φ (geometricClosedPoint R)).toPresheafFiber W w (structurePresheaf (Spec (.of R))) ≫ extendOver R q t ht := by
    rw [extendOver_germ,← he,hl]
  have hger := (Φ (geometricClosedPoint R)).toPresheafFiber_w g w (structurePresheaf (Spec (.of R)))
  rw [hw] at hger
  rw [← hger,Category.assoc,Category.assoc]
  change (structurePresheaf (Spec (.of R))).map g.op ≫ k = _
  rw [hk]

include ht in
/-- The strict henselization universal property, for a henselian local target and the specified residue embedding. -/
theorem strictHenselization_universal :
    ∃! η : strictHenselization R ⟶ CommRingCat.of S,
      baseMap R ≫ η = Spec.preimage q ∧
        η ≫ CommRingCat.ofHom (residue S) = strictEvaluation R ≫ Spec.preimage t :=
  ⟨extendOver R q t ht,⟨extendOver_base R q t ht,extendOver_residue R q t ht⟩,
    fun η h => extendOver_unique R q t ht η h.1 h.2⟩

end Universal
section Flat
open IsLocalRing
variable (R : Type u) [CommRing R] [IsLocalRing R]
abbrev stageBase (V : (Spec (.of R)).Etale) : CommRingCat.of R ⟶ Γ(V.left,⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop
abbrev stageGerm {V : (Spec (.of R)).Etale} (v : (Φ (geometricClosedPoint R)).fiber.obj V) :
    Γ(V.left,⊤) ⟶ strictHenselization R :=
  (Φ (geometricClosedPoint R)).toPresheafFiber V v (structurePresheaf (Spec (.of R)))

theorem stageBase_natural {V W : (Spec (.of R)).Etale} (g : W ⟶ V) :
    stageBase R V ≫ (structurePresheaf (Spec (.of R))).map g.op = stageBase R W := by
  change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ V.hom.appTop) ≫ g.left.appTop =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ W.hom.appTop
  rw [Category.assoc,← Scheme.Hom.comp_appTop,MorphismProperty.Over.w g]

theorem stageBase_flat (V : (Spec (.of R)).Etale) [IsAffine V.left] : (stageBase R V).hom.Flat := by
  have h : V.hom.appTop.hom.Flat := Scheme.Hom.flat_appTop
    (show V.left ⟶ Spec (.of R) from V.hom)
  exact (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv)).comp h

theorem stageGerm_comp {V : (Spec (.of R)).Etale} (v : (Φ (geometricClosedPoint R)).fiber.obj V) :
    (stageGerm R v).hom.comp (stageBase R V).hom = (baseMap R).hom := by
  have h : stageBase R V ≫ stageGerm R v = baseMap R :=
    (Category.assoc _ _ _).trans (baseMap_factor R v)
  exact congrArg CommRingCat.Hom.hom h

/-- Equational criterion: lift each finite relation to one étale affine neighborhood and solve it there. -/
theorem baseMap_flat : (baseMap R).hom.Flat := by
  letI : Algebra R (strictHenselization R) := (baseMap R).hom.toAlgebra
  change Module.Flat R (strictHenselization R)
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x hx
  classical
  obtain ⟨V,v,hV⟩ := finiteGermLift (geometricClosedPoint R) (Finset.univ.image x)
  let y : Fin n → Γ(V.left,⊤) := fun i =>
    (hV (x i) (Finset.mem_image.2 ⟨i,Finset.mem_univ i,rfl⟩)).choose
  have hy (i : Fin n) : stageGerm R v (y i) = x i :=
    (hV (x i) (Finset.mem_image.2 ⟨i,Finset.mem_univ i,rfl⟩)).choose_spec
  let rV := (stageBase R V).hom
  let jV := (stageGerm R v).hom
  have hs : jV (∑ i, rV (f i) * y i) = jV 0 := by
    rw [map_sum,map_zero]
    change ∑ i, (baseMap R).hom (f i) * x i = 0 at hx
    rw [← hx]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,show jV (y i) = x i from hy i,← RingHom.comp_apply,stageGerm_comp]
  obtain ⟨W,g,w,hgw,hrel⟩ := ((Φ (geometricClosedPoint R)).toPresheafFiber_eq_iff' (P := structurePresheaf (Spec (.of R))) V v
    (∑ i, rV (f i) * y i) 0).1 hs
  obtain ⟨U,k,u,hU,hku⟩ := affineRefine R w
  letI : IsAffine U.left := hU
  let a := k ≫ g
  have hau : (Φ (geometricClosedPoint R)).fiber.map a u = v := by
    change (Φ (geometricClosedPoint R)).fiber.map (k ≫ g) u = v
    rw [Functor.map_comp,ConcreteCategory.comp_apply,hku,hgw]
  let m := ((structurePresheaf (Spec (.of R))).map a.op).hom
  let y' : Fin n → Γ(U.left,⊤) := fun i => m (y i)
  let rU := (stageBase R U).hom
  have hmy (i : Fin n) : stageGerm R u (y' i) = x i := by
    change ((structurePresheaf (Spec (.of R))).map a.op ≫ stageGerm R u) (y i) = x i
    rw [Point.toPresheafFiber_w,hau]
    exact hy i
  have hm : m (∑ i, rV (f i) * y i) = 0 := by
    change ((structurePresheaf (Spec (.of R))).map (k ≫ g).op) _ = _
    rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,hrel,map_zero]
    exact map_zero ((structurePresheaf (Spec (.of R))).map k.op).hom
  have hmcomp : m.comp rV = rU := congrArg CommRingCat.Hom.hom (stageBase_natural R a)
  have hu : ∑ i, rU (f i) * y' i = 0 := by
    rw [map_sum] at hm
    have he (i : Fin n) : m (rV (f i) * y i) = rU (f i) * y' i := by
      rw [map_mul]
      change (m.comp rV) (f i) * m (y i) = rU (f i) * y' i
      rw [hmcomp]
      rfl
    simpa only [he] using hm
  letI : Algebra R Γ(U.left,⊤) := rU.toAlgebra
  letI : Module.Flat R Γ(U.left,⊤) := stageBase_flat R U
  have hu' : ∑ i, f i • y' i = 0 := hu
  obtain ⟨k',c,z,hz,hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hu'
  let jU := (stageGerm R u).hom
  refine ⟨k',c,fun i => jU (z i),?_,hc⟩
  intro i
  rw [← hmy i]
  change jU (y' i) = ∑ j, (baseMap R).hom (c i j) * jU (z j)
  have he := congrArg jU (hz i)
  change jU (y' i) = jU (∑ j, rU (c i j) * z j) at he
  rw [map_sum] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,← RingHom.comp_apply,stageGerm_comp]

theorem baseMap_faithfullyFlat : (baseMap R).hom.FaithfullyFlat := by
  letI : Algebra R (strictHenselization R) := (baseMap R).hom.toAlgebra
  letI : Module.Flat R (strictHenselization R) := baseMap_flat R
  letI : IsLocalHom (algebraMap R (strictHenselization R)) := baseMapLocal R
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Flat
section MaximalIdeal
open IsLocalRing TensorProduct

private theorem artinianReduced_pseudoinverse {B : Type u} [CommRing B] [IsArtinianRing B] [IsReduced B]
    (a : B) : ∃ b, a * a * b = a := by
  let e := IsArtinianRing.equivPi B
  letI (m : MaximalSpectrum B) : Field (B ⧸ m.asIdeal) := Ideal.Quotient.field _
  let b := e.symm (fun i => (e a i)⁻¹)
  refine ⟨b,e.injective ?_⟩
  rw [map_mul,map_mul]
  change e a * e a * e (e.symm _) = e a
  rw [AlgEquiv.apply_symm_apply]
  funext i
  change e a i * e a i * (e a i)⁻¹ = e a i
  by_cases h : e a i = 0
  · simp [h]
  · rw [mul_assoc,mul_inv_cancel₀ h,mul_one]

/-- An element killed in the chosen geometric specialization of an étale algebra is
annihilated modulo the base maximal ideal by an element evaluating to one. -/
private theorem killAway_of_etale_fiber {R B K : Type u} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Algebra.Etale R B] [CommRing K]
    (e : B →+* K) (a : B) (ha : e a = 0) :
    ∃ c : B, e c = 1 ∧ c * a ∈ Ideal.map (algebraMap R B) (maximalIdeal R) := by
  let I := Ideal.map (algebraMap R B) (maximalIdeal R)
  let T := (ResidueField R) ⊗[R] B
  let E : B ⧸ I ≃+* T := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal R)).toRingEquiv.trans
    (Algebra.TensorProduct.comm R B (ResidueField R)).toRingEquiv
  let q := Ideal.Quotient.mk I
  haveI : Algebra.Etale (ResidueField R) T := inferInstance
  haveI : Module.Finite (ResidueField R) T := Algebra.FormallyUnramified.finite_of_free _ _
  haveI : IsArtinianRing T := IsArtinianRing.of_finite (ResidueField R) T
  haveI : IsReduced T := Algebra.FormallyUnramified.isReduced_of_field (ResidueField R) T
  obtain ⟨b0,hb0⟩ := artinianReduced_pseudoinverse (E (q a))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (E.symm b0)
  have hq : q a * q a * q b = q a := by
    apply E.injective
    rw [map_mul,map_mul,hb,E.apply_symm_apply,hb0]
  have hmem : a * a * b - a ∈ I := by
    apply (Ideal.Quotient.eq_zero_iff_mem).1
    change q (a * a * b - a) = 0
    rw [map_sub,map_mul,map_mul,hq,sub_self]
  refine ⟨1 - a*b,by rw [map_sub,map_one,map_mul,ha,zero_mul,sub_zero],?_⟩
  have hidentity : (1 - a*b)*a = -(a*a*b-a) := by ring
  rw [hidentity]
  exact I.neg_mem hmem

variable (R : Type u) [CommRing R] [IsLocalRing R]
theorem stageBase_etale (V : (Spec (.of R)).Etale) [IsAffine V.left] :
    (stageBase R V).hom.Etale := by
  have h : V.hom.appTop.hom.Etale := HasRingHomProperty.appTop (P := @Etale)
    (show V.left ⟶ Spec (.of R) from V.hom) inferInstance
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv)) h

/-- The maximal ideal of the genuine strict henselization is the extension of the base maximal ideal. -/
theorem baseMap_maximalIdeal :
    Ideal.map (baseMap R).hom (maximalIdeal R) = maximalIdeal (strictHenselization R) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change (baseMap R) a ∈ maximalIdeal (strictHenselization R)
    rw [← evaluation_ker_eq_maximalIdeal,RingHom.mem_ker]
    change (baseMap R ≫ strictEvaluation R) a = 0
    rw [baseMap_evaluation]
    change algebraMap (ResidueField R) (ΩR R) (residue R a) = 0
    rw [(residue_eq_zero_iff a).2 ha,map_zero]
  · intro x hx
    obtain ⟨V,v,b,rfl⟩ := (Φ (geometricClosedPoint R)).toPresheafFiber_jointly_surjective x
    obtain ⟨W,g,w,hW,hw⟩ := affineRefine R v
    letI : IsAffine W.left := hW
    let a : Γ(W.left,⊤) := (structurePresheaf (Spec (.of R))).map g.op b
    have ha : stageGerm R w a = stageGerm R v b := by
      change ((structurePresheaf (Spec (.of R))).map g.op ≫ stageGerm R w) b = _
      rw [Point.toPresheafFiber_w,hw]
      rfl
    change stageGerm R v b ∈ _ at hx ⊢
    rw [← ha] at hx ⊢
    let r := (stageBase R W).hom
    letI : Algebra R Γ(W.left,⊤) := r.toAlgebra
    letI : Algebra.Etale R Γ(W.left,⊤) := stageBase_etale R W
    let e : Γ(W.left,⊤) →+* ΩR R := (evalNeighborhood (geometricClosedPoint R) w).hom
    have he : e a = 0 := by
      rw [← evaluation_ker_eq_maximalIdeal,RingHom.mem_ker] at hx
      change (stageGerm R w ≫ strictEvaluation R) a = 0 at hx
      rw [evaluation_germ] at hx
      exact hx
    obtain ⟨c,hc,hca⟩ := killAway_of_etale_fiber (R := R) (B := Γ(W.left,⊤)) e a he
    let j := (stageGerm R w).hom
    have hg : IsUnit (j c) := by
      apply evaluation_nonzero_unit
      change (stageGerm R w ≫ strictEvaluation R) c ≠ 0
      rw [evaluation_germ]
      change e c ≠ 0
      rw [hc]
      exact one_ne_zero
    have hca' : c * a ∈ Ideal.map r (maximalIdeal R) := hca
    have hmem : j (c * a) ∈ Ideal.map j (Ideal.map r (maximalIdeal R)) :=
      Ideal.mem_map_of_mem j hca'
    have hj : j.comp r = (baseMap R).hom := stageGerm_comp R w
    rw [Ideal.map_map,hj,map_mul] at hmem
    let J := Ideal.map (baseMap R).hom (maximalIdeal R)
    have hmem' : j c * j a ∈ J := hmem
    have h := J.mul_mem_left (↑hg.unit⁻¹) hmem'
    rw [← mul_assoc,IsUnit.val_inv_mul hg,one_mul] at h
    exact h

end MaximalIdeal
end TruthMines.Core.Geometry.EtaleMotives.StrictHenselization

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConeMaps
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalTime
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # The normal cone commutes with restriction on the deformation, with its actual inclusions. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

@[simp] theorem specialize_parameter (I : Ideal R) : specialize I (parameter I) = 0 := by
  change (normalConeSpecialFiber I).symm (Ideal.Quotient.mk _ _) = _
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),map_zero]

def normalDesc {T : Type*} [CommRing T] (I : Ideal R) (f : extendedRees I →+* T)
    (hf : f (parameter I) = 0) : normalRing I →+* T :=
  (Ideal.Quotient.lift _ f (fun x hx ↦ by
    have h : Ideal.span {parameter I} ≤ RingHom.ker f := Ideal.span_le.mpr fun z hz ↦ by
      obtain rfl : z = parameter I := Set.mem_singleton_iff.mp hz
      exact hf
    exact h hx)).comp (normalConeSpecialFiber I).toRingHom

@[simp] theorem normalDesc_specialize {T : Type*} [CommRing T] (I : Ideal R)
    (f : extendedRees I →+* T) (hf : f (parameter I) = 0) (z : extendedRees I) :
    normalDesc I f hf (specialize I z) = f z := by
  simp only [normalDesc,specialize,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,
    RingEquiv.apply_symm_apply,Ideal.Quotient.lift_mk]

private theorem normalPushout {A C : Type u} [CommRing A] [CommRing C] (I : Ideal R)
    (a : A) (f : A →+* extendedRees I) (g : A →+* C) (j : C →+* normalRing I)
    (hg : Function.Surjective g) (hfa : f a = parameter I) (hga : g a = 0)
    (hcomm : ∀ x, specialize I (f x) = j (g x)) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g)
      (CommRingCat.ofHom (specialize I) : CommRingCat.of (extendedRees I) ⟶ CommRingCat.of (normalRing I))
      (CommRingCat.ofHom j : CommRingCat.of C ⟶ CommRingCat.of (normalRing I)) := by
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext hcomm)⟩,⟨?_⟩⟩
  have kill (c : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom g)) :
      c.inl.hom (parameter I) = 0 := by
    have eq := congrArg (fun m : CommRingCat.of A ⟶ c.pt ↦ m.hom a) c.condition
    change c.inl.hom (f a) = c.inr.hom (g a) at eq
    rwa [hfa,hga,map_zero] at eq
  let desc (c : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom g)) :
      CommRingCat.of (normalRing I) ⟶ c.pt := CommRingCat.ofHom (normalDesc I c.inl.hom (kill c))
  refine PushoutCocone.IsColimit.mk _ desc ?_ ?_ ?_
  · intro c
    exact CommRingCat.hom_ext (RingHom.ext fun z ↦ normalDesc_specialize I c.inl.hom (kill c) z)
  · intro c
    apply CommRingCat.hom_ext; apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := hg y
    change normalDesc I c.inl.hom (kill c) (j (g x)) = c.inr.hom (g x)
    rw [← hcomm,normalDesc_specialize]
    exact congrArg (fun m : CommRingCat.of A ⟶ c.pt ↦ m.hom x) c.condition
  · intro c m hm _
    apply CommRingCat.hom_ext; apply RingHom.ext
    intro y
    obtain ⟨z,rfl⟩ := specialize_surjective I y
    change m.hom (specialize I z) = normalDesc I c.inl.hom (kill c) (specialize I z)
    rw [normalDesc_specialize]
    exact congrArg (fun l : CommRingCat.of (extendedRees I) ⟶ c.pt ↦ l.hom z) hm

abbrev coneChart (I : Ideal R) := Spec (CommRingCat.of (normalRing I))

def coneInclusion (I : Ideal R) : coneChart I ⟶ deformationScheme I :=
  Spec.map (CommRingCat.ofHom (specialize I))

instance (I : Ideal R) : IsClosedImmersion (coneInclusion I) :=
  IsClosedImmersion.spec_of_surjective _ (specialize_surjective I)

def coneTransition (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    coneChart J ⟶ coneChart I :=
  Spec.map (CommRingCat.ofHom (normalMap f I J h))

theorem coneTransitionCartesian (f : R →+* S) (I : Ideal R) (J : Ideal S) (h : I.map f ≤ J) :
    IsPullback (coneInclusion J) (coneTransition f I J h) (morphism f I J h) (coneInclusion I) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (normalPushout J (parameter I) _ _ _ (specialize_surjective I)
      (map_parameter f I J h) (specialize_parameter I) fun x ↦ (normalMap_specialize f I J h x).symm)

/-- The origin used in the scheme pullback is the ordinary rational zero point. -/
def originBaseIso (k : Type u) [CommRing k] : originPoint k ≅ Spec (CommRingCat.of k) := by
  let e : (Polynomial k ⧸ originIdeal k) ≃+* k :=
    (Ideal.quotEquivOfEq (show originIdeal k = Ideal.span {Polynomial.X - Polynomial.C (0:k)} by
      simp [originIdeal])).trans (Polynomial.quotientSpanXSubCAlgEquiv (0:k)).toRingEquiv
  exact Scheme.Spec.mapIso e.symm.toCommRingCatIso.op

def coneOriginRing (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    (Polynomial k ⧸ originIdeal k) →+* normalRing I :=
  Ideal.Quotient.lift _ ((specialize I).comp (baseParameter k I)) fun x hx ↦ by
    have h : originIdeal k ≤ RingHom.ker ((specialize I).comp (baseParameter k I)) :=
      Ideal.span_le.mpr fun z hz ↦ by
        obtain rfl : z = Polynomial.X := Set.mem_singleton_iff.mp hz
        change specialize I (baseParameter k I Polynomial.X) = 0
        rw [baseParameter_X,specialize_parameter]
    exact h hx

def coneToOrigin (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    coneChart I ⟶ originPoint k := Spec.map (CommRingCat.ofHom (coneOriginRing k I))

/-- The independently defined affine cone, with its quotient map, is the scheme fibre. -/
theorem coneOriginCartesian (k : Type u) [CommRing k] [Algebra k R] (I : Ideal R) :
    IsPullback (coneInclusion I) (coneToOrigin k I) (toAffineLine k I) (originInclusion k) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (normalPushout I Polynomial.X _ _ _ Ideal.Quotient.mk_surjective (baseParameter_X k I)
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))) (fun _ ↦ rfl))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation

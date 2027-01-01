/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RelativeAffinePairs
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineIdealPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalFamily
/-! # The extended Rees family under an arbitrary ambient morphism
We construct the actual comparison to the base change and identify its
restriction on every compatible pair of affine opens. -/

open TruthMines.Core.AlgebraicGeometry.AffineOpenRestriction (affineRestriction)
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
namespace ChangeAmbient
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y : Scheme.{u}} (f : Y ⟶ X) (I : X.IdealSheafData)
abbrev Pair := RelativeAffinePair.Pair f (Set.univ : Set X.affineOpens)
theorem affineBasis (X : Scheme.{u}) :
    Opens.IsBasis (Set.range fun T : (Set.univ : Set X.affineOpens) ↦ T.val.val) := by
  rw [show Set.range (fun T : (Set.univ : Set X.affineOpens) ↦ T.val.val) = X.affineOpens by
    ext V
    exact ⟨fun ⟨U,e⟩ ↦ e ▸ U.val.property,fun a ↦ ⟨⟨⟨V,a⟩,trivial⟩,rfl⟩⟩]
  exact X.isBasis_affineOpens

abbrev baseCover : Y.OpenCover := RelativeAffinePair.pairCover f (Set.univ : Set X.affineOpens) (affineBasis X)
abbrev pullCover : (globalDeformation (I.comap f)).OpenCover := (baseCover f).pullback₁ (globalToOriginal (I.comap f))
instance : Preorder (pullCover f I).I₀ := inferInstanceAs (Preorder (Pair f))

variable {f}
abbrev src (A : Pair f) := A.val.1
abbrev tgt (A : Pair f) := A.val.2.val
def scalar (A : Pair f) := f.appLE (tgt A).val (src A).val A.property

def changeChart (A : Pair f) : deformationScheme ((I.comap f).ideal (src A)) ⟶
    deformationScheme (I.ideal (tgt A)) :=
  morphism (scalar A).hom _ _ (ideal_comap_chart f I _ _ A.property).symm.le

theorem coeff_refine {A B : Pair f} (h : A ≤ B) :
    scalar B ≫ affineRestriction (show src A ≤ src B from h.1) =
       affineRestriction (show tgt A ≤ tgt B from h.2) ≫ scalar A := by
  unfold scalar affineRestriction
  rw [Scheme.Hom.appLE_map,Scheme.Hom.map_appLE]

theorem chart_refine {A B : Pair f} (h : A ≤ B) :
    chartMap (I.comap f) (show src A ≤ src B from h.1) ≫ changeChart I B =
       changeChart I A ≫ chartMap I (show tgt A ≤ tgt B from h.2) := by
  unfold chartMap changeChart morphism
  rw [← Spec.map_comp,← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun z ↦ Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ ?_)))
  change (map _ _ _ ((I.comap f).map_ideal (show src A ≤ src B from h.1)).le
    (map _ _ _ (ideal_comap_chart f I _ _ B.property).symm.le z)).val.coeff i =
    (map _ _ _ (ideal_comap_chart f I _ _ A.property).symm.le
    (map _ _ _ (I.map_ideal (show tgt A ≤ tgt B from h.2)).le z)).val.coeff i
  simp only [map_coeff]
  exact congrArg (fun a : Γ(X,(tgt B).val) ⟶ Γ(Y,(src A).val) ↦ a.hom (z.val.coeff i)) (coeff_refine h)

variable (f)
abbrev sourceIso (A : Pair f) := (chartIsPullback (I.comap f) (src A)).flip.isoPullback
def localMap (A : Pair f) : (pullCover f I).X A ⟶ globalDeformation I :=
  (sourceIso f I A).inv ≫ changeChart I A ≫ (gluing I).cover.f (tgt A)

theorem chartOver {T : Scheme.{u}} (J : T.IdealSheafData) {U V : T.affineOpens} (h : U ≤ V) :
    chartMap J h ≫ (gluing J).cover.f V = (gluing J).cover.f U :=
  (gluing J).cover.trans_map (show U ⟶ V from homOfLE h)

theorem localMap_compatible {A B : Pair f} (hh : A ≤ B) :
    (pullCover f I).trans (homOfLE hh) ≫ localMap f I B = localMap f I A := by
  let b := chartMap (I.comap f) (show src A ≤ src B from hh.1)
  have hb : (sourceIso f I A).hom ≫ (pullCover f I).trans (homOfLE hh) =
      b ≫ (sourceIso f I B).hom := by
    apply (cancel_mono ((pullCover f I).f B)).mp
    have hA : (sourceIso f I A).hom ≫ (pullCover f I).f A = (gluing (I.comap f)).cover.f (src A) :=
      IsPullback.isoPullback_hom_fst _
    have hB : (sourceIso f I B).hom ≫ (pullCover f I).f B = (gluing (I.comap f)).cover.f (src B) :=
      IsPullback.isoPullback_hom_fst _
    rw [Category.assoc,Scheme.Cover.trans_map,hA,Category.assoc,hB]
    exact (chartOver _ _).symm
  apply (cancel_epi (sourceIso f I A).hom).mp
  calc
    _ = ((sourceIso f I A).hom ≫ (pullCover f I).trans (homOfLE hh)) ≫ localMap f I B := (Category.assoc ..).symm
    _ = b ≫ changeChart I B ≫ (gluing I).cover.f (tgt B) := by rw [hb,Category.assoc]; simp [localMap]
    _ = changeChart I A ≫ (gluing I).cover.f (tgt A) := by
      rw [←Category.assoc,show b ≫ changeChart I B = _ from chart_refine I hh,Category.assoc,chartOver]
    _ = _ := by simp [localMap]

def morphism : globalDeformation (I.comap f) ⟶ globalDeformation I :=
  (pullCover f I).glueMorphismsOfLocallyDirected (localMap f I)
    (fun u ↦ localMap_compatible f I (leOfHom u))

@[reassoc] theorem morphism_on_chart (A : Pair f) :
    (gluing (I.comap f)).cover.f (src A) ≫ morphism f I =
      changeChart I A ≫ (gluing I).cover.f (tgt A) := by
  have H := (pullCover f I).map_glueMorphismsOfLocallyDirected (localMap f I)
    (fun u ↦ localMap_compatible f I (leOfHom u)) A
  have he : (sourceIso f I A).hom ≫ (pullCover f I).f A =
    (gluing (I.comap f)).cover.f (src A) := IsPullback.isoPullback_hom_fst _
  calc
    _ = ((sourceIso f I A).hom ≫ (pullCover f I).f A) ≫ morphism f I := by rw [he]
    _ = (sourceIso f I A).hom ≫ localMap f I A := by
      rw [Category.assoc]; exact congrArg ((sourceIso f I A).hom ≫ ·) H
    _ = _ := by simp [localMap]
@[reassoc] theorem chartOriginal {T : Scheme.{u}} (J : T.IdealSheafData) (U : T.affineOpens) :
    (gluing J).cover.f U ≫ globalToOriginal J = toOriginal (J.ideal U) ≫ U.property.fromSpec := by
  simpa [Category.assoc] using (chartIsPullback J U).w.symm

@[reassoc] theorem morphism_over :
    morphism f I ≫ globalToOriginal I = globalToOriginal (I.comap f) ≫ f := by
  apply (pullCover f I).hom_ext
  intro A
  apply (cancel_epi (sourceIso f I A).hom).mp
  have he : (sourceIso f I A).hom ≫ (pullCover f I).f A = (gluing (I.comap f)).cover.f (src A) :=
    IsPullback.isoPullback_hom_fst _
  simp only [reassoc_of% he,morphism_on_chart_assoc,chartOriginal,chartOriginal_assoc]
  change NormalDeformation.morphism (scalar A).hom _ _ _ ≫ toOriginal _ ≫ _ = _
  rw [morphism_toOriginal_assoc]
  exact congrArg (fun z ↦ toOriginal ((I.comap f).ideal (src A)) ≫ z)
    (IsAffineOpen.SpecMap_appLE_fromSpec f (tgt A).property (src A).property A.property)

def comparison : globalDeformation (I.comap f) ⟶ pullback f (globalToOriginal I) :=
  pullback.lift (globalToOriginal (I.comap f)) (morphism f I) (morphism_over f I).symm

@[reassoc (attr := simp)] theorem comparison_fst :
    comparison f I ≫ pullback.fst f (globalToOriginal I) = globalToOriginal (I.comap f) :=
  pullback.lift_fst ..
@[reassoc (attr := simp)] theorem comparison_snd :
    comparison f I ≫ pullback.snd f (globalToOriginal I) = morphism f I :=
  pullback.lift_snd ..

end
end ChangeAmbient
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
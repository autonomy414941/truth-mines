/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChangeBaseChart
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace
/-! # Arbitrary base change of geometric vector bundles
Chartwise the morphism sends each linear generator to its true pullback
section. The square of the two geometric vector bundles and their bases is
Cartesian for every base morphism, not just for flat morphisms. -/

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (localBasis)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
namespace ChartDescent
variable {P T : Scheme.{u}} (C : P.OpenCover) [Category* C.I₀] [C.LocallyDirected]
  {D : C.I₀ → Scheme.{u}} (e : ∀ i, D i ≅ C.X i) (k : ∀ i,D i ⟶ T)
  (w : ∀ {i j} (u : i ⟶ j), (e i).hom ≫ C.trans u ≫ (e j).inv ≫ k j = k i)
def mapOfAffineCharts : P ⟶ T :=
  C.glueMorphismsOfLocallyDirected (fun i ↦ (e i).inv ≫ k i) fun t ↦ by
    apply (cancel_epi (e _).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact w t

@[reassoc] theorem mapOfAffineCharts_comp (i : C.I₀) :
    ((e i).hom ≫ C.f i) ≫ mapOfAffineCharts C e k w = k i := by
  have hu : ∀ {i j : C.I₀} (u : i ⟶ j),
      C.trans u ≫ (e j).inv ≫ k j = (e i).inv ≫ k i := by
    intro i j u
    apply (cancel_epi (e i).hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact w u
  rw [Category.assoc]
  exact (congrArg ((e i).hom ≫ ·)
    (C.map_glueMorphismsOfLocallyDirected (fun t ↦ (e t).inv ≫ k t) hu i)).trans
      (Iso.hom_inv_id_assoc ..)

end ChartDescent

namespace VectorTotalSpace.ChangeBase
open Projectivization Relative Projectivization.ChangeBase
variable {X Y : Scheme.{u}} {f : X ⟶ Y} {E : Y.Modules} {d : ℕ} (h : HasLocalFrames E d)

abbrev chartMap (A : Pair f E d) := Spec.map (CommRingCat.ofHom A.graded.toRingHom)

theorem chartCartesian (A : Pair f E d) :
    IsPullback (chartMap A) (VectorTotalSpace.chartProjection ((Scheme.Modules.pullback f).obj E) d A.framed)
      (VectorTotalSpace.chartProjection E d A.target) (f.resLE _ _ A.property) := by
  have H := VectorTotalSpace.framedAffine_cartesian A.scalar (localBasis E d (le_refl A.target))
    ((pulledSectionBasis f A.target.property.choose_spec.2.some A.target.property.choose_spec.1
      A.property).reindex Equiv.ulift.symm)
  apply H.of_iso (Iso.refl _) (Iso.refl _) A.source.property.isoSpec.symm A.target.val.property.isoSpec.symm
  · simp; rfl
  · simp
  · simp
  · apply (cancel_mono A.target.val.val.ι).mp
    rw [Category.assoc,Category.assoc,Scheme.Hom.resLE_comp_ι]
    exact IsAffineOpen.SpecMap_appLE_fromSpec f A.target.val.property A.source.property A.property

abbrev pulledModule := (Scheme.Modules.pullback f).obj E
abbrev pulledCover : (total (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h)).OpenCover := (pairCover f E d h).pullback₁ (VectorTotalSpace.projection (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h))
instance : Preorder (pulledCover (f:=f) h).I₀ := inferInstanceAs (Preorder (Pair f E d))
abbrev affineIso (A : Pair f E d) := (VectorTotalSpace.affineChart_isPullback (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h) A.framed).flip.isoPullback

abbrev image (A : Pair f E d) := chartMap A ≫ (VectorTotalSpace.gluing E d h).cover.f A.target

theorem compatible {A B : Pair f E d} (ab : A ≤ B) :
    (affineIso h A).hom ≫ (pulledCover (f:=f) h).trans (homOfLE ab) ≫ (affineIso h B).inv ≫ image h B =
      image h A := by
  let b := (VectorTotalSpace.chartFunctor (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h)).map
    (homOfLE (show A.framed ≤ B.framed from ab.1))
  let c := (VectorTotalSpace.chartFunctor E d h).map (homOfLE (show A.target ≤ B.target from ab.2))
  have hb : (affineIso h A).hom ≫ (pulledCover (f:=f) h).trans (homOfLE ab) = b ≫ (affineIso h B).hom := by
    apply (cancel_mono ((pulledCover (f:=f) h).f B)).mp
    have hA : (affineIso h A).hom ≫ (pulledCover (f:=f) h).f A = (VectorTotalSpace.gluing _ d (HasLocalFrames.pullback f h)).cover.f A.framed := IsPullback.isoPullback_hom_fst _
    have hB : (affineIso h B).hom ≫ (pulledCover (f:=f) h).f B = (VectorTotalSpace.gluing _ d (HasLocalFrames.pullback f h)).cover.f B.framed := IsPullback.isoPullback_hom_fst _
    rw [Category.assoc,Scheme.Cover.trans_map,hA,Category.assoc,hB]
    exact ((VectorTotalSpace.gluing _ _ (HasLocalFrames.pullback f h)).cover.trans_map
      (show A.framed ⟶ B.framed from homOfLE ab.1)).symm
  have hc : b ≫ chartMap B = chartMap A ≫ c := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
    exact congrArg (fun q ↦ Spec.map (CommRingCat.ofHom q)) (congrArg GradedRingHom.toRingHom (Pair.graded_refine ab).symm)
  rw [←Category.assoc _ _ ((affineIso h B).inv ≫ image h B),hb,Category.assoc,Iso.hom_inv_id_assoc]
  change b ≫ chartMap B ≫ _ = _
  rw [←Category.assoc,hc,Category.assoc]
  exact congrArg (chartMap A ≫ ·) ((VectorTotalSpace.gluing E d h).cover.trans_map
    (show A.target ⟶ B.target from homOfLE ab.2))

def baseChangeMap : total (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h) ⟶ total E d h :=
  ChartDescent.mapOfAffineCharts (pulledCover (f:=f) h) (affineIso h) (image h)
    (fun a ↦ compatible h (leOfHom a))

@[reassoc] theorem onChart (A : Pair f E d) :
    (VectorTotalSpace.gluing (pulledModule (f:=f) (E:=E)) d (HasLocalFrames.pullback f h)).cover.f A.framed ≫ baseChangeMap h =
      chartMap A ≫ (VectorTotalSpace.gluing E d h).cover.f A.target := by
  have hw := ChartDescent.mapOfAffineCharts_comp (pulledCover (f:=f) h) (affineIso h) (image h)
    (fun a ↦ compatible h (leOfHom a)) A
  have hc : (affineIso h A).hom ≫ (pulledCover (f:=f) h).f A =
      (VectorTotalSpace.gluing _ _ (HasLocalFrames.pullback f h)).cover.f A.framed := IsPullback.isoPullback_hom_fst _
  rwa [hc] at hw

theorem isPullback : IsPullback (baseChangeMap (f:=f) h) (VectorTotalSpace.projection _ _ (HasLocalFrames.pullback f h))
    (VectorTotalSpace.projection E d h) f := by
  apply IsPullback.flip
  apply Scheme.isPullback_of_openCover _ _ _ _ (pairCover f E d h)
  intro A
  let e := affineIso h A
  have H := (chartCartesian A).flip.paste_vert (VectorTotalSpace.affineChart_isPullback E d h A.target)
  apply H.of_iso e (.refl _) (.refl _) (.refl _)
  · simp; exact (IsPullback.isoPullback_hom_snd _).symm
  · simp only [Iso.refl_hom,Category.comp_id]
    change _ = e.hom ≫ pullback.fst (VectorTotalSpace.projection _ _ (HasLocalFrames.pullback f h)) A.source.val.ι ≫ baseChangeMap h
    have he : e.hom ≫ pullback.fst (VectorTotalSpace.projection _ _ (HasLocalFrames.pullback f h)) A.source.val.ι =
        (VectorTotalSpace.gluing _ _ (HasLocalFrames.pullback f h)).cover.f A.framed := IsPullback.isoPullback_hom_fst _
    rw [←Category.assoc,he,onChart]
  · simp [Scheme.Hom.resLE_comp_ι,pairCover]
  · simp
end VectorTotalSpace.ChangeBase
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives

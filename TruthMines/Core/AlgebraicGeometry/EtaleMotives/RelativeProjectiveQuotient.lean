/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientFrameCover
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Closed immersion of a relative projective bundle induced by a quotient

For any epimorphism of locally free sheaves on any base scheme,
`P(F) → P(E)` is a closed immersion over the base. Its restriction to
each common affine frame is the Proj map on the actual symmetric algebras. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient
open Relative
open TruthMines.Core.Algebra.SymmetricGrading
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ} (he : HasLocalFrames E e) (hf : HasLocalFrames F f)
variable (q : E ⟶ F) [Epi q]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev pullCover : (projectivization F f hf).OpenCover := (cover he hf).pullback₁ (projection F f hf)
instance : Preorder (pullCover he hf).I₀ := inferInstanceAs (Preorder (Index E F e f))

abbrev sourceIso (A : Index E F e f) := (affineChart_isPullback F f hf A.src).flip.isoPullback

def localMap (A : Index E F e f) : (pullCover he hf).X A ⟶ projectivization E e he :=
  (sourceIso hf A).inv ≫ chart he hf q A ≫ chartIn E e he A.tgt

theorem localMap_compatible {A B : Index E F e f} (h : A ≤ B) :
    (pullCover he hf).trans (homOfLE h) ≫ localMap he hf q B = localMap he hf q A := by
  let b := (chartFunctor F f hf).map (homOfLE (show A.src ≤ B.src from h))
  let c := (chartFunctor E e he).map (homOfLE (show A.tgt ≤ B.tgt from h))
  have hb : (sourceIso hf A).hom ≫ (pullCover he hf).trans (homOfLE h) = b ≫ (sourceIso hf B).hom := by
    apply (cancel_mono ((pullCover he hf).f B)).mp
    have hA : (sourceIso hf A).hom ≫ (pullCover he hf).f A = chartIn F f hf A.src := IsPullback.isoPullback_hom_fst _
    have hB : (sourceIso hf B).hom ≫ (pullCover he hf).f B = chartIn F f hf B.src := IsPullback.isoPullback_hom_fst _
    rw [Category.assoc,Scheme.Cover.trans_map,hA,Category.assoc,hB]
    exact (chartOver F f hf (show A.src ≤ B.src from h)).symm
  have hc : b ≫ chart he hf q B = chart he hf q A ≫ c := by
    change Proj.map _ _ ≫ Proj.map _ _ = Proj.map _ _ ≫ Proj.map _ _
    rw [←Proj.map_comp,←Proj.map_comp]; congr 1; exact graded_naturality q h
  apply (cancel_epi (sourceIso hf A).hom).mp
  calc
    _ = ((sourceIso hf A).hom ≫ (pullCover he hf).trans (homOfLE h)) ≫ localMap he hf q B := (Category.assoc ..).symm
    _ = b ≫ chart he hf q B ≫ chartIn E e he B.tgt := by rw [hb,Category.assoc]; simp [localMap]
    _ = chart he hf q A ≫ chartIn E e he A.tgt := by
      rw [←Category.assoc,hc,Category.assoc]
      exact congrArg (fun m ↦ chart he hf q A ≫ m) (chartOver E e he (show A.tgt ≤ B.tgt from h))
    _ = _ := by simp [localMap]

/-- The morphism of genuine projective bundles associated to an epimorphism of locally free sheaves. -/
def map : projectivization F f hf ⟶ projectivization E e he :=
  (pullCover he hf).glueMorphismsOfLocallyDirected (localMap he hf q)
    (fun a ↦ localMap_compatible he hf q (leOfHom a))

@[reassoc] theorem map_on_chart (A : Index E F e f) :
    chartIn F f hf A.src ≫ map he hf q = chart he hf q A ≫ chartIn E e he A.tgt := by
  have H := (pullCover he hf).map_glueMorphismsOfLocallyDirected (localMap he hf q)
    (fun a ↦ localMap_compatible he hf q (leOfHom a)) A
  have hj : (sourceIso hf A).hom ≫ (pullCover he hf).f A = chartIn F f hf A.src := IsPullback.isoPullback_hom_fst _
  change (pullCover he hf).f A ≫ map he hf q = localMap he hf q A at H
  rw [←hj,Category.assoc,H]
  simp [localMap]

@[reassoc] theorem map_over : map he hf q ≫ projection E e he = projection F f hf := by
  apply (pullCover he hf).hom_ext
  intro A
  apply (cancel_epi (sourceIso hf A).hom).mp
  have hj : (sourceIso hf A).hom ≫ (pullCover he hf).f A = chartIn F f hf A.src := IsPullback.isoPullback_hom_fst _
  simp only [← Category.assoc,hj,map_on_chart]
  rw [Category.assoc]
  rw [←(affineChart_isPullback E e he A.tgt).w,←(affineChart_isPullback F f hf A.src).w]
  change chart he hf q A ≫ (affineProjection ≫ _) ≫ _ = (affineProjection ≫ _) ≫ _
  simp only [Category.assoc]
  rw [←Category.assoc,show chart he hf q A ≫ affineProjection = affineProjection from affineQuotientMap_over _ _]

theorem chart_cartesian (A : Index E F e f) :
    IsPullback (chart he hf q A) (chartIn F f hf A.src) (chartIn E e he A.tgt) (map he hf q) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (map_on_chart he hf q A)
  rw [chartRange,chartRange,←Scheme.Hom.comp_preimage,map_over]

instance : IsClosedImmersion (map he hf q) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsClosedImmersion)
  intro x
  obtain ⟨_,⟨A,rfl⟩,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
    (index_basis he hf) (TopologicalSpace.Opens.mem_top (projection E e he x))
  let j := chartIn E e he A.tgt
  refine ⟨j.opensRange,?_,?_⟩
  · change x ∈ (chartIn _ _ _ _).opensRange
    rw [chartRange]; exact hx
  · let P : MorphismProperty Scheme.{u} := @IsClosedImmersion
    apply (P.arrow_mk_iso_iff (morphismRestrictOpensRange (map he hf q) j)).mpr
    change IsClosedImmersion (pullback.snd (map he hf q) (chartIn E e he A.tgt))
    rw [← (chart_cartesian he hf q A).flip.isoPullback_inv_snd]
    infer_instance

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.Quotient

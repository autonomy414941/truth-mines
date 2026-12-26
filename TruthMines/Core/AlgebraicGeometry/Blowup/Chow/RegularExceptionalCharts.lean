/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.RegularCompletionCharts
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalLineCharts
public import TruthMines.Core.Geometry.EtaleMotives.RelativeProjectiveBundleChow

/-! # Framed charts of the exceptional divisor of a regular embedding

The conormal sheaf of the exceptional divisor is the positive polarization,
not the normal line. The identification below is induced by the actual
conormal-to-associated-graded map. It does not assume smoothness of the
ambient scheme or use geometric points in place of the fibre product. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation Projectivization
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ)
  (h : LocallyRegularSequence I c) (U : FramedAmbient I c)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "E" => conormalModule I
local notation "b" => U.property.some
local notation "K" => I.ideal U.val
local notation "V" => frameU I c U.val b
local notation "F" => regularChartGraded I c h U.val b
local notation "G" => inverseGraded I c h U.val b

theorem chartForwardOnto : Function.Surjective (F) := by
  intro y
  obtain ⟨x,hx⟩ := (framedBijective I c h U.val b).2 y
  exact ⟨x,hx⟩

theorem chartInverseOnto : Function.Surjective (G) := by
  intro x
  exact ⟨F x,(framedEquiv I c h U.val b).symm_apply_apply x⟩

def gradedInverseProjIso {A B σ τ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒜) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (fg : f.comp g = GradedRingHom.id _) (gf : g.comp f = GradedRingHom.id _) :
    Proj ℬ ≅ Proj 𝒜 where
  hom := Proj.map f (ProjectiveSpace.quotient_irrelevant f hf)
  inv := Proj.map g (ProjectiveSpace.quotient_irrelevant g hg)
  hom_inv_id := by rw [← Proj.map_comp]; simp only [fg,Proj.map_id]
  inv_hom_id := by rw [← Proj.map_comp]; simp only [gf,Proj.map_id]

/-- The affine-base isomorphism uses the actual sections of the conormal
sheaf on the framed open, rather than an independently chosen free module. -/
def regularExceptionalChartIso : projectivizedNormal K ≅
    affineProjectivization (Relative.sectionRing E c V) (Relative.sectionModule E c V) := by
  have fg : (F).comp G = GradedRingHom.id _ := by
    apply DFunLike.ext; intro x; exact (framedEquiv I c h U.val b).apply_symm_apply x
  have gf : (G).comp F = GradedRingHom.id _ := by
    apply DFunLike.ext; intro x; exact (framedEquiv I c h U.val b).symm_apply_apply x
  exact gradedInverseProjIso F G (chartForwardOnto I c h U) (chartInverseOnto I c h U) fg gf

private theorem overBaseOfGradedMap {A B σ τ R S : Type u}
    [CommRing A] [CommRing B] [CommRing R] [CommRing S]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
    (f : 𝒜 →+*ᵍ ℬ) (hf : Function.Surjective f) (e : Proj ℬ ≅ Proj 𝒜)
    (he : e.hom = Proj.map f (ProjectiveSpace.quotient_irrelevant f hf))
    (a : R →+* 𝒜 0) (w : S →+* ℬ 0) (r : R →+* S)
    (hs : ∀ x, f (a x).val = (w (r x)).val) :
    e.hom ≫ (Proj.toSpecZero 𝒜 ≫ Spec.map (CommRingCat.ofHom a)) =
      (Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom w)) ≫ Spec.map (CommRingCat.ofHom r) := by
  rw [he,Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp]
  exact ProjectiveSpace.projMap_over_scalars f _ a (w.comp r) hs

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem regularExceptionalChart_overAffine :
    (regularExceptionalChartIso I c h U).hom ≫ affineProjection =
      exceptionalProjection K ≫ Spec.map (baseRead I U.val).hom := by
  exact overBaseOfGradedMap F (chartForwardOnto I c h U) (regularExceptionalChartIso I c h U) rfl
    (Projectivization.scalarZero (R := Relative.sectionRing E c V) (M := Relative.sectionModule E c V))
    (normalScalar K) (baseRead I U.val).hom.hom (comparison_commutes_base I c h U.val b)

/-- The pullback of the actual ideal of the exceptional divisor, on the
divisor. The dual is the negative tautological line. -/
abbrev exceptionalConormalLine := (Scheme.Modules.pullback (divisorInBlowup I)).obj
  (ambientIdealModule (divisorInBlowup I).ker)

def exceptionalConormalOnChart :
    (Scheme.Modules.pullback (exceptionalChartInclusion I U.val)).obj (exceptionalConormalLine I) ≅
      ProjTwist.moduleSheaf (normalHomogeneous K) 1 :=
  (Scheme.Modules.pullbackComp _ _).app _ ≪≫
  (Scheme.Modules.pullbackCongr (exceptionalChartInclusion_toBlowup I U.val)).app _ ≪≫
  ((Scheme.Modules.pullbackComp (exceptionalEmbedding K) (reesChartIn I U.val)).app _).symm ≪≫
  (Scheme.Modules.pullback (exceptionalEmbedding K)).mapIso (exceptionalIdealOnAffine I U.val) ≪≫
  reesTwistOnExceptional K 1

/-- Transport a twist through a chart isomorphism, without unfolding any
structure sheaves or the graded rings used in the chart. -/
def inverseChartLine {B C D : Scheme.{u}} (e : B ≅ C) (j : B ⟶ D)
    (L : D.Modules) (T : C.Modules) (S : B.Modules)
    (a : (Scheme.Modules.pullback j).obj L ≅ S)
    (matchingTwist : (Scheme.Modules.pullback e.hom).obj T ≅ S) :
    (Scheme.Modules.pullback (e.inv ≫ j)).obj L ≅ T := by
  let A := Scheme.Modules.pullback e.inv
  calc
    _ ≅ A.obj ((Scheme.Modules.pullback j).obj L) :=
      ((Scheme.Modules.pullbackComp e.inv j).app _).symm
    _ ≅ A.obj S := A.mapIso a
    _ ≅ A.obj ((Scheme.Modules.pullback e.hom).obj T) := A.mapIso matchingTwist.symm
    _ ≅ (Scheme.Modules.pullback (e.inv ≫ e.hom)).obj T := (Scheme.Modules.pullbackComp _ _).app _
    _ ≅ T := by rw [e.inv_hom_id]; exact (Scheme.Modules.pullbackId _).app T

/-- A typed form of restriction of the tautological twist. The displayed
morphism is arbitrary, with its graded presentation recorded by equality. -/
def symmetricLineOverChartMap (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]
    {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {ℬ : ℕ → τ} [GradedRing ℬ] (f : gradedPiece R M →+*ᵍ ℬ) (hf : Function.Surjective f)
    (u : Proj ℬ ⟶ Proj (gradedPiece R M))
    (hu : u = Proj.map f (ProjectiveSpace.quotient_irrelevant f hf)) :
    (Scheme.Modules.pullback u).obj (ProjTwist.moduleSheaf (gradedPiece R M) 1) ≅
      ProjTwist.moduleSheaf ℬ 1 := by
  subst u
  exact symmetricQuotientTwistIso R M f hf 1

theorem regularExceptionalChart_hom :
    (regularExceptionalChartIso I c h U).hom =
      Proj.map F (ProjectiveSpace.quotient_irrelevant F (chartForwardOnto I c h U)) := rfl

/-- The true symmetric-algebra twist pulled back by the forward chart. -/
def exceptionalForwardTwist :=
  @symmetricLineOverChartMap Γ(I.subscheme,centerOpen I U.val) Γ(E,centerOpen I U.val) _ _ _
    (normalRing K) (Submodule (Γ(X,U.val.val) ⧸ K) (normalRing K)) _ _ _
    (normalHomogeneous K) (normalGrading K) F (chartForwardOnto I c h U)
    (regularExceptionalChartIso I c h U).hom (regularExceptionalChart_hom I c h U)

set_option maxHeartbeats 600000 in
def exceptionalChartTwist :
    (Scheme.Modules.pullback ((regularExceptionalChartIso I c h U).inv ≫
      exceptionalChartInclusion I U.val)).obj (exceptionalConormalLine I) ≅
        affineTwist (R := Relative.sectionRing E c V) (M := Relative.sectionModule E c V) :=
  inverseChartLine (regularExceptionalChartIso I c h U) (exceptionalChartInclusion I U.val)
    (exceptionalConormalLine I) (affineTwist (R := Relative.sectionRing E c V)
      (M := Relative.sectionModule E c V)) (ProjTwist.moduleSheaf (normalHomogeneous K) 1)
    (exceptionalConormalOnChart I c U) (exceptionalForwardTwist I c h U)

abbrev exceptionalBaseChartIso :
    Spec (.of (Γ(X,U.val.val) ⧸ K)) ≅ (centerOpen I U.val).toScheme :=
  (asIso (Spec.map (baseRead I U.val).hom)) ≪≫ (centerOpen_affine I U.val).isoSpec.symm

theorem regularExceptionalChart_cartesian :
    IsPullback ((regularExceptionalChartIso I c h U).inv ≫ exceptionalChartInclusion I U.val)
      (Relative.localProjection E c V) (divisorOverCenter I) (centerOpen I U.val).ι := by
  let e := regularExceptionalChartIso I c h U
  let d := exceptionalBaseChartIso I c U
  apply (projectivizedNormal_chart I U.val).flip.of_iso e (.refl _) d (.refl _)
  · simp [e]
  · change exceptionalProjection K ≫ Spec.map (baseRead I U.val).hom ≫ _ =
      e.hom ≫ affineProjection ≫ _
    rw [←Category.assoc,←regularExceptionalChart_overAffine I c h U,Category.assoc]
    rfl
  · simp
  · simpa [d,exceptionalBaseChartIso] using (baseRead_overCenter I c U).symm

/-- Over the scheme-theoretic regular centre, the exceptional divisor with
its actual conormal line is a polarized projective bundle. In particular,
the projective bundle formula applies over singular and nonreduced bases. -/
theorem exceptional_isPolarizedBundle {k : Type u} [Field k] (n : ℕ)
    (H : LocallyRegularSequence I (n+1)) (s : I.subscheme ⟶ Spec (.of k)) [IsSeparated s] :
    ProjectiveSpace.IsPolarizedBundle n k (divisorOverCenter I) s (exceptionalConormalLine I) := by
  intro x
  obtain ⟨B,hx,hb,_⟩ := goodChart_at I (n+1) H x
  let Q : FramedAmbient I (n+1) := ⟨B,hb⟩
  let W := frameU I (n+1) B Q.property.some
  refine ⟨centerOpen I B,hx,Relative.finiteChartOfSymmetric E n s W (divisorOverCenter I) (exceptionalConormalLine I)
    ((regularExceptionalChartIso I (n+1) H Q).inv ≫ exceptionalChartInclusion I B) ?_ ?_⟩
  · exact regularExceptionalChart_cartesian I (n+1) H Q
  · exact exceptionalChartTwist I (n+1) H Q
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end

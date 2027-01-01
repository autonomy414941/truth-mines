/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionOverCenter
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.NormalGenerators

/-! # The affine dehomogenization agrees with the global normal-cone open

The identification on the open where the compactifying variable is
nonzero uses the actual quotient of the Rees chart by the time
parameter. Its inclusion in the global exceptional divisor commutes
with the pre-existing affine atlas of the normal cone. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
attribute [local instance] completionRing
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "L" => center I
local notation "t" => timeGenerator I

private theorem vertexChart_specialization (r : standardChart L t) :
    vertexChartEquiv I (exceptionalChartMap L t r) =
      specialize I (timeChartEquiv I (blowupChartEquiv L t r)) := by
  have h : (exceptionalChartQuotient L t).symm (exceptionalChartMap L t r) =
      Ideal.Quotient.mk _ r := by
    apply (exceptionalChartQuotient L t).injective
    rw [RingEquiv.apply_symm_apply]
    rfl
  simp only [vertexChartEquiv, RingEquiv.trans_apply, h]
  rfl

/-- The open dehomogenization of the actual polynomial normal algebra,
as a map into its projective spectrum. -/
def affineConeIntoCompletion : Spec (.of (normalRing I)) ⟶ completedConeProj I :=
  (affineConeOpenIso I).inv ≫ (Proj.basicOpen (completionComponent I) X).ι

instance : IsOpenImmersion (affineConeIntoCompletion I) := by
  unfold affineConeIntoCompletion; infer_instance

theorem affineConeIntoCompletion_range :
    (affineConeIntoCompletion I).opensRange = Proj.basicOpen (completionComponent I) X :=
  (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Scheme.Opens.opensRange_ι _)

private theorem affineConeIntoCompletion_normal :
    affineConeIntoCompletion I ≫ (projectiveCompletionIso I).inv =
      Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Proj.awayι (normalHomogeneous L) (initialFormMap L (parameter L t)) ((initialFormMap L).map_mem (parameter_mem L t)) zero_lt_one := by
  apply (cancel_mono (projectiveCompletionIso I).hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  simp only [affineConeIntoCompletion,affineConeOpenIso,Iso.trans_inv,Iso.symm_inv,asIso_hom,
    Category.assoc,morphismRestrict_ι,Scheme.isoOfEq_inv_ι_assoc,Proj.awayι]
  rfl

private theorem exceptional_chart_whisker {S : Type u} [CommRing S] (K : Ideal S) (a : K)
    {T : Scheme.{u}} (f : T ⟶ Spec (.of (normalChart K a))) :
    f ≫ Proj.awayι (normalHomogeneous K) (initialFormMap K (parameter K a))
        ((initialFormMap K).map_mem (parameter_mem K a)) zero_lt_one ≫ exceptionalEmbedding K =
      f ≫ Spec.map (CommRingCat.ofHom (exceptionalChartMap K a)) ≫
        Proj.awayι (reesPiece K) (parameter K a) (parameter_mem K a) zero_lt_one :=
  congrArg (f ≫ ·) (exceptionalEmbedding_chart K a).w.symm

private theorem chart_via_dehomogenization {S : Type u} [CommRing S] (K : Ideal S) (a : K) :
    chartInclusion K a = Spec.map (CommRingCat.ofHom (blowupChartEquiv K a).toRingHom) ≫
      Proj.awayι (reesPiece K) (parameter K a) (parameter_mem K a) zero_lt_one := by
  simp only [chartInclusion,chartIso,Iso.trans_inv,Iso.symm_inv,Proj.awayι,Category.assoc]
  rfl

private theorem vertex_specialization_maps :
    Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (exceptionalChartMap L t)) =
    coneInclusion I ≫
      (Scheme.Spec.mapIso (timeChartEquiv I).toCommRingCatIso.op).hom ≫
      Spec.map (CommRingCat.ofHom (blowupChartEquiv L t).toRingHom) := by
  unfold coneInclusion
  change _ = Spec.map (@CommRingCat.ofHom (extendedRees I) (normalRing I) inferInstance (Ideal.Quotient.commRing _) (specialize I)) ≫
    Spec.map (@CommRingCat.ofHom (affineAlgebra L t) (extendedRees I) inferInstance inferInstance (timeChartEquiv I).toRingHom) ≫ _
  rw [←Spec.map_comp,←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext (vertexChart_specialization I))

private theorem vertex_to_blowup :
    Spec.map (CommRingCat.ofHom (vertexChartEquiv I).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (exceptionalChartMap L t)) ≫
      Proj.awayι (reesPiece L) (parameter L t) (parameter_mem L t) zero_lt_one =
      coneInclusion I ≫ deformationInclusion I := by
  rw [deformationInclusion,chart_via_dehomogenization L t,← Category.assoc,vertex_specialization_maps,Category.assoc,Category.assoc]

theorem affineConeIntoCompletion_blowup :
    affineConeIntoCompletion I ≫ (projectiveCompletionIso I).inv ≫ exceptionalEmbedding L =
      coneInclusion I ≫ deformationInclusion I := by
  rw [← Category.assoc,affineConeIntoCompletion_normal,Category.assoc,exceptional_chart_whisker L t]
  exact vertex_to_blowup I

open HomogeneousLocalization
open scoped Polynomial
local instance normalCoeffRing (K : Ideal R) : CommRing (normalRing K) := Ideal.Quotient.commRing _

/-- Universal chart specialization for a homomorphism sending the distinguished coordinate to one. -/
def evaluateHomogeneousChartAtOne {A B σ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G]
    (z : A) (f : A →+* B) (h : f z = 1) : Away G z →+* B :=
  (IsLocalization.Away.lift (S := Localization.Away z) (g := f) z (by rw [h]; exact isUnit_one)).comp
    (algebraMap (Away G z) _)

private theorem evaluateUnit_mk {A B σ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G]
    (z : A) (hz : z ∈ G 1) (f : A →+* B) (h : f z = 1)
    (n : ℕ) (p : A) (hp : p ∈ G (n • 1)) :
    evaluateHomogeneousChartAtOne G z f h (Away.mk G hz n p hp) = f p := by
  let l : Localization.Away z →+* B :=
    IsLocalization.Away.lift (g := f) z (by rw [h]; exact isUnit_one)
  let d : Submonoid.powers z := ⟨z^n,n,rfl⟩
  have hd (v : A) : l (algebraMap A _ v) = f v := IsLocalization.Away.lift_eq _ _ _
  have e := congrArg l (IsLocalization.mk'_spec (Localization.Away z) p d)
  change l (IsLocalization.mk' _ p d * algebraMap _ _ d.val) = _ at e
  rw [map_mul,hd,hd] at e
  change l (Localization.mk p d) = _
  rw [Localization.mk_eq_mk'_apply]
  simpa only [d,map_pow,h,one_pow,mul_one] using e

local notation "z" => initialFormMap L (parameter L t)
private def vertexNumerator : normalRing L →+* normalRing I :=
  (evalRingHom (1 : normalRing I)).comp (conormalCompletionEquiv I).symm.toRingHom

private theorem vertexNumerator_time : vertexNumerator I z = 1 := by
  change ((conormalCompletionEquiv I).symm (normalLinearInitial L t)).eval 1 = _
  rw [←completion_time_initial I,RingEquiv.symm_apply_apply,eval_X]

private def vertexEvaluate : normalChart L t →+* normalRing I :=
  evaluateHomogeneousChartAtOne (A := normalRing L) (B := normalRing I) (normalHomogeneous L) z (vertexNumerator I) (vertexNumerator_time I)

private theorem vertexEvaluate_frac (n : ℕ) (a : Polynomial R) (ha : a ∈ L^n) :
    vertexEvaluate I (exceptionalChartMap L t (frac L t n a ha)) =
      vertexNumerator I (initialFormMap L (reesMonomial L n a ha)) := by
  unfold exceptionalChartMap frac
  rw [Away.map_mk]
  exact evaluateUnit_mk (A := normalRing L) (B := normalRing I) (normalHomogeneous L) z _ (vertexNumerator I) (vertexNumerator_time I) n _ _

private theorem direction_frac (a : I) :
    blowupChartEquiv L t (frac L t 1 (C a.val) (by rw [pow_one]; exact (spatialGenerator I a).property)) =
      generator L t (spatialGenerator I a) := by
  apply Subtype.ext
  exact (blowupChartEquiv_monomial_val L t 1 (C a.val) _ _).trans (by simp [generator,ratio,spatialGenerator])

private theorem vertex_actual_base (r : R) :
    vertexChartEquiv I (exceptionalChartMap L t (chartScalar L t (C r))) =
      algebraMap R (normalRing I) r := by
  rw [vertexChart_specialization,blowupChartEquiv_chartScalar]
  change specialize I (comparison I (algebraMap _ _ (C r))) = _
  rw [comparison_base,polynomialTime_C,specialize_constant]

private theorem vertex_actual_direction (a : I) :
    vertexChartEquiv I (exceptionalChartMap L t
      (frac L t 1 (C a.val) (by rw [pow_one]; exact (spatialGenerator I a).property))) =
      normalLinearInitial I a := by
  rw [vertexChart_specialization,direction_frac]
  exact (congrArg (specialize I) (comparison_direction I a)).trans (specialize_extendedDirection I a)

private theorem vertex_evaluate_eq : vertexEvaluate I = (vertexChartEquiv I).toRingHom := by
  let e := vertexChartEquiv I
  let u := vertexEvaluate I
  have h : u.comp e.symm.toRingHom = RingHom.id _ := by
    apply normal_hom_ext (B := normalRing I) I _ _
    · intro r
      change u (e.symm (algebraMap R (normalRing I) r)) = _
      have hv : e.symm (algebraMap R (normalRing I) r) =
          exceptionalChartMap L t (chartScalar L t (C r)) := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        exact (vertex_actual_base I r).symm
      rw [hv]
      change vertexEvaluate I (exceptionalChartMap L t (frac L t 0 (C r) _)) = _
      rw [vertexEvaluate_frac]
      change ((conormalCompletionEquiv I).symm (algebraMap R[X] (normalRing L) (C r))).eval 1 = _
      rw [←completion_base I r,RingEquiv.symm_apply_apply,eval_C, RingHom.id_apply]
    · intro a
      change u (e.symm (normalLinearInitial I a)) = _
      have hv : e.symm (normalLinearInitial I a) =
          exceptionalChartMap L t (frac L t 1 (C a.val) (by rw [pow_one]; exact (spatialGenerator I a).property)) := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply]
        exact (vertex_actual_direction I a).symm
      rw [hv]
      change vertexEvaluate I (exceptionalChartMap L t (frac L t 1 (C a.val) _)) = _
      rw [vertexEvaluate_frac]
      change ((conormalCompletionEquiv I).symm (normalLinearInitial L (spatialGenerator I a))).eval 1 = _
      rw [←completion_constant_initial I a,RingEquiv.symm_apply_apply,eval_C, RingHom.id_apply]
  apply RingHom.ext
  intro x
  have h' := DFunLike.congr_fun h (e x)
  change u (e.symm (e x)) = e x at h'
  rwa [RingEquiv.symm_apply_apply] at h'


theorem completionVariable_mem_one : (X : (normalRing I)[X]) ∈ completionComponent I 1 := by
  rw [completionComponent,pow_one]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- The intrinsic affine chart map evaluates the extra polynomial
coordinate at one, not at zero. -/
def affineDehomogenize : Away (completionComponent I) (X : (normalRing I)[X]) →+* normalRing I :=
  evaluateHomogeneousChartAtOne (A := (normalRing I)[X]) (B := normalRing I) (completionComponent I) X (evalRingHom (1 : normalRing I)) (Polynomial.eval_X (x := (1 : normalRing I)))

/-- Every homogeneous fraction p(S)/Sⁿ on D₊(S) has value p(1). -/
theorem affineDehomogenize_mk (n : ℕ) (p : (normalRing I)[X])
    (hp : p ∈ completionComponent I (n • 1)) :
    affineDehomogenize I (Away.mk _ (completionVariable_mem_one I) n p hp) = p.eval 1 :=
  evaluateUnit_mk (A := (normalRing I)[X]) (B := normalRing I) (completionComponent I) X (completionVariable_mem_one I) (evalRingHom (1 : normalRing I)) (Polynomial.eval_X (x := (1 : normalRing I))) n p hp

private theorem change_chart_coordinate {A B σ : Type u} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] (G : ℕ → σ) [GradedRing G] (f : A →+* B)
    {x y : A} (hxy : x=y) (hx : x ∈ G 1) (hy : y ∈ G 1) (fx : f x=1) (fy : f y=1) :
    Spec.map (CommRingCat.ofHom (evaluateHomogeneousChartAtOne G x f fx)) ≫ Proj.awayι G x hx zero_lt_one =
      Spec.map (CommRingCat.ofHom (evaluateHomogeneousChartAtOne G y f fy)) ≫ Proj.awayι G y hy zero_lt_one := by
  subst y; rfl

/-- Native S=1 dehomogenization gives the same open immersion as the
geometric deformation cone (in particular it agrees over the centre). -/
@[reassoc] theorem affineConeIntoCompletion_dehomogenize :
    affineConeIntoCompletion I =
      Spec.map (CommRingCat.ofHom (affineDehomogenize I)) ≫
        Proj.awayι (completionComponent I) X (completionVariable_mem_one I) zero_lt_one := by
  let F := completionToNormal I
  let f := vertexNumerator I
  let h : F X = z := completion_time_initial I
  have hx : f (F X)=1 := by rw [h]; exact vertexNumerator_time I
  let v := evaluateHomogeneousChartAtOne (A := normalRing L) (B := normalRing I) (normalHomogeneous L) (F X) f hx
  have hv : v.comp (Away.map F X) = affineDehomogenize I := by
    apply RingHom.ext
    intro a
    obtain ⟨d,p,hp,rfl⟩ := Away.mk_surjective _ (completionVariable_mem_one I) a
    simp only [RingHom.comp_apply,Away.map_mk]
    rw [affineDehomogenize_mk]
    change evaluateHomogeneousChartAtOne _ _ f hx _ = _
    rw [evaluateUnit_mk]
    change ((conormalCompletionEquiv I).symm ((conormalCompletionEquiv I) p)).eval 1 = _
    rw [RingEquiv.symm_apply_apply]
  have hc := change_chart_coordinate (normalHomogeneous L) f h.symm
    ((initialFormMap L).map_mem (parameter_mem L t)) (F.map_mem (completionVariable_mem_one I))
    (vertexNumerator_time I) hx
  have e := congrArg (· ≫ (projectiveCompletionIso I).hom) (affineConeIntoCompletion_normal I)
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id] at e
  rw [e, ←vertex_evaluate_eq, ←Category.assoc]
  refine (congrArg (· ≫ (projectiveCompletionIso I).hom) hc).trans ?_
  rw [Category.assoc]
  change _ ≫ Proj.awayι _ _ _ _ ≫ Proj.map F _ = _
  rw [Proj.awayι_comp_map,←Category.assoc,←Spec.map_comp,←CommRingCat.ofHom_comp,hv]

/-- The canonical map on chart rings is bijective, since it induces the
already identified affine cone isomorphism on the actual distinguished open. -/
theorem affineDehomogenize_bijective : Function.Bijective (affineDehomogenize I) := by
  let a := @CommRingCat.ofHom (Away (completionComponent I) (X : (normalRing I)[X])) (normalRing I) inferInstance (Ideal.Quotient.commRing _) (affineDehomogenize I)
  let h := completionVariable_mem_one I
  let e := Proj.basicOpenIsoSpec (completionComponent I) X h zero_lt_one
  have hv : Spec.map a = (affineConeOpenIso I).inv ≫ e.hom := by
    apply (cancel_mono (Proj.awayι (completionComponent I) X h zero_lt_one)).mp
    rw [←affineConeIntoCompletion_dehomogenize]
    simp only [affineConeIntoCompletion,Proj.awayι,Category.assoc,e,Iso.hom_inv_id_assoc]
  have : IsIso (Scheme.Spec.map a.op) := show IsIso (Spec.map a) from hv ▸ inferInstance
  have : IsIso a.op := isIso_of_reflects_iso _ Scheme.Spec
  have : IsIso a := isIso_of_op a
  exact (ConcreteCategory.isIso_iff_bijective a).mp inferInstance

/-- D₊(S)'s actual coordinate ring is the whole conormal algebra. -/
def affineDehomogenization :
    Away (completionComponent I) (X : (normalRing I)[X]) ≃+* normalRing I :=
  RingEquiv.ofBijective (affineDehomogenize I) (affineDehomogenize_bijective I)

variable {X : Scheme.{u}} (𝓘 : X.IdealSheafData)
local instance : Quiver.IsThin (gluing 𝓘).cover.I₀ := inferInstanceAs (Quiver.IsThin X.affineOpens)

@[reassoc] theorem affineConeIntoCompletion_global (U : X.affineOpens) :
    affineConeIntoCompletion (𝓘.ideal U) ≫ completedConeChart 𝓘 U =
      (coneGluing 𝓘).cover.f U ≫ coneInExceptional 𝓘 := by
  apply (cancel_mono (divisorInBlowup (𝓘.map (infinitySection X)))).mp
  simp only [completedConeChart,Category.assoc,exceptionalOnInfinityChart_over,coneInExceptional_over]
  rw [←(coneChartCartesian 𝓘 U).w_assoc,deformationInInfinity_chart]
  simpa only [Category.assoc] using congrArg (· ≫ infinityReesChart 𝓘 U) (affineConeIntoCompletion_blowup (𝓘.ideal U))

/-- The affine normal chart is the inverse image of the actual completed
chart. Its map is the inclusion of the distinguished standard open D₊(S). -/
theorem affineConeIntoCompletion_cartesian (U : X.affineOpens) :
    IsPullback (affineConeIntoCompletion (𝓘.ideal U)) ((coneGluing 𝓘).cover.f U)
      (completedConeChart 𝓘 U) (coneInExceptional 𝓘) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (affineConeIntoCompletion_global 𝓘 U).symm
  apply TopologicalSpace.Opens.ext
  change (coneInExceptional 𝓘) ⁻¹' (Set.range (completedConeChart 𝓘 U)) =
    Set.range ((coneGluing 𝓘).cover.f U)
  ext x
  have h₁ := Set.ext_iff.mp (range_of_pullback_square (completedConeChart_overCenter 𝓘 U).flip)
    (coneInExceptional 𝓘 x)
  have h₂ := Set.ext_iff.mp (range_of_pullback_square (closedCenterCartesian 𝓘 U).flip)
    (exceptionalToOldCenter 𝓘 (coneInExceptional 𝓘 x))
  have h₃ := Set.ext_iff.mp (range_of_pullback_square (coneChartCartesian 𝓘 U).flip) x
  have h₄ := Set.ext_iff.mp (range_of_pullback_square (chartIsPullback 𝓘 U).flip)
    (globalConeInclusion 𝓘 x)
  have hc := congrArg (fun m ↦ m x) (coneInExceptional_overCenter 𝓘)
  have hx := square_apply (normalConeToCenter_ambient 𝓘) x
  have e : 𝓘.subschemeι (exceptionalToOldCenter 𝓘 (coneInExceptional 𝓘 x)) =
      globalToOriginal 𝓘 (globalConeInclusion 𝓘 x) :=
    (congrArg 𝓘.subschemeι hc).trans hx
  exact (h₁.trans h₂).trans (((congrArg (· ∈ Set.range U.val.ι) e).to_iff).trans (h₃.trans h₄).symm)

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end

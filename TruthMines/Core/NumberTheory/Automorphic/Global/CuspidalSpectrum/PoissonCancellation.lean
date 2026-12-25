/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.PeriodKernel
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.CrossShear
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.VectorAverage
import TruthMines.Core.NumberTheory.Arith.Thesis.Unfold

@[expose] public section
noncomputable section
set_option autoImplicit false
open Function Matrix Set MeasureTheory MeasureTheory.Measure NumberField Filter
open scoped Classical BigOperators ENNReal Pointwise Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.LinearAlgebra.GeneralLinear
namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (b : Fin n→ℕ) (hb : Monotone b)

local instance (r : Pattern n) : SecondCountableTopology (r.grp (Adele K)) :=
  (homeomorphCoords r K).secondCountableTopology

def rationalInternalRadicalEquiv :
    rationalSubgroup (internalPattern b) K × rationalSubgroup (Pattern.ofLT b) K ≃
      rationalSubgroup (Pattern.full n) K :=
  Equiv.ofBijective (fun wv=>rationalInternalInclusion b wv.1*rationalRadicalInclusion b hb wv.2) (by
    constructor
    · rintro ⟨w₁,v₁⟩ ⟨w₂,v₂⟩ h
      have hw := congrArg (rationalInternalProjection b hb) h
      simp only [map_mul,rationalInternalProjection_inclusion,rationalInternalProjection_radical,mul_one] at hw
      subst w₂
      refine Prod.ext (show w₁=w₁ from rfl) ?_
      change rationalInternalInclusion b w₁*rationalRadicalInclusion b hb v₁ =
        rationalInternalInclusion b w₁*rationalRadicalInclusion b hb v₂ at h
      have hv := mul_left_cancel h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : rationalSubgroup (Pattern.full n) K => x.val.val) hv
    · intro γ
      let w := rationalInternalProjection b hb γ
      have hproj : rationalInternalProjection b hb ((rationalInternalInclusion b w)⁻¹ * γ) = 1 := by
        rw [map_mul,map_inv,rationalInternalProjection_inclusion]
        exact inv_mul_cancel w
      obtain ⟨v,hv⟩ := (rationalInternalProjection_eq_one_iff b hb _).1 hproj
      refine ⟨(w,v),?_⟩
      change rationalInternalInclusion b w*rationalRadicalInclusion b hb v=γ
      rw [hv,mul_inv_cancel_left])

def rationalCoordsEquiv (r : Pattern n) :
    (Index r→K) ≃ rationalSubgroup r K :=
  (equivCoords r K).symm.trans
    (Equiv.ofBijective (fun u : r.grp K=> (⟨embedRational r K u,⟨u,rfl⟩⟩ : rationalSubgroup r K))
      (⟨fun _ _ h=>Subtype.ext (rationalGL_injective n K
        (congrArg (fun z : rationalSubgroup r K=>z.val.val) h)),
        fun ⟨_,⟨x,rfl⟩⟩=>⟨x,rfl⟩⟩))

theorem rationalCoordsEquiv_apply_coords (r : Pattern n) (x : Index r→K) :
    coordsOfGrp r ((rationalCoordsEquiv r x).val) = diagVec (Index r) K x := by
  funext ij
  change algebraMap K (Adele K) ((grpOfCoords r x).val ij.val.1 ij.val.2) = _
  rw [grpOfCoords_apply_of_lt r x ij.property]
  rfl

/-- The whole radical integral of the slice of a compactly supported
continuous function is genuinely integrable; its support lies in a compact
projection of the genuine block chart. -/
private theorem slice_compact {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : HasCompactSupport F) (w : (internalPattern b).grp (Adele K)) :
    HasCompactSupport (fun v : (Pattern.ofLT b).grp (Adele K) =>
      F (internalInclusion b w*radicalInclusion b hb v)) := by
  let e := blockRadicalHomeomorph (R:=Adele K) b hb
  let C := Prod.fst '' (e.symm '' ((internalInclusion b w)⁻¹ • tsupport F))
  have hc : IsCompact C :=
    (((show IsCompact (tsupport F) from hF).smul (internalInclusion b w)⁻¹).image
      e.symm.continuous).image continuous_fst
  apply HasCompactSupport.intro hc
  intro v hv
  by_contra h
  apply hv
  let p := internalInclusion b w*radicalInclusion b hb v
  have hp : p ∈ tsupport F := subset_closure h
  have he : e (v,1)=(internalInclusion b w)⁻¹*p := by
    change radicalInclusion b hb v*internalInclusion b 1 = _
    simp [p]
  refine ⟨(v,1),?_,rfl⟩
  exact ⟨(internalInclusion b w)⁻¹*p,⟨p,hp,rfl⟩,by
    rw [←he,e.symm_apply_apply]⟩

theorem radicalPeriodAverage_unfold {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    radicalPeriodAverage b hb F 1 =
      ∑' w : rationalSubgroup (internalPattern b) K,
        ∫ v : (Pattern.ofLT b).grp (Adele K),
          F (internalInclusion b w.val*radicalInclusion b hb v) ∂adelicHaar (Pattern.ofLT b) K := by
  let V := (Pattern.ofLT b).grp (Adele K)
  let W := (internalPattern b).grp (Adele K)
  let Vr := rationalSubgroup (Pattern.ofLT b) K
  let Wr := rationalSubgroup (internalPattern b) K
  let ν := (adelicHaar (Pattern.ofLT b) K).restrict (fundamentalDomain (Pattern.ofLT b) K)
  let e := rationalInternalRadicalEquiv (K:=K) b hb
  let g (w : Wr) (v : V) := F (internalInclusion b w.val*radicalInclusion b hb v)
  let P := internalProjection (R:=Adele K) b hb '' tsupport F
  have hP : IsCompact P := (show IsCompact (tsupport F) from hs).image (continuous_internalPart b)
  have hfin := finite_rationalSubgroup_window (internalPattern b) hP
  let T := hfin.toFinset
  have hg0 (w : Wr) (hw : w∉T) (v : V) : g w v=0 := by
    by_contra h
    apply hw
    apply hfin.mem_toFinset.mpr
    change w.val∈P
    refine ⟨internalInclusion b w.val*radicalInclusion b hb v,subset_closure h,?_⟩
    rw [map_mul,internalProjection_inclusion,internalProjection_radical,mul_one]
  have hg (w : Wr) : Integrable (g w) (adelicHaar (Pattern.ofLT b) K) :=
    (hF.comp (continuous_const.mul (continuous_radicalInclusion b hb))).integrable_of_hasCompactSupport
      (slice_compact b hb hs w.val)
  let A (w : Wr) (v : V) := ∑' γ : Vr, g w (γ.val*v)
  have hA (w : Wr) := Thesis.unfold_periodize
    (isFundamentalDomain_fundamentalDomain (Pattern.ofLT b) K) (Equiv.refl Vr) (hg w)
  have hpoint (v : V) :
      unipotentPeriod (Pattern.full n) F (radicalInclusion b hb v) = ∑ w∈T,A w v := by
    obtain ⟨S,hS⟩ := unipotentPeriod_finite_window (Pattern.full n) hs
      (isCompact_singleton (x:=radicalInclusion b hb v))
    have hsumm : Summable (fun γ : rationalSubgroup (Pattern.full n) K =>
      F (γ.val*radicalInclusion b hb v)) :=
      summable_of_ne_finset_zero (hS _ (Set.mem_singleton _))
    have hp : Summable (fun wv : Wr×Vr=>g wv.1 (wv.2.val*v)) := by
      have h := e.summable_iff.mpr hsumm
      apply h.congr
      intro wv
      change F ((internalInclusion b wv.1.val*radicalInclusion b hb wv.2.val)*
        radicalInclusion b hb v) = _
      simp only [g,map_mul,mul_assoc]
    unfold unipotentPeriod
    rw [←e.tsum_eq (fun γ => F (γ.val*radicalInclusion b hb v))]
    have he : (fun wv : Wr×Vr=>F ((e wv).val*radicalInclusion b hb v)) =
        (fun wv : Wr×Vr=>g wv.1 (wv.2.val*v)) := by
      funext wv
      change F ((internalInclusion b wv.1.val*radicalInclusion b hb wv.2.val)*
        radicalInclusion b hb v) = _
      simp only [g,map_mul,mul_assoc]
    rw [he,hp.tsum_prod]
    exact tsum_eq_sum (fun w hw=>by simp only [hg0 w hw,tsum_zero])
  change (∫ v, unipotentPeriod (Pattern.full n) F (radicalInclusion b hb v*1) ∂ν) =
    ∑' w, ∫ v,g w v ∂adelicHaar (Pattern.ofLT b) K
  simp_rw [mul_one,hpoint]
  have hAi (w : Wr) : Integrable (A w) ν := (hA w).1
  have heq (w : Wr) : (∫ v,A w v ∂ν) = ∫ v,g w v ∂adelicHaar (Pattern.ofLT b) K :=
    (hA w).2.1
  rw [integral_finsetSum T (fun w _=>hAi w)]
  calc
    _ = ∑ w∈T,∫ v,g w v ∂adelicHaar (Pattern.ofLT b) K :=
      Finset.sum_congr rfl (fun w _=>heq w)
    _ = _ := (tsum_eq_sum (fun w hw=>by simp only [hg0 w hw,integral_zero])).symm


theorem continuous_joinBlock {R : Type*} [TopologicalSpace R] :
    Continuous (fun v : (Index (Pattern.ofLT b)→R) × (Index (internalPattern b)→R) =>
      joinBlock b hb v.1 v.2) := by
  apply continuous_pi
  intro i
  unfold joinBlock
  cases blockRootEquiv b hb i with
  | inl a => exact (continuous_apply a).comp continuous_fst
  | inr a => exact (continuous_apply a).comp continuous_snd

/-- Compact sets meet only finitely many points of the actual diagonal
number-field lattice. -/
private theorem finite_diagVec_window {I : Type*} [Fintype I]
    {C : Set (I→Adele K)} (hC : IsCompact C) : (diagVec I K ⁻¹' C).Finite := by
  let H := principalVec I K
  have hc : IsCompact (C∩(H : Set (I→Adele K))) :=
    hC.inter_right AddSubgroup.isClosed_of_discreteTopology
  have hd : IsDiscrete (C∩(H : Set (I→Adele K))) :=
    (SetLike.isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology H)).mono
      inter_subset_right
  have hinj : Injective (diagVec I K) := by
    intro x y h
    funext i
    exact (algebraMap K (Adele K)).injective (congrFun h i)
  exact ((hc.finite hd).preimage hinj.injOn).subset (fun x hx=>
    ⟨hx,(principalEquivVec I K x).property⟩)

theorem radicalPeriodAverage_unfold_coords {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) :
    radicalPeriodAverage b hb F 1 =
      ∑' ζ : Index (internalPattern b)→K,
        ∫ x : Index (Pattern.ofLT b)→Adele K,
          F (grpOfCoords (Pattern.full n) (joinBlock b hb x (diagVec _ K ζ)))
          ∂dxVec (Index (Pattern.ofLT b)) K := by
  let rV := Pattern.ofLT b
  let rW := internalPattern b
  let rN := Pattern.full n
  let μ := dxVec (Index rV) K
  let eV := homeomorphCoords rV K
  let eN := homeomorphCoords rN K
  rw [radicalPeriodAverage_unfold b hb hF hs]
  rw [←(rationalCoordsEquiv (K:=K) rW).tsum_eq]
  apply tsum_congr
  intro ζ
  let w := (rationalCoordsEquiv rW ζ).val
  let g (x : Index rV→Adele K) :=
    F (grpOfCoords rN (joinBlock b hb x (diagVec (Index rW) K ζ)))
  have hc : Continuous g := hF.comp (eN.symm.continuous.comp
    ((continuous_joinBlock b hb).comp (continuous_id.prodMk continuous_const)))
  have hmp : MeasurePreserving eV.symm μ (adelicHaar rV K) :=
    measurePreserving_homeomorphCoords_symm rV K
  change (∫ v,F (internalInclusion b w*radicalInclusion b hb v) ∂adelicHaar rV K) =
    ∫ x,g x ∂μ
  rw [← hmp.integral_comp eV.symm.toMeasurableEquiv.measurableEmbedding]
  have he (x : Index rV→Adele K) :
      F (internalInclusion b w*radicalInclusion b hb (eV.symm x)) =
        g (crossShear b w x) := by
    congr 1
    apply eN.injective
    change eN (internalInclusion b w*radicalInclusion b hb (eV.symm x)) =
      eN (eN.symm (joinBlock b hb (crossShear b w x) (diagVec (Index rW) K ζ)))
    rw [eN.apply_symm_apply]
    change coordsOfGrp rN (internalInclusion b w*radicalInclusion b hb
      (grpOfCoords rV x)) = joinBlock b hb (crossShear b w x) (diagVec (Index rW) K ζ)
    rw [coords_internal_mul_radical b hb,show coordsOfGrp rW w=diagVec (Index rW) K ζ from
      rationalCoordsEquiv_apply_coords rW ζ]
  simp_rw [he]
  have hmp' : MeasurePreserving (crossShear b w) μ μ := crossShear_preserving b hb w
  exact (integral_map hmp'.measurable.aemeasurable
    (hmp'.map_eq.symm ▸ hc.aestronglyMeasurable)).symm.trans (by rw [hmp'.map_eq])

/-- Unfolding on the additive coordinate block uses precisely the normalized
principal lattice and agrees with integrating the unperiodized slices. -/
theorem vecPeriod_join_average_unfold {f : (Index (Pattern.full n)→Adele K)→ℂ}
    (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ x in normalizedVectorDomain (Index (Pattern.ofLT b)) K,
      vecPeriod (Index (Pattern.full n)) K f (joinBlock b hb x 0)
      ∂dxVec (Index (Pattern.ofLT b)) K) =
      ∑' ζ : Index (internalPattern b)→K,
        ∫ x : Index (Pattern.ofLT b)→Adele K,
          f (joinBlock b hb x (diagVec _ K ζ)) ∂dxVec (Index (Pattern.ofLT b)) K := by
  let U := Index (Pattern.ofLT b)
  let W := Index (internalPattern b)
  let N := Index (Pattern.full n)
  let ν := (dxVec U K).restrict (normalizedVectorDomain U K)
  let split := splitBlockCoords (K:=K) b hb
  let P := (fun z : N→Adele K => (split z).2) '' tsupport f
  have hP : IsCompact P := by
    apply (show IsCompact (tsupport f) from hs).image
    apply continuous_pi
    intro i
    have he : (fun z : N→Adele K => (split z).2 i) = fun z=>z ⟨i.val,i.property.1⟩ :=
      funext fun z=>splitBlockCoords_snd_apply b hb z i
    rw [he]
    exact continuous_apply _
  have hfin := finite_diagVec_window (K:=K) hP
  let T := hfin.toFinset
  let g (ζ : W→K) (x : U→Adele K) := f (joinBlock b hb x (diagVec W K ζ))
  have hsplit₁ (x : U→Adele K) (y : W→Adele K) :
      (split (joinBlock b hb x y)).1=x := by
    funext i
    rw [splitBlockCoords_fst_apply b hb]
    exact joinBlock_apply_radical b hb _ _ ⟨i.val,lt_of_not_ge fun h=>i.property.not_ge (hb h)⟩ i.property
  have hsplit₂ (x : U→Adele K) (y : W→Adele K) :
      (split (joinBlock b hb x y)).2=y := by
    funext i
    rw [splitBlockCoords_snd_apply b hb]
    exact joinBlock_apply_internal b hb _ _ _ i.property.2
  have hg0 (ζ : W→K) (hζ : ζ∉T) (x : U→Adele K) : g ζ x=0 := by
    by_contra h
    apply hζ
    apply hfin.mem_toFinset.mpr
    exact ⟨joinBlock b hb x (diagVec W K ζ),subset_closure h,hsplit₂ _ _⟩
  have hgc (ζ : W→K) : Continuous (g ζ) :=
    hf.comp ((continuous_joinBlock b hb).comp (continuous_id.prodMk continuous_const))
  have hgs (ζ : W→K) : HasCompactSupport (g ζ) := by
    let Q := (fun z : N→Adele K => (split z).1) '' tsupport f
    have hQ : IsCompact Q := by
      apply (show IsCompact (tsupport f) from hs).image
      apply continuous_pi
      intro i
      have he : (fun z : N→Adele K => (split z).1 i) =
          fun z=>z ⟨i.val,lt_of_not_ge fun h=>i.property.not_ge (hb h)⟩ :=
        funext fun z=>splitBlockCoords_fst_apply b hb z i
      rw [he]
      exact continuous_apply _
    refine HasCompactSupport.intro hQ fun x hx=>?_
    by_contra h
    exact hx ⟨joinBlock b hb x (diagVec W K ζ),subset_closure h,hsplit₁ _ _⟩
  have hgi (ζ : W→K) : Integrable (g ζ) (dxVec U K) := by
    unfold dxVec
    exact (hgc ζ).integrable_of_hasCompactSupport (hgs ζ)
  let : IsAddHaarMeasure (dxVec U K) := by unfold dxVec; infer_instance
  let A (ζ : W→K) (x : U→Adele K) := vecPeriod U K (g ζ) x
  let e := (Equiv.prodComm (W→K) (U→K)).trans (joinBlockEquiv b hb K)
  have hA (ζ : W→K) := Thesis.unfold_periodize_add normalizedVectorDomain_fundamental
      (principalEquivVec U K) (hgi ζ)
  have hAi (ζ : W→K) : Integrable (A ζ) ν := (hA ζ).1
  have hAe (ζ : W→K) : (∫ x,A ζ x ∂ν)=∫ x,g ζ x ∂dxVec U K := (hA ζ).2.1
  have hpoint (x : U→Adele K) :
      vecPeriod N K f (joinBlock b hb x 0) = ∑ ζ∈T,A ζ x := by
    let t := joinBlock b hb x (0 : W→Adele K)
    have hcompact : IsCompact (tsupport f-{t}) := by
      rw [sub_eq_add_neg]
      exact (show IsCompact (tsupport f) from hs).add isCompact_singleton.neg
    have hfinite := finite_diagVec_window (K:=K) hcompact
    have hsum : Summable (fun ξ : N→K=>f (diagVec N K ξ+t)) :=
      summable_of_ne_finset_zero (s:=hfinite.toFinset) (fun ξ hξ=>by
        by_contra h
        exact hξ (hfinite.mem_toFinset.mpr ⟨diagVec N K ξ+t,subset_closure h,t,rfl,add_sub_cancel_right _ _⟩))
    have he (p : (W→K) × (U→K)) :
        f (diagVec N K (e p)+t)=g p.1 (diagVec U K p.2+x) := by
      congr 1
      change diagVec N K (joinBlockEquiv b hb K (p.2,p.1))+t=_
      rw [joinBlockEquiv_apply]
      have hm : diagVec N K (joinBlock b hb p.2 p.1) =
          joinBlock b hb (diagVec U K p.2) (diagVec W K p.1) :=
        joinBlock_add_map b hb (algebraMap K (Adele K)) _ _
      rw [hm,show t=joinBlock b hb x (0 : W→Adele K) from rfl,←joinBlock_add,add_zero]
    have hs' : Summable (fun p : (W→K)×(U→K)=>g p.1 (diagVec U K p.2+x)) :=
      (e.summable_iff.mpr hsum).congr he
    change (∑' ξ : N→K,f (diagVec N K ξ+t)) = _
    rw [←e.tsum_eq (fun ξ=>f (diagVec N K ξ+t))]
    simp_rw [he]
    rw [hs'.tsum_prod]
    exact tsum_eq_sum (fun ζ hζ=>by simp only [hg0 ζ hζ,tsum_zero])
  change (∫ x,vecPeriod N K f (joinBlock b hb x 0) ∂ν)=
    ∑' ζ,∫ x,g ζ x ∂dxVec U K
  simp_rw [hpoint]
  rw [integral_finsetSum T (fun ζ _=>hAi ζ)]
  calc
    _ = ∑ ζ∈T, ∫ x,g ζ x ∂dxVec U K := Finset.sum_congr rfl (fun ζ _=>hAe ζ)
    _ = _ := (tsum_eq_sum (fun ζ hζ=>by simp only [hg0 ζ hζ,integral_zero])).symm



/-- The period on the nonabelian upper-unipotent group and the additive
coordinate period have exactly the same radical average. -/
theorem radicalPeriodAverage_eq_vecAverage {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) (u : (Pattern.full n).grp (Adele K)) :
    radicalPeriodAverage b hb F u =
      ∫ x in normalizedVectorDomain (Index (Pattern.ofLT b)) K,
        vecPeriod (Index (Pattern.full n)) K
          (fun z => F (grpOfCoords (Pattern.full n) z*u)) (joinBlock b hb x 0)
        ∂dxVec (Index (Pattern.ofLT b)) K := by
  let r := Pattern.full n
  let e := homeomorphCoords r K
  let F' (v : r.grp (Adele K)) := F (v*u)
  let f (z : Index r→Adele K) := F' (e.symm z)
  have hF' : Continuous F' := hF.comp (continuous_id.mul continuous_const)
  have hs' : HasCompactSupport F' := hs.comp_homeomorph (Homeomorph.mulRight u)
  have hf : Continuous f := hF'.comp e.symm.continuous
  have hfs : HasCompactSupport f := hs'.comp_homeomorph e.symm
  have he : radicalPeriodAverage b hb F u=radicalPeriodAverage b hb F' 1 := by
    unfold radicalPeriodAverage unipotentPeriod F'
    simp_rw [mul_one,mul_assoc]
  rw [he,radicalPeriodAverage_unfold_coords b hb hF' hs']
  exact (vecPeriod_join_average_unfold b hb hf hfs).symm

theorem unipotentPeriod_eq_vecPeriod {F : (Pattern.full n).grp (Adele K)→ℂ}
    (u : (Pattern.full n).grp (Adele K)) :
    unipotentPeriod (Pattern.full n) F u =
      vecPeriod (Index (Pattern.full n)) K (fun z=> F (grpOfCoords (Pattern.full n) z*u)) 0 := by
  let r := Pattern.full n
  unfold unipotentPeriod vecPeriod
  rw [←(rationalCoordsEquiv (K:=K) r).tsum_eq]
  apply tsum_congr
  intro x
  rw [add_zero]
  apply congrArg (fun a => F (a*u))
  apply (equivCoords r (Adele K)).injective
  exact (rationalCoordsEquiv_apply_coords r x).trans
    ((equivCoords r (Adele K)).apply_symm_apply _).symm

/-- The radical's root set is exactly the subtype of full roots crossing
its block decomposition. This identification transports the normalized
additive coordinate domain without any new scalar. -/
def radicalRootSubtype : Index (Pattern.ofLT b) ≃
    {ij : Index (Pattern.full n) // b ij.val.1 < b ij.val.2} where
  toFun i := ⟨⟨i.val,lt_of_not_ge fun h => i.property.not_ge (hb h)⟩,i.property⟩
  invFun i := ⟨i.val.val,i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem vecPeriod_join_average_fourier
    {f : (Index (Pattern.full n)→Adele K)→ℂ}
    (hf : f∈SchwartzBruhat (Index (Pattern.full n)) K) :
    (∫ x in normalizedVectorDomain (Index (Pattern.ofLT b)) K,
      vecPeriod (Index (Pattern.full n)) K f (joinBlock b hb x 0)
      ∂dxVec (Index (Pattern.ofLT b)) K) =
      ∑' Y : Index (Pattern.full n)→K,
        if ∀ i : Index (Pattern.ofLT b), Y (radicalRootSubtype b hb i).val=0
        then vecFourier (Index (Pattern.full n)) K f (diagVec _ K Y) else 0 := by
  let U := Index (Pattern.ofLT b)
  let N := Index (Pattern.full n)
  let p (i : N) : Prop := b i.val.1 < b i.val.2
  let h := radicalRootSubtype b hb
  let e := MeasurableEquiv.piCongrLeft (fun _ : Subtype p=>Adele K) h
  have hmp : MeasurePreserving e (dxVec U K) (dxVec (Subtype p) K) :=
    measurePreserving_piCongrLeft (fun _=>Adele.dx K) h
  have he (x : U→Adele K) (i : Subtype p) : e x i=x (h.symm i) := by
    simp [e,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']
  have hD : e '' normalizedVectorDomain U K=normalizedVectorDomain (Subtype p) K := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ i _
      rw [he]
      exact hx _ (Set.mem_univ _)
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      intro j _
      have hval := he (e.symm y) (h j)
      rw [e.apply_symm_apply,h.symm_apply_apply] at hval
      rw [←hval]
      exact hy _ (Set.mem_univ _)
  have hres := hmp.restrict_image_emb e.measurableEmbedding (normalizedVectorDomain U K)
  rw [hD] at hres
  have hjoin (x : U→Adele K) : joinBlock b hb x 0=extendVector p (e x) := by
    funext j
    by_cases hj : b j.val.1<b j.val.2
    · rw [joinBlock_apply_radical b hb _ _ _ hj]
      change _ = if h : b j.val.1<b j.val.2 then e x ⟨j,h⟩ else 0
      rw [dite_eq_left hj,he]
      rfl
    · have hj' : b j.val.1=b j.val.2 := le_antisymm (hb (show j.val.1 ≤ j.val.2 from
        (show j.val.1 < j.val.2 from j.property).le)) (le_of_not_gt hj)
      rw [joinBlock_apply_internal b hb _ _ _ hj']
      change (0 : Adele K) = if h : b j.val.1<b j.val.2 then e x ⟨j,h⟩ else 0
      rw [dite_eq_right hj]
  simp_rw [hjoin]
  rw [hres.integral_comp e.measurableEmbedding (fun x=>vecPeriod N K f (extendVector p x)),
    vecPeriod_coordinate_average hf p]
  apply tsum_congr
  intro Y
  have hh : (∀ i : Subtype p,Y i.val=0) ↔ (∀ i : U,Y (h i).val=0) := by
    constructor
    · exact fun hY i=>hY (h i)
    · intro hY i
      obtain ⟨j,rfl⟩ := h.surjective i
      exact hY j
  by_cases hY : ∀ i : Subtype p,Y i.val=0
  · rw [ite_eq_left hY,ite_eq_left (hh.mp hY)]
  · rw [ite_eq_right hY,ite_eq_right (fun hY' => hY (hh.mpr hY'))]

/-- Exact Poisson cancellation of a radical average on actual adelic
upper unitriangular matrices. Only dual coordinates crossing one of the
specified parabolic blocks survive. -/
theorem unipotentPeriod_sub_radicalAverage {F : (Pattern.full n).grp (Adele K)→ℂ}
    (hF : Continuous F) (hs : HasCompactSupport F) (u : (Pattern.full n).grp (Adele K))
    (hSB : (fun z=>F (grpOfCoords (Pattern.full n) z*u))∈SchwartzBruhat (Index (Pattern.full n)) K) :
    unipotentPeriod (Pattern.full n) F u-radicalPeriodAverage b hb F u =
      ∑' Y : Index (Pattern.full n)→K,
        if ∃ i : Index (Pattern.ofLT b), Y (radicalRootSubtype b hb i).val≠0
        then vecFourier (Index (Pattern.full n)) K (fun z=>F (grpOfCoords (Pattern.full n) z*u))
          (diagVec _ K Y) else 0 := by
  let f (z : Index (Pattern.full n)→Adele K) := F (grpOfCoords (Pattern.full n) z*u)
  let c (Y : Index (Pattern.full n)→K) := vecFourier (Index (Pattern.full n)) K f (diagVec _ K Y)
  let z (Y : Index (Pattern.full n)→K) : Prop := ∀ i : Index (Pattern.ofLT b),
    Y (radicalRootSubtype b hb i).val=0
  rw [unipotentPeriod_eq_vecPeriod,vecPeriod_fourier_series hSB,radicalPeriodAverage_eq_vecAverage b hb hF hs,
    vecPeriod_join_average_fourier b hb hSB]
  simp only [AddChar.map_zero_eq_one,mul_one]
  obtain ⟨_,_,hc⟩ := schwartzBruhat_summation (vecFourier_mem hSB)
  have hz : Summable (fun Y=>if z Y then c Y else 0) :=
    (hc.of_nonneg_of_le (g:=fun Y=>‖if z Y then c Y else 0‖) (fun _=>norm_nonneg _)
      (fun Y=>by by_cases h : z Y <;> simp [h,c,f])).of_norm
  change (∑' Y,c Y)-(∑' Y,if z Y then c Y else 0)=_
  rw [←hc.of_norm.tsum_sub hz]
  apply tsum_congr
  intro Y
  by_cases h : z Y
  · have hn : ¬∃ i : Index (Pattern.ofLT b), Y (radicalRootSubtype b hb i).val≠0 :=
      fun ⟨i,hi⟩=>hi (h i)
    simp [h,hn,c,f]
  · have he : ∃ i : Index (Pattern.ofLT b),Y (radicalRootSubtype b hb i).val≠0 := by simpa [z] using h
    simp [h,he,c,f]


end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
end
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.ExceptionalBlockFactors
public import TruthMines.Core.MeasureTheory.GeneralWeilIntegration
public import TruthMines.Core.MeasureTheory.FactorizationHaar
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Mellin transforms on the genuine compact exceptional quotient -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory MeasureTheory.Measure
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.Weil TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section CompactMellin

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
variable (f : X→ℂ) (m : X→ℝ)

private theorem compactMellin_analyticAt (hf : Continuous f) (hm : Continuous m)
    (hmpos : ∀ x,0<m x) (hsupp : HasCompactSupport f) (s₀ : ℂ) :
    AnalyticAt ℂ (fun s=>∫ x,f x*(m x:ℂ)^s ∂ν) s₀ := by
  let C := tsupport f
  let k (s : ℂ) (x : X) := f x * Complex.exp ((Real.log (m x):ℂ)*s)
  let dk (s : ℂ) (x : X) := f x * (Complex.exp ((Real.log (m x):ℂ)*s)*(Real.log (m x):ℂ))
  have hl : Continuous (fun x=>(Real.log (m x):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun x=>
      (Real.continuousAt_log (hmpos x).ne').comp hm.continuousAt)
  have hk : Continuous (Function.uncurry k) :=
    (hf.comp continuous_snd).mul (Complex.continuous_exp.comp ((hl.comp continuous_snd).mul continuous_fst))
  have hdk : Continuous (Function.uncurry dk) :=
    (hf.comp continuous_snd).mul
      ((Complex.continuous_exp.comp ((hl.comp continuous_snd).mul continuous_fst)).mul (hl.comp continuous_snd))
  have hder (s : ℂ) (x : X) : HasDerivAt (fun z=>k z x) (dk s x) s := by
    simpa only [k,dk,Function.comp_def,id_eq,mul_one] using
      ((Complex.hasDerivAt_exp ((Real.log (m x):ℂ)*s)).comp s
        ((hasDerivAt_id s).const_mul (Real.log (m x):ℂ))).const_mul (f x)
  have he (s : ℂ) (x : X) : f x*(m x:ℂ)^s=k s x := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hmpos x).ne'),
      ←Complex.ofReal_log (hmpos x).le]
  have hEq (s : ℂ) : (∫ x,f x*(m x:ℂ)^s ∂ν)=∫ x in C,k s x ∂ν := by
    simp_rw [he]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : f x=0 := by
      by_contra hn
      exact hx (subset_tsupport _ hn)
    simp [k,hz]
  let ρ := ν.restrict C
  let : IsFiniteMeasure ρ := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hsupp.measure_lt_top⟩
  have hdiff : Differentiable ℂ (fun s=>∫ x,k s x ∂ρ) := by
    intro s
    obtain ⟨B,hB⟩ := ((isCompact_closedBall s 1).prod hsupp).exists_bound_of_continuousOn hdk.continuousOn
    have hbound : Integrable (fun _ : X=>B) ρ := integrable_const _
    have hkm (z : ℂ) : Continuous (k z) := hk.comp (continuous_const.prodMk continuous_id)
    have hdm : Continuous (dk s) := hdk.comp (continuous_const.prodMk continuous_id)
    have h0 : Integrable (k s) ρ := (hkm s).continuousOn.integrableOn_compact hsupp
    have hmem : ∀ᵐ x ∂ρ,x∈C := ae_restrict_mem hsupp.isClosed.measurableSet
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F:=k) (F':=dk) (Metric.ball_mem_nhds s zero_lt_one)
      (.of_forall fun z=>(hkm z).aestronglyMeasurable) h0 hdm.aestronglyMeasurable
      (hmem.mono fun x hx z hz=>hB (z,x) ⟨Metric.ball_subset_closedBall hz,hx⟩)
      hbound (.of_forall fun x z _=>hder z x)).2).differentiableAt
  have hF : (fun s=>∫ x,f x*(m x:ℂ)^s ∂ν)=(fun s=>∫ x,k s x ∂ρ) := funext hEq
  rw [hF]
  exact hdiff.analyticAt s₀

end CompactMellin

section Quotient
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
variable (H : Subgroup G) (hH : IsClosed (H:Set G))
variable [T2Space (G⧸H)] [BorelSpace (G⧸H)]
variable (μ : Measure G) [μ.IsHaarMeasure]
variable (η : Measure H) [η.IsHaarMeasure] [IsMulRightInvariant η]

private theorem continuous_descend_left {Y : Type*} [TopologicalSpace Y]
    (f : G→Y) (hf : Continuous f) (hi : ∀ (u : H) g,f (u.val*g)=f g) :
    Continuous (descend H f hi) :=
  (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr (hf.comp continuous_inv)

private theorem quotient_open_positive (U : Set (G⧸H)) (hU : IsOpen U) (hne : U.Nonempty) :
    0<quotientMeasureLCSC H μ η hH U := by
  let ν := quotientMeasureLCSC H μ η hH
  let A := inverseCoset H ⁻¹' U
  have hA : IsOpen A := hU.preimage (continuous_inverseCoset H)
  have hneA : A.Nonempty := by
    obtain ⟨q,hq⟩ := hne
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    exact ⟨g,hq⟩
  by_contra h
  have hzero : ν U=0 := le_antisymm (le_of_not_gt h) zero_le
  let f : G→ℝ≥0∞ := A.indicator fun _=>1
  have hf : Measurable f := measurable_const.indicator hA.measurableSet
  have hvan : ∀ q∉U,leftAverage H η f q=0 := by
    intro q hq
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    rw [leftAverage_projection η hf g]
    have he : (fun u : H=>f (u.val*g))=(fun _ : H=>(0:ℝ≥0∞)) := by
      funext u
      have ho : inverseCoset H (u.val*g)∉U := by rwa [inverseCoset_subgroup_mul]
      change A.indicator (fun _ : G=>(1:ℝ≥0∞)) (u.val*g)=0
      exact indicator_of_notMem (show u.val*g∉A from ho) _
    simp [he]
  have hAE : ∀ᵐ q ∂ν,q∉U := by
    rw [ae_iff]
    simpa using hzero
  have hWeil := lintegral_quotientMeasureLCSC H μ η hH hf
  change (∫⁻ q,leftAverage H η f q ∂ν)=_ at hWeil
  have hzL : (fun q=>leftAverage H η f q)=ᵐ[ν](fun _ : G⧸H=>(0:ℝ≥0∞)) :=
    hAE.mono fun q hq=>hvan q hq
  rw [lintegral_congr_ae hzL,lintegral_zero] at hWeil
  rw [show (∫⁻ g,f g ∂μ)=μ A from by simp [f,hA.measurableSet]] at hWeil
  exact (measure_pos_of_nonempty_interior μ (by rwa [hA.interior_eq])).ne' hWeil.symm

/-- Actual normalized Weil-cutoff Mellin integral for a function
whose support is compact on the genuine left quotient. -/
private theorem compactQuotientMellin (hH : IsClosed (H:Set G))
    (c : G→ℝ≥0∞) (hcm : Measurable c) (hcf : ∀ g,c g<∞)
    (hc : ∀ g,(∫⁻ u : H,c (u.val*g) ∂η)=1)
    (F : G→ℂ) (hF : Continuous F) (hFi : ∀ (u : H) g,F (u.val*g)=F g)
    (hFc : HasCompactSupportModulo H.subtype F)
    (m : G→ℝ) (hm : Continuous m) (hmp : ∀ g,0<m g)
    (hmi : ∀ (u : H) g,m (u.val*g)=m g) :
    (∀ s : ℂ,Integrable (fun g=>(c g).toReal • (F g*(m g:ℂ)^s)) μ ∧
      AnalyticAt ℂ (fun z=>∫ g,(c g).toReal • (F g*(m g:ℂ)^z) ∂μ) s) ∧
    ((∀ g,∃ r : ℝ,r≥0 ∧ F g=(r:ℂ))→F 1≠0→∀ β : ℝ,
      ∃ r : ℝ,0<r ∧ (∫ g,(c g).toReal • (F g*(m g:ℂ)^ (β:ℂ)) ∂μ)=(r:ℂ)) := by
  let ν := quotientMeasureLCSC H μ η hH
  let : IsFiniteMeasureOnCompacts ν := quotientMeasureLCSC_finiteOnCompacts H μ η hH
  let f := descend H F hFi
  let a := descend H m hmi
  have hf : Continuous f := continuous_descend_left H F hF hFi
  have ha : Continuous a := continuous_descend_left H m hm hmi
  have hap (q : G⧸H) : 0<a q := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    simpa [a] using hmp g
  have hsupp : HasCompactSupport f := by
    obtain ⟨C,hC,hcover⟩ := hFc
    apply (hC.image (continuous_inverseCoset H)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ (hC.image (continuous_inverseCoset H)).isClosed
    intro q hq
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    have hg : F g≠0 := by simpa [f] using hq
    obtain ⟨u,t,ht,he⟩ := hcover g hg
    rw [he]
    exact ⟨t,ht,(inverseCoset_subgroup_mul H u t).symm⟩
  have hν : (μ.withDensity c).map (inverseCoset H)=ν := by
    letI : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
    letI : SecondCountableTopology H :=
      (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H→G)).secondCountableTopology
    let D : TopologicalSpace.PositiveCompacts H := Classical.arbitrary _
    letI : IsInvInvariant η := TruthMines.Core.MeasureTheory.HaarFactorization.invInvariant_of_left_right η D
    apply quotientMeasureLCSC_unique H μ η hH _
    intro z hz
    exact lintegral_of_normalizedCutoff H μ η hcm hc hz
  have hline (s : ℂ) : Continuous (fun q=>f q*(a q:ℂ)^s) :=
    hf.mul (continuous_iff_continuousAt.mpr fun q=>
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hap q).ne')).comp ha.continuousAt)
  have hcsp (s : ℂ) : HasCompactSupport (fun q=>f q*(a q:ℂ)^s) := by
    apply hsupp.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro q hq hzero
    exact hq (by simp [hzero])
  have heq (s : ℂ) : (∫ q,f q*(a q:ℂ)^s ∂ν)=∫ g,(c g).toReal • (F g*(m g:ℂ)^s) ∂μ := by
    rw [←hν,integral_map (measurable_inverseCoset H).aemeasurable (hline s).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hcm (.of_forall hcf)]
    simp [f,a]
  constructor
  · intro s
    constructor
    · have hi := (hline s).integrable_of_hasCompactSupport (μ:=ν) (hcsp s)
      rw [←hν,integrable_map_measure (hline s).aestronglyMeasurable
        (measurable_inverseCoset H).aemeasurable,
        integrable_withDensity_iff_integrable_smul' hcm (.of_forall hcf)] at hi
      simpa [f,a] using hi
    · simp_rw [←heq]
      exact compactMellin_analyticAt ν f a hf ha hap hsupp s
  · intro hFpos hF1 β
    have hfp (q : G⧸H) : 0≤(f q).re ∧ f q=((f q).re:ℂ) := by
      obtain ⟨g,rfl⟩ := inverseCoset_surj H q
      obtain ⟨r,hr,he⟩ := hFpos g
      simpa [f,he] using hr
    let r(q : G⧸H) := (f q).re*Real.exp (Real.log (a q)*β)
    have hloga : Continuous (fun q=>Real.log (a q)) := continuous_iff_continuousAt.mpr
      (fun q=>(Real.continuousAt_log (hap q).ne').comp ha.continuousAt)
    have hr : Continuous r := (Complex.continuous_re.comp hf).mul
      (Real.continuous_exp.comp (hloga.mul continuous_const))
    have hrs : HasCompactSupport r := by
      apply hsupp.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro q hq hzero
      exact hq (by simp [r,hzero])
    have hri := hr.integrable_of_hasCompactSupport (μ:=ν) hrs
    have hrp (q : G⧸H) : 0≤r q := mul_nonneg (hfp q).1 (Real.exp_pos _).le
    have hU : IsOpen (Function.support r) := isOpen_ne_fun hr continuous_const
    have hne : (Function.support r).Nonempty := by
      refine ⟨inverseCoset H 1,?_⟩
      change r _≠0
      have h : (f (inverseCoset H 1)).re≠0 := by
        intro hz
        apply hF1
        have he := (hfp (inverseCoset H 1)).2
        rw [hz,Complex.ofReal_zero] at he
        simpa [f] using he
      exact mul_ne_zero h (Real.exp_ne_zero _)
    have hp := quotient_open_positive H hH μ η _ hU hne
    have hpos := (integral_pos_iff_support_of_nonneg hrp hri).mpr hp
    refine ⟨∫ q,r q ∂ν,hpos,?_⟩
    rw [←heq]
    calc _ = ∫ q,(r q:ℂ) ∂ν := by
           apply integral_congr_ae
           filter_upwards [] with q
           rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hap q).ne'),
             ←Complex.ofReal_log (hap q).le,←Complex.ofReal_mul,←Complex.ofReal_exp]
           conv_lhs => rw [(hfp q).2]
           simp only [r,Complex.ofReal_mul]
         _ = _ := integral_ofReal

end Quotient


section Exceptional

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (F : Finset (FinPlace K))
local notation "E" => eulerExceptionalBlock F
local notation "Z" => ((v : E)→PlaceGL (n+1) v.val)
local notation "N" => exceptionalUnipotent (n:=n) F
private abbrev localUnipotent (v : Place K) := Pattern.grp (Pattern.full (n+1)) v.Completion

private def exceptionalUnipotentEquiv : ((v : E)→localUnipotent (n:=n) v.val)≃ₜ*N where
  toFun u := ⟨fun v=>(u v).val,fun v _=>(u v).property⟩
  invFun u := fun v=>⟨u.val v,u.property v (mem_univ _)⟩
  left_inv := by intro u; rfl
  right_inv := by intro u; rfl
  map_mul' := by intro u v; rfl
  continuous_toFun := (continuous_pi fun v=>continuous_subtype_val.comp (continuous_apply v)).subtype_mk _
  continuous_invFun := continuous_pi fun v=>((continuous_apply v).comp continuous_subtype_val).subtype_mk _

private def exceptionalUnipotentHaar : Measure N :=
  (Measure.pi fun v : E=>placeUnipotentHaar (n+1) v.val).map (exceptionalUnipotentEquiv (n:=n) F)

private def exceptionalCutoff (z : Z) : ℝ≥0∞ :=
  ∏ v : E,placeWeilCutoff (n+1) v.val (z v)

private theorem measurable_exceptionalCutoff : Measurable (exceptionalCutoff (n:=n) F) :=
  Finset.measurable_prod _ fun v _=>(measurable_placeWeilCutoff (n+1) v.val).comp (measurable_pi_apply v)

private theorem exceptionalCutoff_finite (z : Z) : exceptionalCutoff F z<∞ :=
  ENNReal.prod_lt_top fun v _=>placeWeilCutoff_lt_top (n+1) v.val _

attribute [local instance] placeGL_secondCountable placeGL_locallyCompact

private theorem lintegral_exceptionalCutoff (z : Z) :
    (∫⁻ u : N,exceptionalCutoff F (u.val*z) ∂exceptionalUnipotentHaar F)=1 := by
  let ν (v : E) := placeUnipotentHaar (n+1) v.val
  let c (v : E) (u : localUnipotent (n:=n) v.val) := placeWeilCutoff (n+1) v.val (u.val*z v)
  let a (v : E) (u : localUnipotent (n:=n) v.val) := (c v u).toReal
  have hcm (v : E) : Measurable (c v) := (measurable_placeWeilCutoff (n+1) v.val).comp
    (measurable_mul_const _ |>.comp measurable_subtype_coe)
  have hcf (v : E) (u : localUnipotent (n:=n) v.val) : c v u≠∞ := (placeWeilCutoff_lt_top (n+1) v.val _).ne
  have hc1 (v : E) : (∫⁻ u,c v u ∂ν v)=1 := lintegral_placeWeilCutoff (n+1) v.val (z v)
  have ha (v : E) : Integrable (a v) (ν v) :=
    integrable_toReal_of_lintegral_ne_top (hcm v).aemeasurable (by rw [hc1]; exact ENNReal.one_ne_top)
  have ha1 (v : E) : ∫ u,a v u ∂ν v=1 := by
    have h := ofReal_integral_eq_lintegral_ofReal (ha v) (.of_forall fun u=>ENNReal.toReal_nonneg)
    simp_rw [a,ENNReal.ofReal_toReal (hcf v _)] at h
    rw [hc1] at h
    exact (ENNReal.ofReal_eq_one.mp h)
  letI (v : E) : SecondCountableTopology (localUnipotent (n:=n) v.val) := by
    letI : SecondCountableTopology (PlaceGL (n+1) v.val) := placeGL_secondCountable (n+1) v.val
    exact (Topology.IsInducing.subtypeVal : Topology.IsInducing
      (Subtype.val : localUnipotent (n:=n) v.val→PlaceGL (n+1) v.val)).secondCountableTopology
  letI (v : E) : LocallyCompactSpace (localUnipotent (n:=n) v.val) := by
    letI : LocallyCompactSpace (PlaceGL (n+1) v.val) := placeGL_locallyCompact (n+1) v.val
    exact (isClosed_patternGrp (Pattern.full (n+1)) (R:=v.val.Completion)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI (v : E) : BorelSpace (localUnipotent (n:=n) v.val) := inferInstance
  let e := exceptionalUnipotentEquiv (n:=n) F
  have hf : Measurable (fun u : N=>exceptionalCutoff F (u.val*z)) :=
    (measurable_exceptionalCutoff F).comp ((measurable_mul_const z).comp measurable_subtype_coe)
  change (∫⁻ u : N,exceptionalCutoff F (u.val*z) ∂(Measure.pi ν).map e)=1
  have he : Measurable (fun u=>e u) := e.continuous.measurable
  rw [lintegral_map hf he]
  change (∫⁻ u : (v : E)→localUnipotent (n:=n) v.val,∏ v,c v (u v) ∂Measure.pi ν)=1
  have hI : Integrable (fun u : (v : E)→localUnipotent (n:=n) v.val=>∏ v,a v (u v)) (Measure.pi ν) :=
    Integrable.fintype_prod_dep ha
  have h := ofReal_integral_eq_lintegral_ofReal hI (.of_forall fun u=>
    Finset.prod_nonneg fun v _=>ENNReal.toReal_nonneg)
  rw [integral_fintype_prod_eq_prod] at h
  simp only [ha1,Finset.prod_const_one,ENNReal.ofReal_one] at h
  have hv (u : (v : E)→localUnipotent (n:=n) v.val) :
      ENNReal.ofReal (∏ v,a v (u v))=∏ v,c v (u v) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _=>ENNReal.toReal_nonneg)]
    exact Finset.prod_congr rfl fun v _=>ENNReal.ofReal_toReal (hcf v (u v))
  simp_rw [hv] at h
  exact h.symm

private theorem adelicGLWeilCutoff_block
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1) (z : Z) :
    adelicGLWeilCutoff (n+1) (eulerBlockMatrix E z)=exceptionalCutoff F z := by
  unfold adelicGLWeilCutoff exceptionalCutoff
  have hs : Function.mulSupport (fun v : Place K=>placeWeilCutoff (n+1) v
      (adelicGLEval (n+1) v (eulerBlockMatrix E z)))⊆(E:Set (Place K)) := by
    intro v hv
    by_contra hn
    apply hv
    cases v with
    | inf w => exact (hn (place_inf_mem_eulerExceptionalBlock F w)).elim
    | fin w =>
      change placeWeilCutoff (n+1) (.fin w) (adelicGLEval (n+1) (.fin w) (eulerBlockMatrix E z))=1
      rw [adelicGLEval_eulerBlockMatrix,dif_neg (show Place.fin w∉E from hn)]
      exact placeWeilCutoff_reference_of_dx (n+1) w (hdx w (by simpa using hn)) _
        (placeGLSubgroup (n+1) (.fin w)).one_mem
  rw [finprod_eq_prod_of_mulSupport_subset _ hs,←Finset.prod_attach]
  apply Finset.prod_congr rfl
  intro v _
  rw [adelicGLEval_eulerBlockMatrix,dif_pos v.property]

variable {F}
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

/-- A common compact mirabolic system gives the genuine exceptional
Mellin factor which is entire and strictly positive on the real axis, simultaneously for
both original cuspidal representations. -/
theorem CompactCuspRowFamily.exceptionalMellin_analytic_positive
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (hdx : ∀ v∉F,(Place.fin v).dx (Place.fin v).subring=1)
    (φ : (v : E)→mirabolicSubgroup (n+1) v.val.Completion→ℂ)
    (hφ₁ : ∀ v : E,f₁∈whittakerPlaceFactorClosed μ χ₁ S₁ v.val (φ v))
    (hφ₂ : ∀ v : E,f₂∈whittakerPlaceFactorClosed μ χ₂ S₂ v.val (φ v))
    (hc : ∀ v : E,HasCompactSupportModulo (mirabolicUnipotentInclusion n v.val.Completion) (φ v))
    (h₁ : boundedWhittakerAt μ χ₁ S₁ 1 f₁=1)
    (h₂ : boundedWhittakerAt μ χ₂ S₂ 1 f₂=1) :
    (∀ s,AnalyticAt ℂ (D.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC) s) ∧
    ∀ β : ℝ,∃ r : ℝ,0<r ∧ D.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC (β:ℂ)=(r:ℂ) := by
  let η := exceptionalUnipotentHaar (n:=n) F
  let hH := isClosed_exceptionalUnipotent (n:=n) F
  letI : IsClosed (N:Set Z) := hH
  letI : PolishSpace Z := polish_of_lcsc_group Z
  letI : BorelSpace (Z⧸N) := CosetSpace.borelSpace
  letI (v : E) : SecondCountableTopology (localUnipotent (n:=n) v.val) := by
    letI : SecondCountableTopology (PlaceGL (n+1) v.val) := placeGL_secondCountable (n+1) v.val
    exact (Topology.IsInducing.subtypeVal : Topology.IsInducing
      (Subtype.val : localUnipotent (n:=n) v.val→PlaceGL (n+1) v.val)).secondCountableTopology
  letI (v : E) : LocallyCompactSpace (localUnipotent (n:=n) v.val) := by
    letI : LocallyCompactSpace (PlaceGL (n+1) v.val) := placeGL_locallyCompact (n+1) v.val
    exact (isClosed_patternGrp (Pattern.full (n+1)) (R:=v.val.Completion)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI (v : E) : BorelSpace (localUnipotent (n:=n) v.val) := inferInstance
  letI (v : E) : (placeUnipotentHaar (n+1) v.val).IsHaarMeasure := placeUnipotentHaar_isHaar _ _
  letI (v : E) : SigmaFinite (placeUnipotentHaar (n+1) v.val) := inferInstance
  letI (v : E) : MeasurableMul (localUnipotent (n:=n) v.val) := inferInstance
  letI : η.IsHaarMeasure := (exceptionalUnipotentEquiv (n:=n) F).isHaarMeasure_map _
  letI : IsMulRightInvariant η := by
    let e := exceptionalUnipotentEquiv (n:=n) F
    let τ := Measure.pi fun v : E=>placeUnipotentHaar (n+1) v.val
    change (τ.map e).IsMulRightInvariant
    rw [Measure.map_eq_comap (f:=⇑e) (g:=⇑e.symm) (μ:=τ) e.continuous.measurable e.symm.toHomeomorph.measurableEmbedding
      (.of_forall fun u=>⟨e u,e.symm_apply_apply u⟩) e.apply_symm_apply]
    exact IsMulRightInvariant.comap τ (f:=e.symm.toMonoidHom) e.symm.toHomeomorph.measurableEmbedding
  letI (v : E) : (placeGLHaar (n+1) μC v.val).IsHaarMeasure := placeGLHaar_isHaar (n+1) μC v.val
  letI : (exceptionalWhittakerMeasure F μC).IsHaarMeasure := inferInstanceAs
    (Measure.pi fun v : E=>placeGLHaar (n+1) μC v.val).IsHaarMeasure
  let f := D.exceptionalBase μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
  let m (z : Z) := determinantModulus (n+1) K (eulerBlockMatrix E z)
  have hf : Continuous f := (D.continuous_fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ 0).comp
    (continuous_eulerBlockMatrix E)
  have hm : Continuous m := (continuous_determinantModulus (n+1)).comp (continuous_eulerBlockMatrix E)
  have hp (z : Z) : 0<m z := determinantModulus_pos _
  have hmi (u : N) (z : Z) : m (u.val*z)=m z := by
    unfold m
    rw [eulerBlockMatrix_mul,map_mul]
    have h := (radicalNormOne (Pattern.full (n+1))
      ⟨eulerBlockMatrix E u.val,eulerBlockMatrix_exceptionalUnipotent u⟩).property
    rw [show determinantModulus (n+1) K (eulerBlockMatrix E u.val)=1 from h,one_mul]
  have h := compactQuotientMellin N (exceptionalWhittakerMeasure F μC) η hH
    (exceptionalCutoff F) (measurable_exceptionalCutoff F) (exceptionalCutoff_finite F)
    (lintegral_exceptionalCutoff F) f hf
    (D.exceptionalBase_unipotent μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)
    (D.exceptionalBase_compact μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ φ hφ₁ hφ₂ h₁ h₂ hc)
    m hm hp hmi
  have he (s : ℂ) : D.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC s=
    ∫ z,(exceptionalCutoff F z).toReal • (f z*(m z:ℂ)^s) ∂exceptionalWhittakerMeasure F μC := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [adelicGLWeilCutoff_block F hdx]
    simp [f,m,CompactCuspRowFamily.exceptionalBase,CompactCuspRowFamily.fullWhittakerKernel,
      Global.fullWhittakerKernel,Complex.cpow_zero]
  have hF := funext he
  rw [hF]
  refine ⟨fun s=>(h.1 s).2,h.2 (D.exceptionalBase_nonnegative μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ φ hφ₁ hφ₂ h₁ h₂) ?_⟩
  unfold f
  rw [D.exceptionalBase_one μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ h₁ h₂]
  exact one_ne_zero

end Exceptional

end TruthMines.Core.NumberTheory.Automorphic.Global
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedReferenceGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRectangleReferenceSqBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapDensityBound
public import TruthMines.Core.Analysis.HolderSpaces.CompactExtension
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapDensityBound
import Mathlib.Tactic

/-! # Interior logarithmic density on the fixed translated rectangle

The native density equation with a fixed translated cutoff bounds its
actual Dirichlet mass. The common Whitney reference mean anchors the
quadratic value moment, using the genuine product chart and measure.
The rectangle stays strictly inside the angular interval.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff ENNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem reference_subset_translated_rect {a b l u : ℝ}
    (ha:a≤ -(Real.pi/512)) (hb:Real.pi/512≤b)
    (hl:l≤Real.pi/8-Real.pi/512) (hu:Real.pi/8+Real.pi/512≤u) (t:ℝ) :
    nativeCornerReferenceDisk t⊆Icc (t+a) (t+b)×ˢ Icc l u := by
  intro p hp
  let c := microscopicEuclidean (t,Real.pi/8)
  let z := microscopicEuclidean p
  have h : ‖z-c‖≤Real.pi/512 := by
    change microscopicMeasureEquiv p∈closedBall c (Real.pi/512) at hp
    simpa only [microscopicMeasureEquiv_apply,mem_closedBall,dist_eq_norm] using hp
  have h0 : |p.1-t|≤Real.pi/512 := (microscopic_coordinate_abs_le (z-c) 0).trans h
  have h1 : |p.2-Real.pi/8|≤Real.pi/512 := (microscopic_coordinate_abs_le (z-c) 1).trans h
  obtain ⟨h0L,h0R⟩ := abs_le.mp h0
  obtain ⟨h1L,h1R⟩ := abs_le.mp h1
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- The true cutoff energy bound on any fixed interior rectangle,
uniform over all valid translated corner configurations. -/
private theorem interior_density_rectangle_energy {a b l u:ℝ}
    (_hab:a<b)(hl:0<l)(_hlu:l<u)(hu:u<Real.pi/2) :
    ∃ N≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi → ∀ t:ℝ,1≤t+a →
      let f:=fun p=>Real.log (logCornerR S T left north r0 p)
      let J:=Icc (t+a) (t+b)×ˢ Icc l u
      IntegrableOn (fun p=>conformalDot 1 f f p) J ∧
      (∫p in J,conformalDot 1 f f p)≤N := by
  let K:Set OrbitPlane:=Icc a b×ˢ Icc l u
  let O:Set OrbitPlane:=Ioo (a-1) (b+1)×ˢ Ioo 0 (Real.pi/2)
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hO:IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
  have hKO:K⊆O:=by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨hl.trans_le hp.2.1,hp.2.2.trans_lt hu⟩⟩
  obtain ⟨O',hO',hKO',hO'O,hO'comp⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:=(⊤:ℕ∞)) hO' hK.isClosed hKO'
  have hcχ:HasCompactSupport χ:=by rw [HasCompactSupport,tsupport,hχsupp];exact hO'comp
  have hsχ:tsupport χ⊆O:=by rw [tsupport,hχsupp];exact hO'O
  let N:=4*(∫p,conformalDot 1 χ χ p)
  have hN:0≤N:=mul_nonneg (by norm_num)
    (integral_nonneg (conformalGradientEnergy_nonneg 1 χ))
  refine ⟨N,hN,?_⟩
  intro S T left north r0 hr hrx hry t ht
  let J:Set OrbitPlane:=Icc (t+a) (t+b)×ˢ Icc l u
  let Ω:Set OrbitPlane:=(logCornerMap S.μ left north r0)⁻¹' Exterior
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let Q:=logCornerQ S left north r0
  let E:=fun p=>conformalDot 1 f f p
  let s:OrbitPlane:=(-t,0)
  let φ:OrbitPlane→ℝ:=fun p=>χ (p+s)
  have hφ:ContDiff ℝ ∞ φ:=hχ.comp (contDiff_id.add contDiff_const)
  have hSupp:tsupport φ=(Homeomorph.addRight s)⁻¹' tsupport χ:=
    tsupport_comp_eq_preimage χ (Homeomorph.addRight s)
  have hc:HasCompactSupport φ:=by
    rw [HasCompactSupport,hSupp]
    exact (Homeomorph.addRight s).isCompact_preimage.mpr hcχ
  have hsub:tsupport φ⊆Ω:=by
    intro p hp
    rw [hSupp] at hp
    have h:=hsχ hp
    change p.1+(-t)∈Ioo (a-1) (b+1) ∧ p.2+0∈Ioo 0 (Real.pi/2) at h
    have hp0:0≤p.1:=by linarith [h.1.1]
    exact logCornerMap_interior S.μ_pos hr hrx hry left north hp0 (by simpa using h.2)
  have hone:∀p∈J,φ p=1:=by
    intro p hp
    apply (hχone (p+s)).mp
    change p.1+(-t)∈Icc a b ∧ p.2+0∈Icc l u
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,by simpa using hp.2⟩
  have hΩ:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo).preimage (logCornerMap_smooth _ _ _ _).continuous
  have hJΩ:J⊆Ω:=by
    intro p hp
    exact logCornerMap_interior S.μ_pos hr hrx hry left north
      (by linarith [hp.1.1]) ⟨hl.trans_le hp.2.1,hp.2.2.trans_lt hu⟩
  have hf:ContDiffOn ℝ ∞ f Ω:=(logCornerR_smooth S T left north r0).contDiffOn.log
    (fun z hz=>(logCornerR_pos S T left north r0 hz).ne')
  have hE:ContinuousOn E Ω:=conformalGradientEnergy_continuousOn 1 f Ω
    (fun p hp=>hf.contDiffAt (hΩ.mem_nhds hp))
  have hQ:ContinuousOn Q Ω:=(contDiff_const.mul ((contDiff_const.mul
    (logCornerSigma_smooth_reflected S left north hr)).exp) : ContDiff ℝ ∞ Q).continuous.continuousOn
  let L:=fun p=>φ p^2*(Q p+1/2*E p)
  have hiL:Integrable L volume:=by
    have hL0:ContDiff ℝ 0 L:=compact_local_product hΩ ((hφ.pow 2).of_le (by simp))
      (compact_pow2_sub hsub) (contDiffOn_zero.mpr (hQ.add (continuousOn_const.mul hE)))
    exact hL0.continuous.integrable_of_hasCompactSupport (compact_pow2 hc).mul_right
  have hQpos(p:OrbitPlane):0≤Q p:=by
    change 0≤2*S.Λ*Real.exp _
    exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
  have hLpos(p:OrbitPlane):0≤L p:=mul_nonneg (sq_nonneg _)
    (add_nonneg (hQpos p) (mul_nonneg (by norm_num) (conformalGradientEnergy_nonneg 1 f p)))
  have hEI:IntegrableOn E J:=(hE.mono hJΩ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hCut:=logCorner_cutoff_energy S T left north hr hφ hc hsub
  have hTrans:(∫p,conformalDot 1 φ φ p)=∫p,conformalDot 1 χ χ p:=by
    have H:∀p,conformalDot 1 φ φ p=conformalDot 1 χ χ (p+s):=cornerTranslation_dot hχ s
    simp_rw [H]
    have h:MeasurePreserving (fun p:OrbitPlane=>p+s) volume volume:=by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_add_right (volume:Measure ℝ) s.1).prod
        (measurePreserving_add_right (volume:Measure ℝ) s.2)
    exact h.integral_comp (Homeomorph.addRight s).measurableEmbedding (fun p=>conformalDot 1 χ χ p)
  refine ⟨hEI,?_⟩
  calc (∫p in J,E p)≤∫p in J,2*L p:=
        setIntegral_mono_on hEI ((hiL.const_mul 2).integrableOn)
          (measurableSet_Icc.prod measurableSet_Icc) (fun p hp=>by
            change E p≤2*(φ p^2*(Q p+1/2*E p))
            rw [hone p hp]
            nlinarith [hQpos p])
       _≤∫p,2*L p:=setIntegral_le_integral (hiL.const_mul 2)
         (Eventually.of_forall fun p=>mul_nonneg (by norm_num) (hLpos p))
       _=2*(∫p,L p):=integral_const_mul 2 _
       _≤2*(2*(∫p,conformalDot 1 φ φ p)):=mul_le_mul_of_nonneg_left hCut (by norm_num)
       _=N:=by rw [hTrans];unfold N;ring

/-- Actual interior H1 control of the logarithmic density after
subtracting its common Whitney reference mean. Neither the
unsubtracted mean nor any boundary higher moment is asserted. -/
theorem nativeCorner_interior_logDensity_H1_bound {a b l u:ℝ}
    (hab:a<b)(hl:0<l)(hlu:l<u)(hu:u<Real.pi/2)
    (ha:a≤ -(Real.pi/512)) (hb:Real.pi/512≤b)
    (hlD:l≤Real.pi/8-Real.pi/512) (huD:Real.pi/8+Real.pi/512≤u) :
    ∃ tmin≥1,∃ C≥0,∀ (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t_ref:ℝ),
      0<r0 → r0≤S.μ*Real.pi/2 → r0≤Real.pi/2 → tmin≤t_ref →
      let K:=cornerPackedRect a b l u
      let q:=cornerNormalizedPull 1 t_ref (fun p=>Real.log (logCornerR S T left north r0 p))
      let m:=nativeCornerRetainedReference S T left north r0 t_ref
      IntegrableOn (fun z=>‖planarGradient q z‖^2) K ∧
      (∫z in K,‖planarGradient q z‖^2)≤C ∧
      IntegrableOn (fun z=>(q z-m)^2) K ∧ (∫z in K,(q z-m)^2)≤C := by
  let ell:=u-l
  have hell:0<ell:=sub_pos.mpr hlu
  have heq:l+ell=u:=by dsimp [ell];ring
  let K:=cornerPackedRect a b l u
  let R:=NativeStrip.rect a b ell
  let F:=cornerProductChart l
  let v0:=Real.pi*(Real.pi/512)^2
  have hv0:0<v0:=by dsimp [v0];positivity
  obtain ⟨N,hN,HN⟩:=interior_density_rectangle_energy hab hl hlu hu
  obtain ⟨C',hC',HC⟩:=NativeStrip.fixed_rectangle_sq_bound_of_reference_mean
    hab hell (show 0≤2*N by positivity) (show 0≤(0:ℝ) by norm_num) hv0
  let tmin:=max 1 (1-a)
  refine ⟨tmin,le_max_left _ _,N+C',add_nonneg hN hC',?_⟩
  intro S T left north r0 t_ref hr hrx hry ht _ q m
  have htime:1≤t_ref+a:=by linarith [le_max_right (1:ℝ) (1-a)]
  have hrx':r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let J:Set OrbitPlane:=Icc (t_ref+a) (t_ref+b)×ˢ Icc l u
  let Egrad:=fun p=>conformalDot 1 f f p
  let Dabs:=nativeCornerReferenceDisk t_ref
  let D:=cornerShiftEquiv t_ref ⁻¹' Dabs
  let E:=F ⁻¹' D
  have hK:IsCompact K:=cornerPackedRect_compact a b l u
  have hJ:MeasurableSet J:=measurableSet_Icc.prod measurableSet_Icc
  have hpre:cornerShiftEquiv t_ref ⁻¹' J=K:=by
    ext z
    change cornerShiftEquiv t_ref z∈J↔z∈K
    rw [cornerShiftEquiv_apply]
    change (t_ref+z 0∈Icc (t_ref+a) (t_ref+b)∧z 1∈Icc l u)↔
      z 0∈Icc a b∧z 1∈Icc l u
    constructor <;> rintro ⟨h0,h1⟩ <;> exact ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,h1⟩
  obtain ⟨hiG,hG⟩:=HN S T left north hr hrx' hry' t_ref htime
  let Ω:=(logCornerMap S.μ left north r0)⁻¹' Exterior
  have hΩ:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo).preimage (logCornerMap_smooth _ _ _ _).continuous
  have hf:ContDiffOn ℝ ∞ f Ω:=(logCornerR_smooth S T left north r0).contDiffOn.log
    (fun z hz=>(logCornerR_pos S T left north r0 hz).ne')
  let O:=nativeCornerStrip 0 (Real.pi/2)∩{z:E₂|0<t_ref+z 0}
  have hO:IsOpen O:=(nativeCornerStrip_open _ _).inter
    (isOpen_lt continuous_const (continuous_const.add (EuclideanSpace.proj (0:Fin 2)).continuous))
  have hKO:K⊆O:=by
    intro z hz
    have hz0:a≤z 0:=hz.1.1
    refine ⟨⟨hl.trans_le hz.2.1,hz.2.2.trans_lt hu⟩,?_⟩
    exact show 0<t_ref+z 0 by linarith only [htime,hz0]
  have hshift (z:E₂)(hz:z∈O):cornerShiftEquiv t_ref z∈Ω:=by
    rw [show cornerShiftEquiv t_ref z=(t_ref+z 0,z 1) from cornerShiftEquiv_apply t_ref z]
    exact logCornerMap_interior S.μ_pos hr hrx' hry' left north hz.2.le hz.1
  have hqs (z:E₂)(hz:z∈O):ContDiffAt ℝ ∞ q z:=
    cornerNormalizedPull_smoothAt 1 t_ref (hf.contDiffAt (hΩ.mem_nhds (hshift z hz)))
  have hgpoint (z:E₂)(hz:z∈K):‖planarGradient q z‖^2=Egrad (cornerShiftEquiv t_ref z):=by
    have H:=cornerNormalizedPull_planarGradient_sq 1 t_ref
      ((hf.contDiffAt (hΩ.mem_nhds (hshift z (hKO hz)))).differentiableAt (by simp))
    simpa only [one_pow,div_one] using H
  have hiG' : IntegrableOn (fun z=>Egrad (cornerShiftEquiv t_ref z)) K:=by
    rw [←hpre]
    exact (cornerShift_integrableOn t_ref Egrad J).mpr hiG
  have hgi:IntegrableOn (fun z=>‖planarGradient q z‖^2) K:=
    hiG'.congr_fun (fun z hz=>(hgpoint z hz).symm) hK.measurableSet
  have hgrad:(∫z in K,‖planarGradient q z‖^2)≤N:=by
    calc
      _=∫z in K,Egrad (cornerShiftEquiv t_ref z):=setIntegral_congr_fun hK.measurableSet hgpoint
      _=∫p in J,Egrad p:=by rw [←hpre];exact cornerShift_integral t_ref Egrad J
      _≤_:=hG
  obtain ⟨Q,hQ,_,eqQ⟩:=exists_compact_smooth_extension hK hO hKO hqs
  let v:=Q∘F
  have hv:ContDiff ℝ ∞ v:=hQ.comp (cornerProductChart_smooth l)
  have hKR:cornerProductChart l ⁻¹' K=R:=by
    unfold K R
    rw [←heq,cornerProductChart_preimage_rect]
  have hDabs:MeasurableSet Dabs:=(nativeCornerReferenceDisk_compact t_ref).measurableSet
  have hD:MeasurableSet D:=hDabs.preimage (cornerShiftEquiv t_ref).measurable
  have hDK:D⊆K:=by
    rw [←hpre]
    exact preimage_mono (reference_subset_translated_rect ha hb hlD huD t_ref)
  have hE:MeasurableSet E:=hD.preimage F.measurable
  have hER:E⊆R:=by rw [←hKR];exact preimage_mono hDK
  have hvolE:volume.real E=volume.real Dabs:=by
    unfold E D
    rw [measureReal_def,measureReal_def,(cornerProductChart_preserving l).measure_preimage hD.nullMeasurableSet,
      (cornerShiftEquiv_preserving t_ref).measure_preimage hDabs.nullMeasurableSet]
  have hvolE0:v0≤volume.real E:=by rw [hvolE,nativeCornerReferenceDisk_volume]
  have hmean:NativeStrip.referenceMean E v=m:=by
    unfold NativeStrip.referenceMean
    rw [hvolE]
    change (∫ p in E,v p)/volume.real Dabs=nativeCornerRetainedReference S T left north r0 t_ref
    rw [nativeCornerRetainedReference_eq_referenceMean]
    unfold NativeStrip.referenceMean
    congr 1
    calc
      (∫p in E,v p)=(∫z in D,Q z):=by
        conv_rhs => rw [←(cornerProductChart_preserving l).map_eq,setIntegral_map_equiv]
        rfl
      _=∫z in D,q z:=setIntegral_congr_fun hD (fun z hz=>(eqQ z (hDK hz)).eq_of_nhds)
      _=∫p in Dabs,f p:=by
        simpa only [q,cornerNormalizedPull,div_one] using cornerShift_integral t_ref f Dabs
  have hder (i:Fin 2)(z:E₂)(hz:z∈K):partialDeriv i Q z=partialDeriv i q z:=by
    unfold partialDeriv
    rw [(eqQ z hz).fderiv_eq]
  have hI (i:Fin 2):IntegrableOn (fun z=>(partialDeriv i Q z)^2) K:=
    ((partialDeriv_smooth hQ i).continuous.pow 2).continuousOn.integrableOn_compact hK
  have hcomp (i:Fin 2):(∫p in R,(orbD i v p)^2)≤N:=by
    have hpt (z:E₂)(hz:z∈K):(partialDeriv i Q z)^2≤‖planarGradient q z‖^2:=by
      rw [hder i z hz]
      have H:|partialDeriv i q z|≤‖planarGradient q z‖:=by
        simpa [planarGradient] using microscopic_coordinate_abs_le (planarGradient q z) i
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
    calc
      _=∫p in R,(partialDeriv i Q (F p))^2:=by
        apply setIntegral_congr_fun (isCompact_Icc.prod isCompact_Icc).measurableSet
        intro p _
        change (orbD i (Q∘cornerProductChart l) p)^2=(partialDeriv i Q (cornerProductChart l p))^2
        rw [cornerProductChart_orbD l ((hQ.differentiable (by simp)) _) i]
      _=∫z in K,(partialDeriv i Q z)^2:=by
        unfold K
        rw [←heq]
        exact (cornerPackedRect_integral (fun z=>(partialDeriv i Q z)^2) a b l ell).symm
      _≤_ := (setIntegral_mono_on (hI i) hgi hK.measurableSet hpt).trans hgrad
  have hgrad':(∫p in R,(orbD 0 v p)^2)+(∫p in R,(orbD 1 v p)^2)≤2*N:=
    by linarith [hcomp 0,hcomp 1]
  obtain ⟨hInt,hbound⟩:=HC v hv hgrad' E m hE hER hvolE0 (by rw [hmean,sub_self,abs_zero])
  have hn (z:E₂)(hz:z∈K):(Q z-m)^2=(q z-m)^2:=by rw [(eqQ z hz).eq_of_nhds]
  have hInt':IntegrableOn (fun z=>(Q z-m)^2) K:=by
    unfold K
    rw [←heq]
    exact (cornerPackedRect_integrableOn (fun z=>(Q z-m)^2) a b l ell).mpr hInt
  have hval:(∫z in K,(q z-m)^2)≤C':=by
    calc
      _=∫z in K,(Q z-m)^2:=(setIntegral_congr_fun hK.measurableSet hn).symm
      _=∫p in R,(v p-m)^2:=by
        unfold K
        rw [←heq]
        exact cornerPackedRect_integral (fun z=>(Q z-m)^2) a b l ell
      _≤_:=hbound
  exact ⟨hgi,hgrad.trans (by linarith),hInt'.congr_fun hn hK.measurableSet,hval.trans (by linarith)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

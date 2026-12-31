/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.ReferenceRingMetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Genuine derivatives and positive screen of the ring reference
-/
@[expose] public noncomputable section
open Set Matrix Finset TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma refD_div {f g : E→ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : g x≠0) (i : I) :
    D i (fun y=>f y/g y) x=(D i f x*g x-f x*D i g x)/g x^2 := by
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  have h := hf.hasFDerivAt.fun_mul hi
  have h' := h.fderiv
  simp only [Function.comp_def] at h'
  simp only [D,Coordinate.partialAlong,div_eq_mul_inv]
  rw [h']
  simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul]
  field_simp [hn]
  ring

lemma ringP_partial {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i ringP x=ringDP x i := by
  have hp := ringP_pos hx
  have hs : x 3^2+x 4^2≠0 := by rw [← ringP_sq];exact pow_ne_zero _ hp.ne'
  have d (j : I) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j x
  have h := (((d 3).pow 2).fun_add ((d 4).pow 2)).sqrt hs
  change HasFDerivAt ringP _ x at h
  rw [D,Coordinate.partialAlong,h.fderiv]
  fin_cases i <;> norm_num [ringDP,e,Pi.single_apply,smul_eq_mul,ringP,ringRho34,proj4] <;>
    field_simp [show Real.sqrt (x 3^2+x 4^2)≠0 from hp.ne'] <;> ring

lemma ringR_partial {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i ringR x=ringDR x i := by
  have hp := (ringP_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have hs : x 1^2+x 2^2+(ringP x-2)^2≠0 :=
    (Real.sqrt_pos.mp (ringR_pos hx)).ne'
  have d (j : I) := hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : I=>ℝ) j x
  have h := ((((d 1).pow 2).fun_add ((d 2).pow 2)).fun_add ((hp.hasFDerivAt.sub_const 2).pow 2)).sqrt hs
  change HasFDerivAt ringR _ x at h
  rw [D,Coordinate.partialAlong,h.fderiv]
  simp only [_root_.smul_apply,_root_.add_apply,smul_eq_mul]
  have hdp := ringP_partial hx i
  unfold D Coordinate.partialAlong at hdp
  rw [hdp]
  fin_cases i <;> norm_num [ringDR,ringDP,e,Pi.single_apply,ringR,ringRho2,ringP,ringRho34,proj4] <;>
    ring

lemma ringN_partial1 {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i (fun y=>ringN y 0) x=ringDN1 x i := by
  have hr := (ringR_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  change D i (fun y=>y 1/ringR y) x=_
  rw [refD_div (by fun_prop) hr (ringR_pos hx).ne',refD_coord,ringR_partial hx]
  change (e i 1*ringR x-x 1*ringDR x i)/ringR x^2=
    ((if i=1 then 1 else 0)-(x 1/ringR x)*ringDR x i)/ringR x
  simp only [e,Pi.single_apply,eq_comm]
  field_simp [(ringR_pos hx).ne']

lemma ringN_partial2 {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i (fun y=>ringN y 1) x=ringDN2 x i := by
  have hr := (ringR_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  change D i (fun y=>y 2/ringR y) x=_
  rw [refD_div (by fun_prop) hr (ringR_pos hx).ne',refD_coord,ringR_partial hx]
  change (e i 2*ringR x-x 2*ringDR x i)/ringR x^2=
    ((if i=2 then 1 else 0)-(x 2/ringR x)*ringDR x i)/ringR x
  simp only [e,Pi.single_apply,eq_comm]
  field_simp [(ringR_pos hx).ne']

lemma ringN_partial3 {x : E} (hx : x∈ringFullDomain) (i : I) :
    D i (fun y=>ringN y 2) x=ringDN3 x i := by
  have hr := (ringR_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have hp := (ringP_smooth.contDiffAt (ringFullDomain_open.mem_nhds hx)).differentiableAt (by simp)
  change D i (fun y=>(ringP y-2)/ringR y) x=_
  rw [refD_div (f:=fun y=>ringP y-2) (show DifferentiableAt ℝ (fun y=>ringP y-2) x from hp.sub (differentiableAt_const _)) hr (ringR_pos hx).ne',ringR_partial hx]
  have hD : D i (fun y=>ringP y-2) x=ringDP x i := by
    unfold D
    rw [Coordinate.partialAlong_sub e hp (differentiableAt_const _), Coordinate.partialAlong_const,sub_zero]
    exact ringP_partial hx i
  rw [hD]
  change (ringDP x i*ringR x-(ringP x-2)*ringDR x i)/ringR x^2=
    (ringDP x i-((ringP x-2)/ringR x)*ringDR x i)/ringR x
  field_simp [(ringR_pos hx).ne']

lemma ringDR_cov_unit {x : E} (hx : x∈ringFullDomain) : mpCov (ringDR x) (ringDR x)=1 := by
  have hn := ringGrad_unit hx
  rw [ringDR_eq false hx]
  unfold mpCov HorizonShell4.radialDir HorizonShell4.gradR
  simp [Fin.sum_univ_five,embed4,ringShell]
  change D4 0 ringRadius (proj4 x)*D4 0 ringRadius (proj4 x)+
    D4 1 ringRadius (proj4 x)*D4 1 ringRadius (proj4 x)+
    D4 2 ringRadius (proj4 x)*D4 2 ringRadius (proj4 x)+
    D4 3 ringRadius (proj4 x)*D4 3 ringRadius (proj4 x)=1
  simpa [dot4,Fin.sum_univ_four] using hn

lemma ringDR_cov_split (x w : E) :
    mpCov (ringDR x) w=ringN x 0*w 1+ringN x 1*w 2+ringN x 2*mpCov (ringDP x) w := by
  simp [mpCov,ringDR,ringDP,ringN,ringUnit3,Fin.sum_univ_five,proj4,ringP,ringR]
  ring

lemma ringDP_cov_DR {x : E} (hx : x∈ringFullDomain) :
    mpCov (ringDP x) (ringDR x)=ringN x 2 := by
  have hp := ringP_pos hx
  have hr := ringR_pos hx
  norm_num [mpCov,Fin.sum_univ_five,ringDP,ringDR]
  change x 3/ringP x*((ringP x-2)*(x 3/ringP x)/ringR x)+
    x 4/ringP x*((ringP x-2)*(x 4/ringP x)/ringR x)=(ringP x-2)/ringR x
  field_simp [hp.ne',hr.ne']
  linear_combination -(ringP x-2)*ringP_sq x

lemma ringDPsi_cov_DR {x : E} (hx : x∈ringFullDomain) :
    mpCov (ringDPsi x) (ringDR x)=0 := by
  simp [mpCov,Fin.sum_univ_five,ringDP,ringDR,ringDPsi]
  ring

lemma ringDN1_cov (x w : E) :
    mpCov (ringDN1 x) w=(w 1-ringN x 0*mpCov (ringDR x) w)/ringR x := by
  simp [mpCov,ringDN1,Fin.sum_univ_five]
  ring

lemma ringDN2_cov (x w : E) :
    mpCov (ringDN2 x) w=(w 2-ringN x 1*mpCov (ringDR x) w)/ringR x := by
  simp [mpCov,ringDN2,Fin.sum_univ_five]
  ring

lemma ringDN3_cov (x w : E) :
    mpCov (ringDN3 x) w=(mpCov (ringDP x) w-ringN x 2*mpCov (ringDR x) w)/ringR x := by
  simp [mpCov,ringDN3,Fin.sum_univ_five]
  ring

lemma ringW_cov (x w : E) :
    mpCov (ringW x) w=ringN x 0*mpCov (ringDN2 x) w-ringN x 1*mpCov (ringDN1 x) w := by
  simp [mpCov,ringW,Fin.sum_univ_five]
  ring

lemma ringH_cov (b : ℝ) (x w : E) :
    mpCov (ringH b x) w=
      ((2/(1+ringN x 2^2))*(mpCov (ringW x) w+b*ringSinSq x*mpCov (ringDPsi x) w)-
        ringN x 2*mpCov (ringDN3 x) w)/ringGam x := by
  simp [mpCov,ringH,ringKFlat,ringDGam,Fin.sum_univ_five]
  ring

lemma ringDR_time (x : E) : ringDR x 0=0 := by simp [ringDR]

lemma ringDR_DN {x : E} (hx : x∈ringFullDomain) :
    mpCov (ringDN1 x) (ringDR x)=0 ∧ mpCov (ringDN2 x) (ringDR x)=0 ∧
      mpCov (ringDN3 x) (ringDR x)=0 := by
  rw [ringDN1_cov,ringDN2_cov,ringDN3_cov,ringDR_cov_unit hx,ringDP_cov_DR hx]
  simp [ringDR,ringN,ringUnit3,proj4,ringR]

lemma referenceRing_gaussian_null (b ell : ℝ) {x : E} (hx : x∈ringFullDomain) (w : E) :
    form (referenceTwistedNHEKRing b ell x) (ringDR x) w=w 0 := by
  have hd := ringDR_DN hx
  have hw : mpCov (ringW x) (ringDR x)=0 := by rw [ringW_cov,hd.1,hd.2.1]; ring
  have hh : mpCov (ringH b x) (ringDR x)=0 := by
    rw [ringH_cov,hw,ringDPsi_cov_DR hx,hd.2.2]
    ring
  rw [referenceRing_form,ringDR_time,ringDR_cov_unit hx,hd.1,hd.2.1,hd.2.2,hw,
    ringDPsi_cov_DR hx,hh]
  ring

lemma ringScreen_injective {x w : E} (hx : x∈ringFullDomain) (h0 : w 0=0)
    (ht : mpCov (ringDR x) w=0) (h1 : mpCov (ringDN1 x) w=0)
    (h2 : mpCov (ringDN2 x) w=0) (h3 : mpCov (ringDN3 x) w=0)
    (hψ : mpCov (ringDPsi x) w=0) : w=0 := by
  have hp := ringP_pos hx
  have hr := ringR_pos hx
  rw [ringDN1_cov,ht,mul_zero,sub_zero,div_eq_zero_iff] at h1
  rw [ringDN2_cov,ht,mul_zero,sub_zero,div_eq_zero_iff] at h2
  rw [ringDN3_cov,ht,mul_zero,sub_zero,div_eq_zero_iff] at h3
  have h1' := h1.resolve_right hr.ne'
  have h2' := h2.resolve_right hr.ne'
  have h3' := h3.resolve_right hr.ne'
  simp [mpCov,ringDP,Fin.sum_univ_five] at h3'
  simp [mpCov,ringDPsi,Fin.sum_univ_five] at hψ
  have hp2 : x 3^2+x 4^2≠0 := by rw [← ringP_sq];exact pow_ne_zero _ hp.ne'
  field_simp [hp.ne'] at h3'
  field_simp [hp2] at hψ
  have h3'' : w 3=0 := by
    apply (mul_left_cancel₀ hp2)
    rw [mul_zero]
    linear_combination x 3*h3'-x 4*hψ
  have h4'' : w 4=0 := by
    apply (mul_left_cancel₀ hp2)
    rw [mul_zero]
    linear_combination x 4*h3'+x 3*hψ
  ext i
  fin_cases i <;> simp [h0,h1',h2',h3'',h4'']

lemma ringScreen_tangent {x w : E} (hx : x∈ringFullDomain) (ht : mpCov (ringDR x) w=0) :
    ringN x 0*mpCov (ringDN1 x) w+ringN x 1*mpCov (ringDN2 x) w+
      ringN x 2*mpCov (ringDN3 x) w=0 := by
  rw [ringDN1_cov,ringDN2_cov,ringDN3_cov]
  simp only [ht,mul_zero,sub_zero]
  have h := ringDR_cov_split x w
  rw [ht] at h
  field_simp [(ringR_pos hx).ne']
  linarith

lemma ringScreen_square {x w : E} (hx : x∈ringFullDomain) (ht : mpCov (ringDR x) w=0) :
    ringSinSq x*(mpCov (ringDN1 x) w^2+mpCov (ringDN2 x) w^2+mpCov (ringDN3 x) w^2)=
      mpCov (ringDN3 x) w^2+mpCov (ringW x) w^2 := by
  rw [ringW_cov]
  have hn := ringN_sq hx
  have h := ringScreen_tangent hx ht
  unfold ringSinSq at hn ⊢
  linear_combination (mpCov (ringDN3 x) w)^2*hn +
    (ringN x 0*mpCov (ringDN1 x) w+ringN x 1*mpCov (ringDN2 x) w-
      ringN x 2*mpCov (ringDN3 x) w)*h

lemma ringSection_square {b ell : ℝ} {x w : E} (hx : x∈ringFullDomain)
    (h0 : w 0=0) (ht : mpCov (ringDR x) w=0) :
    ringSinSq x*form (referenceTwistedNHEKRing b ell x) w w=
      ringGam x*mpCov (ringDN3 x) w^2+
      (2/(1+ringN x 2^2))*(mpCov (ringW x) w+b*ringSinSq x*mpCov (ringDPsi x) w)^2+
      ell^2*ringSinSq x*mpCov (ringDPsi x) w^2 := by
  rw [referenceRing_form,h0]
  simp only [zero_mul,mul_zero,zero_add,add_zero,← pow_two]
  have hs := ringScreen_square hx ht
  have hn := ringN_sq hx
  unfold ringGam ringWC ringPC ringPP
  field_simp [ringDen_ne x]
  linear_combination (1+ringN x 2^2)^2*hs+
    (3+ringN x 2^2)*mpCov (ringW x) w^2*hn

lemma referenceRing_section_pos {b ell : ℝ} (he : ell≠0) {x w : E} (hx : x∈ringFullDomain)
    (h0 : w 0=0) (ht : mpCov (ringDR x) w=0) (hw : w≠0) :
    0<form (referenceTwistedNHEKRing b ell x) w w := by
  by_contra! hneg
  let d1 := mpCov (ringDN1 x) w
  let d2 := mpCov (ringDN2 x) w
  let d3 := mpCov (ringDN3 x) w
  let dψ := mpCov (ringDPsi x) w
  let W := mpCov (ringW x) w
  have hg := ringGam_pos x
  have hcoef : 0<2/(1+ringN x 2^2) := by positivity
  have hel : 0<ell^2 := sq_pos_of_ne_zero he
  have hs : 0≤ringSinSq x := by unfold ringSinSq; positivity
  by_cases hz : ringSinSq x=0
  · have hn1 : ringN x 0=0 := by
      unfold ringSinSq at hz
      nlinarith [sq_nonneg (ringN x 0),sq_nonneg (ringN x 1)]
    have hn2 : ringN x 1=0 := by
      unfold ringSinSq at hz
      nlinarith [sq_nonneg (ringN x 0),sq_nonneg (ringN x 1)]
    have hW : W=0 := by unfold W; rw [ringW_cov,hn1,hn2]; ring
    rw [referenceRing_form,h0] at hneg
    simp only [zero_mul,mul_zero,zero_add,add_zero] at hneg
    change ringGam x*(d1*d1+d2*d2+d3*d3)+ringWC x*W*W+
      ringPC b x*(W*dψ+dψ*W)+ringPP b ell x*dψ*dψ≤0 at hneg
    rw [hW] at hneg
    simp only [ringPP,hz,mul_zero,zero_div,zero_add,zero_mul,add_zero] at hneg
    have hsums : d1*d1+d2*d2+d3*d3≤0 := by
      have hh : 0≤ell^2*dψ*dψ := by rw [mul_assoc,← pow_two];exact mul_nonneg hel.le (sq_nonneg _)
      by_contra! h
      exact (not_lt_of_ge hneg) (add_pos_of_pos_of_nonneg (mul_pos hg h) hh)
    have h1 : d1=0 := by nlinarith [sq_nonneg d2,sq_nonneg d3]
    have h2 : d2=0 := by nlinarith [sq_nonneg d1,sq_nonneg d3]
    have h3 : d3=0 := by nlinarith [sq_nonneg d1,sq_nonneg d2]
    rw [h1,h2,h3] at hneg
    simp only [zero_mul,zero_add,mul_zero] at hneg
    have hψ : dψ=0 := by
      by_contra! h
      have hh := mul_pos hel (sq_pos_of_ne_zero h)
      apply (not_lt_of_ge hneg)
      simpa only [pow_two,mul_assoc] using hh
    exact hw (ringScreen_injective hx h0 ht h1 h2 h3 hψ)
  · have hsp := lt_of_le_of_ne hs (Ne.symm hz)
    have heq := ringSection_square (b:=b) (ell:=ell) hx h0 ht
    have hprod := mul_nonpos_of_nonneg_of_nonpos hs hneg
    rw [heq] at hprod
    change ringGam x*d3^2+2/(1+ringN x 2^2)*(W+b*ringSinSq x*dψ)^2+
      ell^2*ringSinSq x*dψ^2≤0 at hprod
    have h3 : d3=0 := by
      by_contra! hn
      exact (not_lt_of_ge hprod) (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (mul_pos hg (sq_pos_of_ne_zero hn)) (mul_nonneg hcoef.le (sq_nonneg _)))
        (mul_nonneg (mul_nonneg hel.le hs) (sq_nonneg _)))
    have hψ : dψ=0 := by
      by_contra! hn
      exact (not_lt_of_ge hprod) (add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg hg.le (sq_nonneg _)) (mul_nonneg hcoef.le (sq_nonneg _)))
        (mul_pos (mul_pos hel hsp) (sq_pos_of_ne_zero hn)))
    have hW : W=0 := by
      by_contra! hn
      rw [hψ,mul_zero,add_zero] at hprod
      exact (not_lt_of_ge hprod) (add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg hg.le (sq_nonneg _)) (mul_pos hcoef (sq_pos_of_ne_zero hn)))
        (mul_nonneg (mul_nonneg hel.le hs) (sq_nonneg _)))
    have h := ringScreen_square hx ht
    change ringSinSq x*(d1^2+d2^2+d3^2)=d3^2+W^2 at h
    simp [h3,hW] at h
    have h1 : d1=0 := by
      rcases h with h|h
      · exact (hz h).elim
      · nlinarith [sq_nonneg d2]
    have h2 : d2=0 := by
      rcases h with h|h
      · exact (hz h).elim
      · nlinarith [sq_nonneg d1]
    exact hw (ringScreen_injective hx h0 ht h1 h2 h3 hψ)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

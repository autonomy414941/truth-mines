/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserBallPoincareAux
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-! # Local quadratic Poincaré inequality on actual three-dimensional balls

This is the ordinary convex-ball Poincaré inequality used in the local
weak Harnack argument. The proof is the classical segment argument:
FTC and Cauchy--Schwarz, Fubini, and two affine changes of variable
according as the segment parameter is above or below one half.
See Grigor'yan, *Elliptic and Parabolic Equations*, lecture notes §3.4.
The statement is genuinely local in the smooth function.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

private abbrev volE : Measure E := volume
private abbrev volPair : Measure (E×E) := volE.prod volE

private theorem segment_continuous : Continuous (fun p : (E×E)×ℝ=>
    poincareSegment p.1.1 p.1.2 p.2) := by
  unfold poincareSegment
  fun_prop

private theorem pair_section_continuous (G : E→ℝ) (hG : Continuous G) (t : ℝ) :
    Continuous (fun p : E×E=>G (poincareSegment p.1 p.2 t)) :=
  hG.comp (segment_continuous.comp (continuous_id.prodMk continuous_const))

private theorem pair_gradient_integral_le (G : E→ℝ) (hG : Continuous G)
    (hG0 : ∀z,0≤G z) (c : E) {R t : ℝ} (hR : 0<R) (ht : t∈Icc (0:ℝ) 1) :
    (∫ p in closedBall c R×ˢclosedBall c R,
      G (poincareSegment p.1 p.2 t) ∂volPair) ≤
      volume.real (closedBall c R)*(8*(∫ z in closedBall c R,G z)) := by
  let B:=closedBall c R
  let K:=8*(∫ z in B,G z)
  have hB:=isCompact_closedBall c R
  have hF:=pair_section_continuous G hG t
  have hi : IntegrableOn (fun p : E×E=>G (poincareSegment p.1 p.2 t)) (B×ˢB) volPair :=
    hF.continuousOn.integrableOn_compact (hB.prod hB)
  by_cases h : (1/2:ℝ)≤t
  · rw [setIntegral_prod _ hi]
    have hc : Continuous (fun x=>∫ y in B,G (poincareSegment x y t)) :=
      continuous_parametric_integral_of_continuous hF hB
    have I : (∫ x in B,∫ y in B,G (poincareSegment x y t))≤∫ _x in B,K := by
      apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact hB)
        (continuous_const.continuousOn.integrableOn_compact hB) measurableSet_closedBall
      intro x hx
      exact poincare_affine_ball_integral_le G hG hG0 hR.le hx h ht.2
    rw [setIntegral_const,smul_eq_mul] at I
    exact I
  · have hswap : (∫ p in B×ˢB,G (poincareSegment p.1 p.2 t) ∂volPair)=
        ∫ y in B,∫ x in B,G (poincareSegment x y t) := by
      have hj : IntegrableOn (fun p : E×E=>G (poincareSegment p.2 p.1 t)) (B×ˢB) volPair :=
        (hF.comp continuous_swap).continuousOn.integrableOn_compact (hB.prod hB)
      exact (setIntegral_prod_swap B B (fun p : E×E=>G (poincareSegment p.1 p.2 t))).symm.trans
        (setIntegral_prod _ hj)
    rw [hswap]
    have hc : Continuous (fun y=>∫ x in B,G (poincareSegment x y t)) :=
      continuous_parametric_integral_of_continuous
        (f:=fun y x=>G (poincareSegment x y t)) (hF.comp continuous_swap) hB
    have I : (∫ y in B,∫ x in B,G (poincareSegment x y t))≤∫ _y in B,K := by
      apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact hB)
        (continuous_const.continuousOn.integrableOn_compact hB) measurableSet_closedBall
      intro y hy
      have A:=poincare_affine_ball_integral_le G hG hG0 hR.le hy
        (by linarith : (1/2:ℝ)≤1-t) (by linarith [ht.1] : 1-t≤1)
      simpa only [poincareSegment,show 1-(1-t)=t by ring,add_comm] using A
    rw [setIntegral_const,smul_eq_mul] at I
    exact I

private theorem integrated_segment_le (G : E→ℝ) (hG : Continuous G)
    (hG0 : ∀z,0≤G z) (c : E) {R : ℝ} (hR : 0<R) :
    (∫ p in closedBall c R×ˢclosedBall c R,
      (∫ t in Icc (0:ℝ) 1,G (poincareSegment p.1 p.2 t)) ∂volPair)≤
      volume.real (closedBall c R)*(8*(∫ z in closedBall c R,G z)) := by
  let B:=closedBall c R
  let I:=Icc (0:ℝ) 1
  let K:=volume.real B*(8*(∫ z in B,G z))
  have hB:=isCompact_closedBall c R
  have hF : Continuous (fun p : (E×E)×ℝ=>G (poincareSegment p.1.1 p.1.2 p.2)) :=
    hG.comp segment_continuous
  have hi : Integrable (fun p : (E×E)×ℝ=>G (poincareSegment p.1.1 p.1.2 p.2))
      ((volPair.restrict (B×ˢB)).prod ((volume : Measure ℝ).restrict I)) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact ((hB.prod hB).prod isCompact_Icc)
  have hswap := integral_integral_swap
    (f := fun (p : E×E) (t : ℝ)=>G (poincareSegment p.1 p.2 t)) hi
  change (∫ p in B×ˢB,(∫ t in I,G (poincareSegment p.1 p.2 t)) ∂volPair)=
    ∫ t in I,(∫ p in B×ˢB,G (poincareSegment p.1 p.2 t) ∂volPair) at hswap
  rw [hswap]
  have hc : Continuous (fun t=>∫ p in B×ˢB,G (poincareSegment p.1 p.2 t) ∂volPair) :=
    continuous_parametric_integral_of_continuous
      (f:=fun (t : ℝ) (p : E×E)=>G (poincareSegment p.1 p.2 t))
      (hF.comp continuous_swap) (hB.prod hB)
  have hh : (∫ t in I,∫ p in B×ˢB,G (poincareSegment p.1 p.2 t) ∂volPair)≤
      ∫ _t in I,K := by
    apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro t ht
    exact pair_gradient_integral_le G hG hG0 c hR ht
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by norm_num),sub_zero,one_mul] at hh
  exact hh

private theorem closedBall_poincare_global (w : E→ℝ) (hw : ContDiff ℝ ∞ w)
    (c : E) {R : ℝ} (hR : 0<R) :
    let B:=closedBall c R
    let m:=(∫ z in B,w z)/volume.real B
    IntegrableOn (fun z=>(w z-m)^2) B ∧
      (∫ z in B,(w z-m)^2)≤32*R^2*(∫ z in B,gradSq w z) := by
  let B:=closedBall c R
  let V:=volume.real B
  let m:=(∫ z in B,w z)/V
  let mu:=volE.restrict B
  let _ : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr (isCompact_closedBall c R).measure_ne_top
  have hB:=isCompact_closedBall c R
  have hV : 0<V := by
    rw [show V=volume.real B from rfl, ←measureReal_congr (ball_ae_eq_closedBall_of_pos c hR)]
    exact ENNReal.toReal_pos (measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
  have hmu : mu.real univ=V := measureReal_restrict_apply_univ B
  have hI : IntegrableOn w B volume := hw.continuous.continuousOn.integrableOn_compact hB
  have hW : Continuous (fun z=>(w z-m)^2) := (hw.continuous.sub continuous_const).pow 2
  have hiW : IntegrableOn (fun z=>(w z-m)^2) B volume :=
    hW.continuousOn.integrableOn_compact hB
  refine ⟨hiW,?_⟩
  let P := fun p : E×E=>(w p.2-w p.1)^2
  have hP : Continuous P := ((hw.continuous.comp continuous_snd).sub
    (hw.continuous.comp continuous_fst)).pow 2
  have hiP : IntegrableOn P (B×ˢB) volPair := hP.continuousOn.integrableOn_compact (hB.prod hB)
  have hp (x:E) : V*(w x-m)^2≤∫ y in B,P (x,y) := by
    have hf : Continuous (fun y=>w y-w x) := hw.continuous.sub continuous_const
    have h1 : Integrable (fun y=>w y-w x) mu := hf.continuousOn.integrableOn_compact hB
    have h2 : Integrable (fun y=>(w y-w x)^2) mu := (hf.pow 2).continuousOn.integrableOn_compact hB
    have H:=sq_integral_le_mass_mul_integral_sq mu (fun y=>w y-w x) h1 h2
    rw [hmu] at H
    have he : (∫ y in B,w y-w x)=V*(m-w x) := by
      rw [integral_sub hI (integrableOn_const hB.measure_ne_top),setIntegral_const,smul_eq_mul]
      change (∫ y in B,w y)-V*w x=V*((∫ y in B,w y)/V-w x)
      field_simp [hV.ne']
    change (∫ y in B,w y-w x)^2≤V*(∫ y in B,P (x,y)) at H
    rw [he] at H
    apply (le_of_mul_le_mul_left ?_ hV)
    calc V*(V*(w x-m)^2)=(V*(m-w x))^2:=by ring
         _≤_:=H
  have hJ : Continuous (fun x=>∫ y in B,P (x,y)) :=
    continuous_parametric_integral_of_continuous hP hB
  have hmean : (∫ x in B,V*(w x-m)^2)≤∫ x in B,∫ y in B,P (x,y) :=
    setIntegral_mono_on ((continuous_const.mul hW).continuousOn.integrableOn_compact hB)
      (hJ.continuousOn.integrableOn_compact hB) measurableSet_closedBall (fun x _=>hp x)
  rw [integral_const_mul,←setIntegral_prod P hiP] at hmean
  let G:=gradSq w
  have hG : Continuous G := (gradSq_smooth hw).continuous
  have hG0 : ∀z,0≤G z := fun z=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  let F:=fun p : E×E=>∫ t in Icc (0:ℝ) 1,G (poincareSegment p.1 p.2 t)
  have hF : Continuous F :=
    continuous_parametric_integral_of_continuous
      (f:=fun (p : E×E) (t : ℝ)=>G (poincareSegment p.1 p.2 t))
      (hG.comp segment_continuous) isCompact_Icc
  have hpt : ∀ p∈B×ˢB,P p≤(2*R)^2*F p := by
    intro p hp
    have hnorm : ‖p.2-p.1‖≤2*R := by
      rw [←dist_eq_norm]
      have h1 : dist p.1 c≤R:=hp.1
      have h2 : dist p.2 c≤R:=hp.2
      linarith [dist_triangle p.2 c p.1,dist_comm c p.1]
    have hsq:=poincare_segment_difference_sq w hw p.1 p.2
    exact hsq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (integral_nonneg fun _=>hG0 _))
  have hpair := setIntegral_mono_on hiP
    ((continuous_const.mul hF).continuousOn.integrableOn_compact (hB.prod hB))
    (measurableSet_closedBall.prod measurableSet_closedBall) hpt
  change (∫ p in B×ˢB,P p ∂volPair)≤∫ p in B×ˢB,(2*R)^2*F p ∂volPair at hpair
  rw [integral_const_mul] at hpair
  have hseg:=integrated_segment_le G hG hG0 c hR
  have hbound := hmean.trans (hpair.trans (mul_le_mul_of_nonneg_left hseg (sq_nonneg _)))
  apply (le_of_mul_le_mul_left ?_ hV)
  calc V*(∫ z in B,(w z-m)^2)≤(2*R)^2*(V*(8*(∫ z in B,G z))) := hbound
       _=V*(32*R^2*(∫ z in B,gradSq w z)):=by ring

/-- Mean-subtracted local Poincaré on a genuine three-dimensional ball.
The constant depends only on its fixed radius. Smoothness is required
on the larger open ball, not on an artificially global extension. -/
theorem ball_mean_poincare {R : ℝ} (hR : 0<R) :
    ∃ C≥0,∀ (c : E) (w : E→ℝ), ContDiffOn ℝ ∞ w (ball c (2*R)) →
      let B:=ball c R
      let m:=(∫ z in B,w z)/volume.real B
      IntegrableOn (fun z=>(w z-m)^2) B ∧
        (∫ z in B,(w z-m)^2)≤C*(∫ z in B,gradSq w z) := by
  refine ⟨32*R^2,by positivity,?_⟩
  intro c w hw
  let B:=ball c R
  let K:=closedBall c R
  have hKU : K⊆ball c (2*R) := closedBall_subset_ball (by linarith)
  obtain ⟨v,hv,_,he⟩:=exists_compact_smooth_extension (isCompact_closedBall c R)
    isOpen_ball hKU (fun z hz=>hw.contDiffAt (isOpen_ball.mem_nhds hz))
  have hew : EqOn v w K := fun z hz=>(he z hz).self_of_nhds
  have hg : EqOn (gradSq v) (gradSq w) K := by
    intro z hz
    unfold gradSq partialDeriv
    rw [(he z hz).fderiv_eq]
  have hvol : volume.real B=volume.real K :=
    measureReal_congr (ball_ae_eq_closedBall_of_pos c hR)
  have hmeas : volE.restrict B=volE.restrict K :=
    Measure.restrict_congr_set (ball_ae_eq_closedBall_of_pos c hR)
  have hvw : (∫ z in K,v z)=∫ z in B,w z := by
    rw [←hmeas]
    exact setIntegral_congr_fun measurableSet_ball (hew.mono ball_subset_closedBall)
  have hgv : (∫ z in K,gradSq v z)=∫ z in B,gradSq w z := by
    rw [←hmeas]
    exact setIntegral_congr_fun measurableSet_ball (hg.mono ball_subset_closedBall)
  have H:=closedBall_poincare_global v hv c hR
  change IntegrableOn (fun z=>(v z-(∫ y in K,v y)/volume.real K)^2) K ∧
    (∫ z in K,(v z-(∫ y in K,v y)/volume.real K)^2)≤
      32*R^2*(∫ z in K,gradSq v z) at H
  rw [hvw,←hvol,hgv] at H
  let m:=(∫ z in B,w z)/volume.real B
  have hInt : IntegrableOn (fun z=>(v z-m)^2) B:=H.1.mono_set ball_subset_closedBall
  have he2 : EqOn (fun z=>(v z-m)^2) (fun z=>(w z-m)^2) B :=
    fun z hz=>by
      change (v z-m)^2=(w z-m)^2
      rw [hew (ball_subset_closedBall hz)]
  refine ⟨hInt.congr_fun he2 measurableSet_ball,?_⟩
  calc (∫ z in B,(w z-m)^2)=(∫ z in B,(v z-m)^2) :=
        (setIntegral_congr_fun measurableSet_ball he2).symm
       _=(∫ z in K,(v z-m)^2):=setIntegral_congr_set (ball_ae_eq_closedBall_of_pos c hR)
       _≤_:=H.2

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

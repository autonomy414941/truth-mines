/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskMorreyFive
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import Mathlib.Tactic

/-! Genuine signed meridian reflection of a fifth-gradient moment.
Only true local positivity is needed to differentiate log(q):
the reflected profile is not required positive anywhere outside
the admitted ball. Reflection measures and the smaller Morrey ball
are the actual Euclidean ones. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def signedMeridianHalf (c R:ℝ):Set E₂:=
  closedBall (microscopicEuclidean (0,c)) R∩{z|0≤z 0}

def signedMeridianQuarter (R:ℝ):Set E₂:=
  closedBall (0:E₂) R∩{z|0≤z 0∧0≤z 1}

private def meridianUpper (R:ℝ):Set E₂:=
  closedBall (0:E₂) R∩{z|0≤z 1}

private theorem signedMeridianHalf_measurable (c R:ℝ):MeasurableSet (signedMeridianHalf c R):=
  measurableSet_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet
private theorem signedMeridianQuarter_measurable (R:ℝ):MeasurableSet (signedMeridianQuarter R):=
  measurableSet_closedBall.inter (((isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).inter
    (isClosed_le continuous_const (EuclideanSpace.proj (1:Fin 2)).continuous)).measurableSet)
private theorem meridianUpper_measurable (R:ℝ):MeasurableSet (meridianUpper R):=
  measurableSet_closedBall.inter (isClosed_le continuous_const (EuclideanSpace.proj (1:Fin 2)).continuous).measurableSet

def normalReflect : E₂≃ᵐ E₂:=horizonAffineEquiv 0 0 true

private theorem normalReflect_coords (z:E₂):
    normalReflect z 0= -z 0∧normalReflect z 1=z 1:=by
  change horizonAffine 0 0 true z 0= -z 0∧horizonAffine 0 0 true z 1=z 1
  simpa using horizonAffine_coords 0 0 true z

private theorem normalReflect_dist (c:ℝ)(z:E₂):
    dist (normalReflect z) (microscopicEuclidean (0,c))=dist z (microscopicEuclidean (0,c)):=by
  have H:=normalReflect_coords z
  rw [dist_eq_norm,dist_eq_norm]
  have h:‖normalReflect z-microscopicEuclidean (0,c)‖^2=‖z-microscopicEuclidean (0,c)‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [H.1,H.2,microscopicEuclidean,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (normalReflect z-microscopicEuclidean (0,c)),norm_nonneg (z-microscopicEuclidean (0,c))]

private theorem normalReflect_norm (z:E₂):‖normalReflect z‖=‖z‖:=by
  have H:=normalReflect_dist 0 z
  have h0:microscopicEuclidean (0,0)=0:=by ext i;fin_cases i <;> rfl
  rwa [h0,dist_zero_right,dist_zero_right] at H

private theorem angularReflect_norm_zero (z:E₂):‖angularReflect 0 z‖=‖z‖:=by
  have H:=angularReflect_coords 0 z
  have h:‖angularReflect 0 z‖^2=‖z‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [H.1,H.2,Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (angularReflect 0 z),norm_nonneg z]

private theorem normalReflect_half_cover (c R:ℝ):
    signedMeridianHalf c R∪normalReflect⁻¹' signedMeridianHalf c R=
      closedBall (microscopicEuclidean (0,c)) R:=by
  ext z
  have hz:=normalReflect_coords z
  simp only [signedMeridianHalf,mem_union,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_closedBall,
    normalReflect_dist,hz.1,neg_nonneg]
  constructor
  · rintro (H|H);exact H.1;exact H.1
  · intro H
    rcases le_total 0 (z 0) with h|h
    · exact Or.inl ⟨H,h⟩
    · exact Or.inr ⟨H,h⟩

private theorem normalReflect_quarter_cover (R:ℝ):
    signedMeridianQuarter R∪normalReflect⁻¹' signedMeridianQuarter R=meridianUpper R:=by
  ext z
  have hz:=normalReflect_coords z
  simp only [signedMeridianQuarter,meridianUpper,mem_union,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_closedBall,
    dist_zero_right,normalReflect_norm,hz.1,hz.2,neg_nonneg]
  constructor
  · rintro (H|H);exact ⟨H.1,H.2.2⟩;exact ⟨H.1,H.2.2⟩
  · intro H
    rcases le_total 0 (z 0) with h|h
    · exact Or.inl ⟨H.1,h,H.2⟩
    · exact Or.inr ⟨H.1,h,H.2⟩

private theorem angularReflect_upper_cover (R:ℝ):
    meridianUpper R∪(angularReflect 0)⁻¹' meridianUpper R=closedBall (0:E₂) R:=by
  ext z
  have hz:(angularReflect 0 z) 1= -z 1:=by rw [(angularReflect_coords 0 z).2];ring
  simp only [meridianUpper,mem_union,mem_inter_iff,mem_preimage,mem_ofPred_eq,mem_closedBall,
    dist_zero_right,angularReflect_norm_zero,hz,neg_nonneg]
  constructor
  · rintro (H|H);exact H.1;exact H.1
  · intro H
    rcases le_total 0 (z 1) with h|h
    · exact Or.inl ⟨H,h⟩
    · exact Or.inr ⟨H,h⟩

private theorem normalReflect_fderiv_norm {f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (normalReflect z))(he:f∘normalReflect=f):
    ‖fderiv ℝ f z‖=‖fderiv ℝ f (normalReflect z)‖:=by
  have H:=horizonAffine_gradSq 0 0 true (f:=f) (z:=z) hf
  change gradSq (f∘normalReflect) z=gradSq f (normalReflect z) at H
  rw [he,←LocalDisk.gradientMagnitude_sq_eq_gradSq,←LocalDisk.gradientMagnitude_sq_eq_gradSq] at H
  change ‖fderiv ℝ f z‖^2=‖fderiv ℝ f (normalReflect z)‖^2 at H
  nlinarith [norm_nonneg (fderiv ℝ f z),norm_nonneg (fderiv ℝ f (normalReflect z))]

private theorem angularReflect_fderiv_norm_zero {f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (angularReflect 0 z))(he:f∘angularReflect 0=f):
    ‖fderiv ℝ f z‖=‖fderiv ℝ f (angularReflect 0 z)‖:=by
  have H:polarAffine 0 0 true=fun z=>angularReflect 0 z:=by
    funext w
    have hp:=polarAffine_coords 0 0 true w
    have hr:=angularReflect_coords 0 w
    ext i
    fin_cases i <;> simp_all
  have J:=polarAffine_fderiv_norm 0 0 true (f:=f) (z:=z) (by rw [H];exact hf)
  rw [H,show f∘(fun z=>angularReflect 0 z)=f from he] at J
  exact J

private theorem reflection_moment_bound (e:E₂≃ᵐ E₂)
    (hmp:MeasurePreserving e volume volume)
    {D P:Set E₂}{F:E₂→ℝ}(hP:MeasurableSet P)(hcover:P∪e⁻¹'P=D)
    (hI:IntegrableOn F D)(hF:∀z,0≤F z)
    (hEq:∀z∈e⁻¹'P,F (e z)=F z):
    (∫z in D,F z)≤2*∫z in P,F z:=by
  have hpre:MeasurableSet (e⁻¹'P):=e.measurable hP
  have hPsub:P⊆D:=by rw [←hcover];exact subset_union_left
  have hNsub:e⁻¹'P⊆D:=by rw [←hcover];exact subset_union_right
  have H:=hmp.setIntegral_preimage_emb e.measurableEmbedding F P
  have Eq:(∫z in e⁻¹'P,F z)=∫z in P,F z:=by
    rw [←H]
    apply setIntegral_congr_fun hpre
    intro z hz
    exact (hEq z hz).symm
  obtain ⟨_,J⟩:=nonneg_integral_union_bound hP hpre (hI.mono_set hPsub) (hI.mono_set hNsub) hF
  rw [hcover,Eq] at J
  linarith only [J]

theorem signedMeridianHalf_logMorrey_uniform_center {R N:ℝ}(hR:0<R)(hN:0≤N):
    ∃C:ℝ≥0,∀(c:ℝ)(q:E₂→ℝ),ContDiff ℝ ∞ q→(∀z,q (normalReflect z)=q z)→
      (∀z∈signedMeridianHalf c R,0<q z)→
      (∫z in signedMeridianHalf c (R/2),‖fderiv ℝ (fun w=>Real.log (q w)) z‖^(5:ℝ))≤N→
      HolderOnWith C (3/5:ℝ≥0) (fun w=>Real.log (q w)) (closedBall (microscopicEuclidean (0,c)) (R/16)):=by
  obtain ⟨C,HC⟩:=LocalDisk.disk_morrey_five_local_uniform_center (R:=R/4) (M:=2*N) (by positivity) (by positivity)
  refine ⟨C,?_⟩
  intro c q qs qe hpos hM
  let p:=microscopicEuclidean (0,c)
  let f:=fun z=>Real.log (q z)
  let F:=fun z=>‖fderiv ℝ f z‖^(5:ℝ)
  have hp:∀z∈closedBall p R,0<q z:=by
    intro z hz
    have hp':z∈signedMeridianHalf c R∪normalReflect⁻¹' signedMeridianHalf c R:=by
      rw [normalReflect_half_cover];exact hz
    rcases hp' with h|h
    · exact hpos z h
    · rw [←qe z];exact hpos _ h
  have fs:ContDiffOn ℝ ∞ f (ball p R):=qs.contDiffOn.log (fun z hz=>(hp z (ball_subset_closedBall hz)).ne')
  have F0(z:E₂):0≤F z:=Real.rpow_nonneg (norm_nonneg _) _
  have FI:IntegrableOn F (closedBall p (R/2)):=
    (((fs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm.rpow_const
      (fun _ _=>Or.inr (by norm_num : (0:ℝ)≤5))).mono
      (closedBall_subset_ball (by linarith))).integrableOn_compact (isCompact_closedBall _ _)
  have fe:f∘normalReflect=f:=funext (fun z=>congrArg Real.log (qe z))
  have FM:(∫z in closedBall p (R/2),F z)≤2*N:=by
    refine (reflection_moment_bound normalReflect (horizonAffine_preserving 0 0 true)
      (signedMeridianHalf_measurable c (R/2)) (normalReflect_half_cover c (R/2)) FI F0 ?_).trans
        (mul_le_mul_of_nonneg_left hM (by norm_num))
    intro z hz
    have hr:normalReflect z∈closedBall p (R/2):=hz.1
    have hd:normalReflect z∈ball p R:=closedBall_subset_ball (by linarith) hr
    unfold F
    rw [normalReflect_fderiv_norm (fs.differentiableOn (by simp) _ hd |>.differentiableAt (isOpen_ball.mem_nhds hd)) fe]
  have E:2*(R/4)=R/2:=by ring
  have H:=HC p f (fs.mono (ball_subset_ball (by linarith))) (FI.mono_set (by rw [E];exact ball_subset_closedBall)) (by
    rw [E]
    exact (setIntegral_mono_set FI (Eventually.of_forall F0) ball_subset_closedBall.eventuallySubset).trans FM)
  rw [show R/4/4=R/16 by ring] at H
  exact H

theorem signedMeridianHalf_logMorrey {R N:ℝ}(hR:0<R)(hN:0≤N)(c:ℝ):
    ∃C:ℝ≥0,∀q:E₂→ℝ,ContDiff ℝ ∞ q→(∀z,q (normalReflect z)=q z)→
      (∀z∈signedMeridianHalf c R,0<q z)→
      (∫z in signedMeridianHalf c (R/2),‖fderiv ℝ (fun w=>Real.log (q w)) z‖^(5:ℝ))≤N→
      HolderOnWith C (3/5:ℝ≥0) (fun w=>Real.log (q w)) (closedBall (microscopicEuclidean (0,c)) (R/16)):=by
  obtain ⟨C,H⟩:=signedMeridianHalf_logMorrey_uniform_center hR hN
  exact ⟨C,H c⟩

theorem signedMeridianQuarter_logMorrey {R N:ℝ}(hR:0<R)(hN:0≤N):
    ∃C:ℝ≥0,∀q:E₂→ℝ,ContDiff ℝ ∞ q→(∀z,q (normalReflect z)=q z)→
      (∀z,q (angularReflect 0 z)=q z)→
      (∀z∈signedMeridianQuarter R,0<q z)→
      (∫z in signedMeridianQuarter (R/2),‖fderiv ℝ (fun w=>Real.log (q w)) z‖^(5:ℝ))≤N→
      HolderOnWith C (3/5:ℝ≥0) (fun w=>Real.log (q w)) (closedBall (0:E₂) (R/16)):=by
  obtain ⟨C,HC⟩:=LocalDisk.disk_morrey_five_local (R:=R/4) (M:=4*N) (by positivity) (by positivity) (0:E₂)
  refine ⟨C,?_⟩
  intro q qs qe₀ qe₁ hpos hM
  let f:=fun z=>Real.log (q z)
  let F:=fun z=>‖fderiv ℝ f z‖^(5:ℝ)
  have hpU:∀z∈meridianUpper R,0<q z:=by
    intro z hz
    have h:z∈signedMeridianQuarter R∪normalReflect⁻¹' signedMeridianQuarter R:=by
      rw [normalReflect_quarter_cover];exact hz
    rcases h with h|h
    · exact hpos z h
    · rw [←qe₀ z];exact hpos _ h
  have hp:∀z∈closedBall (0:E₂) R,0<q z:=by
    intro z hz
    have h:z∈meridianUpper R∪(angularReflect 0)⁻¹' meridianUpper R:=by
      rw [angularReflect_upper_cover];exact hz
    rcases h with h|h
    · exact hpU z h
    · rw [←qe₁ z];exact hpU _ h
  have fs:ContDiffOn ℝ ∞ f (ball (0:E₂) R):=qs.contDiffOn.log (fun z hz=>(hp z (ball_subset_closedBall hz)).ne')
  have F0(z:E₂):0≤F z:=Real.rpow_nonneg (norm_nonneg _) _
  have FI:IntegrableOn F (closedBall (0:E₂) (R/2)):=
    (((fs.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).norm.rpow_const
      (fun _ _=>Or.inr (by norm_num : (0:ℝ)≤5))).mono
      (closedBall_subset_ball (by linarith))).integrableOn_compact (isCompact_closedBall _ _)
  have fe₀:f∘normalReflect=f:=funext (fun z=>congrArg Real.log (qe₀ z))
  have fe₁:f∘angularReflect 0=f:=funext (fun z=>congrArg Real.log (qe₁ z))
  have FMU:(∫z in meridianUpper (R/2),F z)≤2*N:=by
    refine (reflection_moment_bound normalReflect (horizonAffine_preserving 0 0 true)
      (signedMeridianQuarter_measurable (R/2)) (normalReflect_quarter_cover (R/2))
      (FI.mono_set inter_subset_left) F0 ?_).trans (mul_le_mul_of_nonneg_left hM (by norm_num))
    intro z hz
    have hr:normalReflect z∈closedBall (0:E₂) (R/2):=hz.1
    have hd:normalReflect z∈ball (0:E₂) R:=closedBall_subset_ball (by linarith) hr
    unfold F
    rw [normalReflect_fderiv_norm (fs.differentiableOn (by simp) _ hd |>.differentiableAt (isOpen_ball.mem_nhds hd)) fe₀]
  have FM:(∫z in closedBall (0:E₂) (R/2),F z)≤4*N:=by
    refine (reflection_moment_bound (angularReflect 0) (angularReflect_preserving 0)
      (meridianUpper_measurable (R/2)) (angularReflect_upper_cover (R/2)) FI F0 ?_).trans ?_
    · intro z hz
      have hr:angularReflect 0 z∈closedBall (0:E₂) (R/2):=hz.1
      have hd:angularReflect 0 z∈ball (0:E₂) R:=closedBall_subset_ball (by linarith) hr
      unfold F
      rw [angularReflect_fderiv_norm_zero (fs.differentiableOn (by simp) _ hd |>.differentiableAt (isOpen_ball.mem_nhds hd)) fe₁]
    · linarith only [FMU]
  have E:2*(R/4)=R/2:=by ring
  have H:=HC f (fs.mono (ball_subset_ball (by linarith))) (FI.mono_set (by rw [E];exact ball_subset_closedBall)) (by
    rw [E]
    exact (setIntegral_mono_set FI (Eventually.of_forall F0) ball_subset_closedBall.eventuallySubset).trans FM)
  rw [show R/4/4=R/16 by ring] at H
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end

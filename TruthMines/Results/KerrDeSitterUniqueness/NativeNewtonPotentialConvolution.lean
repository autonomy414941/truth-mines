/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonPotentialCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonFundamentalIdentity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanWeyl
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! # Actual Newton convolution differentiation and weak testing

At a fixed positive puncture scale, dominated Fréchet differentiation
gives the literal gradient convolution. Separately, absolute joint
integrability of the Newton kernel against compact tests justifies
Fubini and the already verified fundamental-solution identity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

variable {n:ℕ}

theorem cutGamma_convolution (hn:3≤n){ε:ℝ}(hε:0<ε){f:E n→ℝ}(hf:Integrable f):
    let u:=euclideanConvolution f (cutGamma ε)
    let v:=euclideanConvolution f (fderiv ℝ (cutGamma ε))
    (∀x,Integrable (fun y=>f y • cutGamma ε (x-y)))∧
    (∀x,Integrable (fun y=>f y • fderiv ℝ (cutGamma ε) (x-y)))∧
    (∀x,HasFDerivAt u (v x) x)∧Continuous v:=by
  obtain ⟨M,hM,hbd⟩:=cutGamma_bounded hn hε
  have hs:ContDiff ℝ ∞ (cutGamma (n:=n) ε):=cutGamma_smooth hε
  have hd:Continuous (fderiv ℝ (cutGamma (n:=n) ε)):=hs.continuous_fderiv (by simp)
  have hmeas(x:E n):AEStronglyMeasurable (fun y=>f y • cutGamma ε (x-y)) volume:=
    hf.aestronglyMeasurable.smul ((hs.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hDmeas(x:E n):AEStronglyMeasurable (fun y=>f y • fderiv ℝ (cutGamma ε) (x-y)) volume:=
    hf.aestronglyMeasurable.smul ((hd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  have hbound:Integrable (fun y:E n=>M*‖f y‖):=hf.norm.const_mul M
  have hI(x:E n):Integrable (fun y=>f y • cutGamma ε (x-y)):=by
    apply hbound.mono' (hmeas x)
    filter_upwards with y
    rw [norm_smul,mul_comm M,Real.norm_eq_abs (cutGamma ε (x-y))]
    exact mul_le_mul_of_nonneg_left (hbd (x-y)).1 (norm_nonneg _)
  have hDI(x:E n):Integrable (fun y=>f y • fderiv ℝ (cutGamma ε) (x-y)):=by
    apply hbound.mono' (hDmeas x)
    filter_upwards with y
    rw [norm_smul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd (x-y)).2 (norm_nonneg _)
  have hF(x y:E n):HasFDerivAt (fun z=>f y • cutGamma ε (z-y))
      (f y • fderiv ℝ (cutGamma ε) (x-y)) x:=by
    have H:=((hs.differentiable (by simp) (x-y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const y)).const_smul (f y)
    change HasFDerivAt (fun z=>f y • cutGamma ε (z-y))
      (f y • ((fderiv ℝ (cutGamma ε) (x-y)).comp (ContinuousLinearMap.id ℝ (E n)))) x at H
    simpa only [ContinuousLinearMap.comp_id] using H
  refine ⟨hI,hDI,?_,?_⟩
  · intro x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s:=univ) (univ_mem)
      (Eventually.of_forall hmeas) (hI x) (hDmeas x)
      (Eventually.of_forall fun y z _=>by
        rw [norm_smul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hbd (z-y)).2 (norm_nonneg _))
      hbound (Eventually.of_forall fun y z _=>hF z y)
  · exact continuous_of_dominated hDmeas
      (fun x=>Eventually.of_forall fun y=>by
        rw [norm_smul,mul_comm M]
        exact mul_le_mul_of_nonneg_left (hbd (x-y)).2 (norm_nonneg _))
      hbound (Eventually.of_forall fun y=>(hd.comp (continuous_id.sub continuous_const)).const_smul (f y))

/-- Ordinary compact-test Fubini gives the actual distributional
Poisson identity for Newton convolution; no smoothness of f is needed.
The subsequent C¹ theorem has the separate, stronger Lp hypothesis. -/
theorem gamma_convolution_weak (hn:3≤n){f:E n→ℝ}(hf:Integrable f)(φ:E n→ℝ)
    (hφ:ContDiff ℝ ∞ φ)(hφc:HasCompactSupport φ):
    Integrable (fun x=>euclideanConvolution f (gamma n) x*Δ φ x)∧
      (∫x,euclideanConvolution f (gamma n) x*Δ φ x)=∫x,f x*φ x:=by
  have hT:IsSmoothTestOn (univ:Set (E n)) φ:=⟨hφ,hφc,subset_univ _⟩
  have hL:=euclidean_laplacian_test hT
  have hLc:Continuous (Δ φ):=hL.1.continuous
  have hLi:Integrable (Δ φ):=hLc.integrable_of_hasCompactSupport hL.2.1
  obtain ⟨M,hM⟩:=hL.2.1.isCompact.exists_bound_of_continuousOn hLc.continuousOn
  have hb(x:E n):|Δ φ x|≤max M 0:=by
    by_cases hx:x∈tsupport (Δ φ)
    · exact (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]
      exact le_max_right _ _
  let k: E n→ℝ := (ball (0:E n) 1).indicator (fun x=>|gamma n x|)
  let A:=valueConstant n
  have hA:0≤A:=abs_nonneg _
  have hk:Integrable k:=
    (integrable_indicator_iff measurableSet_ball).mpr
      (((gamma_locallyIntegrable hn).integrableOn_isCompact (isCompact_closedBall _ 1)).mono_set ball_subset_closedBall).abs
  have hk0(x:E n):0≤k x:=by
    unfold k
    by_cases hx:x∈ball (0:E n) 1 <;> simp [hx,abs_nonneg]
  have hkbd(x:E n):|gamma n x|≤k x+A:=by
    by_cases hx:x∈ball (0:E n) 1
    · rw [show k x=|gamma n x| from indicator_of_mem hx _]
      linarith
    · rw [show k x=0 from indicator_of_notMem hx _,zero_add,gamma_abs]
      have hR:1≤‖x‖:=le_of_not_gt (fun h=>hx (mem_ball_zero_iff.mpr h))
      have hN:(3:ℝ)≤n:=by exact_mod_cast hn
      have H:‖x‖^((2:ℝ)-n)≤1:=by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hR (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H hA
  have hgm:Measurable (gamma n):=by unfold gamma;fun_prop
  have hsI(y:E n):Integrable (fun x=>k (x-y)):=by
    have hmp:MeasurePreserving (fun x:E n=>x+(-y)) volume volume:=
      measurePreserving_add_right (volume:Measure (E n)) (-y)
    have H:Integrable (fun x=>k (x+(-y))):=(hmp.integrable_comp_emb (Homeomorph.addRight (-y)).measurableEmbedding).mpr hk
    simpa only [sub_eq_add_neg] using H
  have hsE(y:E n):(∫x,k (x-y))=∫x,k x:=by
    have H:=(measurePreserving_add_right (volume:Measure (E n)) (-y)).integral_comp
      (Homeomorph.addRight (-y)).measurableEmbedding k
    simpa only [Function.comp_apply,sub_eq_add_neg] using H
  let D:=max M 0*(∫x,k x)+A*(∫x,|Δ φ x|)
  have hDom(y x:E n):|gamma n (x-y)*Δ φ x|≤max M 0*k (x-y)+A*|Δ φ x|:=by
    rw [abs_mul]
    calc
      _≤(k (x-y)+A)*|Δ φ x|:=mul_le_mul_of_nonneg_right (hkbd _) (abs_nonneg _)
      _=k (x-y)*|Δ φ x|+A*|Δ φ x|:=by ring
      _≤_:=by
        rw [mul_comm (k (x-y))]
        gcongr <;> first | exact hk0 _ | exact hb x
  have hSlice(y:E n):Integrable (fun x=>gamma n (x-y)*Δ φ x):=by
    have hi:=((hsI y).const_mul (max M 0)).add (hLi.abs.const_mul A)
    exact hi.mono' (((hgm.comp (measurable_id.sub measurable_const)).mul hLc.measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x=>by
        change ‖gamma n (x-y)*Δ φ x‖≤max M 0*k (x-y)+A*|Δ φ x|
        simpa only [Real.norm_eq_abs] using hDom y x)
  have hMass(y:E n):(∫x,|gamma n (x-y)*Δ φ x|)≤D:=by
    have H:=integral_mono (hSlice y).abs (((hsI y).const_mul (max M 0)).add (hLi.abs.const_mul A)) (hDom y)
    change (∫x,|gamma n (x-y)*Δ φ x|)≤∫x,max M 0*k (x-y)+A*|Δ φ x| at H
    rw [integral_add ((hsI y).const_mul (max M 0)) (hLi.abs.const_mul A),integral_const_mul,hsE,integral_const_mul] at H
    exact H
  let J:=fun p:E n×E n=>f p.1*(gamma n (p.2-p.1)*Δ φ p.2)
  have hJm:AEStronglyMeasurable J ((volume:Measure (E n)).prod volume):=
    hf.aestronglyMeasurable.comp_fst.mul
      (((hgm.comp (measurable_snd.sub measurable_fst)).mul (hLc.measurable.comp measurable_snd)).aestronglyMeasurable)
  have hJI:Integrable J ((volume:Measure (E n)).prod volume):=by
    apply (integrable_prod_iff hJm).2
    refine ⟨Eventually.of_forall fun y=>(hSlice y).const_mul (f y),?_⟩
    apply (hf.norm.const_mul D).mono' hJm.norm.integral_prod_right'
    filter_upwards with y
    have h0:0≤∫x,‖J (y,x)‖:=integral_nonneg fun x=>norm_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg h0]
    change (∫x,‖f y*(gamma n (x-y)*Δ φ x)‖)≤D*‖f y‖
    simp only [norm_mul,Real.norm_eq_abs,integral_const_mul]
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (by simpa only [abs_mul] using hMass y) (abs_nonneg _)
  have hJx:(fun x=>∫y,J (y,x))=fun x=>euclideanConvolution f (gamma n) x*Δ φ x:=by
    funext x
    unfold euclideanConvolution
    rw [←integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    simp only [J,smul_eq_mul]
    ring
  have hJy:(fun y=>∫x,J (y,x))=fun y=>f y*φ y:=by
    funext y
    change (∫x,f y*(gamma n (x-y)*Δ φ x))=f y*φ y
    rw [integral_const_mul,(gamma_distribution_identity_at hn y φ hφ hφc).2]
  refine ⟨hJx ▸ hJI.integral_prod_right,?_⟩
  rw [←hJx,←hJy,integral_integral_swap (f:=fun y x=>J (y,x)) hJI]

end TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
end

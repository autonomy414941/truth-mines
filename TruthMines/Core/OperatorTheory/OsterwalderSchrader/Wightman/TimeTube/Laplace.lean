module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.FourierTransport
public import Mathlib.Analysis.Distribution.TemperedDistribution

/-!
# Fourier--Laplace identification and strict negative spectrum

The exact ray transport is passed to the whole joint cutoff limit.
An offset ray in a nonnegative direction annihilates every compact
frequency packet whose corresponding energy is strictly negative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume:Measure V).IsAddHaarMeasure]

private theorem zero_ray_eq {k : ℕ} (v : Fin k→ℝ) (t : ℝ) :
    rayCutoff 0 v (t:ℂ) = realVectorCutoff (fun i => t*v i) := by
  funext i
  simp [rayCutoff,realVectorCutoff]

private theorem positive_ray_tendsto {k : ℕ} (v : Fin k→ℝ) (hv : ∀ i,0<v i) :
    Tendsto (fun t : ℝ => fun i => t*v i) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h : Continuous (fun t : ℝ => fun i => t*v i) :=
      continuous_pi fun _ => continuous_id.mul continuous_const
    have e : (fun i : Fin k => (0:ℝ)*v i) = (0:Fin k→ℝ) := by funext i; simp
    simpa only [e] using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    exact fun i=>mul_pos ht (hv i)

/-- The joint Fourier--Laplace pairing at an arbitrary strictly
positive cutoff is the corresponding compact exponentially weighted
test of the actual joint tempered boundary. -/
theorem boundary_fourier_laplace {k : ℕ} (K : Regulator k V) (W : 𝓢'(V,ℂ))
    (hW : ∀ f, Tendsto (fun e : Fin k→ℝ => testedPair K f (realVectorCutoff e))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W f)))
    (s : Fin k→ℝ) (hs : ∀ i,0<s i) (g : 𝓢(V,ℂ)) (hg : HasCompactSupport (g:V→ℂ)) :
    testedPair K (𝓕 g) (realVectorCutoff s) =
      W (𝓕 (compactExp g hg (transportMultiplier (K.lift s)) (-1))) := by
  let m := transportMultiplier (K.lift s)
  let q := compactExp g hg m (-1)
  let hq := compactExp_compact g hg m (-1)
  let J (t : ℝ) := testedLinear K (rayCutoff 0 s (t:ℂ))
  let U (t : ℝ) := 𝓕 (compactExp q hq m t)
  let l := 𝓝[>] (0:ℝ)
  have hq0 : U 0 = 𝓕 q := by simp [U]
  have hVec := positive_ray_tendsto s hs
  have hFixed : Tendsto (fun t=>J t (U 0)) l (𝓝 (W (U 0))) := by
    have h := (hW (U 0)).comp hVec
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
    have hp : rayCutoff 0 s (t:ℂ)∈positiveProductTube k := by
      rw [zero_ray_eq]
      exact realVectorCutoff_mem fun i=>mul_pos ht (hs i)
    change testedPair K (U 0) (realVectorCutoff (fun i=>t*s i)) = testedLinear K (rayCutoff 0 s (t:ℂ)) (U 0)
    rw [testedLinear_apply K hp,zero_ray_eq]
  let F : 𝓢(V,ℂ)→L[ℂ]𝓢(V,ℂ) := SchwartzMap.fourierTransformCLM ℂ
  have hU : Tendsto U l (𝓝 (U 0)) := by
    exact (F.continuous.tendsto _).comp ((compactExp_continuousAt q hq m 0).tendsto.mono_left nhdsWithin_le_nhds)
  have hDelta : Tendsto (fun t=>U t-U 0) l (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ=>U 0) l (𝓝 (U 0)) := tendsto_const_nhds
    simpa only [sub_self] using hU.sub hc
  obtain ⟨B,hB,hB0,hBound⟩ := cube_uniform_bound K
  have hSmall : ∀ᶠ t in l, (fun i => t*s i)∈smallCutoffCube k :=
    hVec.eventually (smallCutoff_eventually k)
  have hd : Tendsto (fun t=>J t (U t-U 0)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hBT : Tendsto (fun t=>B (U t-U 0)) l (𝓝 0) := by
      simpa only [hB0,Function.comp_def] using (hB.tendsto (0:𝓢(V,ℂ))).comp hDelta
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hBT
    filter_upwards [hSmall] with t ht
    have hp : rayCutoff 0 s (t:ℂ)∈positiveProductTube k := by
      rw [zero_ray_eq]
      exact realVectorCutoff_mem fun i=>(ht i).1
    change ‖testedLinear K (rayCutoff 0 s (t:ℂ)) (U t-U 0)‖ ≤ _
    rw [testedLinear_apply K hp,zero_ray_eq]
    exact hBound _ _ ht
  have hMov : Tendsto (fun t=>J t (U t)) l (𝓝 (W (U 0))) := by
    have h := hd.add hFixed
    simpa only [map_sub,sub_add_cancel,zero_add] using h
  have hEq : ∀ᶠ t in l, J t (U t)=testedPair K (𝓕 g) (realVectorCutoff s) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht'
    have hp (r : ℝ) (hr : r∈Icc t 1) :
        rayCutoff 0 s (r:ℂ)∈positiveProductTube k := by
      rw [zero_ray_eq]
      exact realVectorCutoff_mem fun i=>mul_pos (ht.trans_le hr.1) (hs i)
    have he := ray_fourier_transport K 0 s q hq ht'.le hp
    have hq1 : compactExp q hq m 1=g := by
      change compactExp (compactExp g hg m (-1)) (compactExp_compact g hg m (-1)) m 1=g
      rw [compactExp_add]
      norm_num
    change testedPair K (U t) (rayCutoff 0 s (t:ℂ)) =
      testedPair K (𝓕 (compactExp q hq m 1)) (rayCutoff 0 s (1:ℂ)) at he
    rw [hq1] at he
    have h1 : rayCutoff 0 s (1:ℂ)=realVectorCutoff s := by funext i; simp [rayCutoff,realVectorCutoff]
    change testedLinear K (rayCutoff 0 s (t:ℂ)) (U t) = _
    rw [testedLinear_apply K (hp t (left_mem_Icc.2 ht'.le))]
    rwa [h1] at he
  have hConst : Tendsto (fun t=>J t (U t)) l
      (𝓝 (testedPair K (𝓕 g) (realVectorCutoff s))) :=
    tendsto_const_nhds.congr' (hEq.mono fun t ht=>ht.symm)
  simpa only [hq0,q,m] using tendsto_nhds_unique hConst hMov

private theorem offset_ray_positive {k : ℕ} {b : Fin k→ℂ} (hb : b∈positiveProductTube k)
    {v : Fin k→ℝ} (hv : ∀ i,0≤v i) {t : ℝ} (ht : 0≤t) :
    rayCutoff b v (t:ℂ)∈positiveProductTube k := by
  intro i
  change 0 < (rayCutoff b v (t:ℂ) i).re
  simp only [rayCutoff,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact add_pos_of_pos_of_nonneg (hb i) (mul_nonneg ht (hv i))

/-- Polynomial growth of the interior regulator and exponential
decay of a transported compact test are incompatible with nonzero
strictly negative spectral pairing. -/
theorem negative_packet_zero_at_cutoff {k : ℕ} (K : Regulator k V) (b : Fin k→ℂ)
    (hb : b∈positiveProductTube k) (v : Fin k→ℝ) (hv : ∀ i,0≤v i)
    (g : 𝓢(V,ℂ)) (hg : HasCompactSupport (g:V→ℂ)) {δ : ℝ} (hδ : 0<δ)
    (hneg : ∀ p∈tsupport (g:V→ℂ), (transportMultiplier (K.lift v) p).re≤-δ) :
    testedPair K (𝓕 g) b=0 := by
  let m := transportMultiplier (K.lift v)
  let p := K.timeOrder
  let P (t : ℝ) := ((t:ℂ)^p) • compactExp g hg m t
  let U (t : ℝ) := 𝓕 (compactExp g hg m t)
  let L (t : ℝ) := testedPair K (U t) (rayCutoff b v (t:ℂ))
  have hconst (t : ℝ) (ht : 0≤t) : L t=testedPair K (𝓕 g) b := by
    have h := ray_fourier_transport K b v g hg ht
      (fun r hr=>offset_ray_positive hb hv hr.1)
    have hz : compactExp g hg m 0=g := compactExp_zero _ _ _
    change testedPair K (𝓕 (compactExp g hg m 0)) (rayCutoff b v (0:ℂ)) = L t at h
    simpa only [hz,rayCutoff_zero] using h.symm
  let C := K.coefficient*(1+‖b‖+‖v‖)^p*(1+∑ i,(b i).re⁻¹)^p
  have hsum0 : 0≤∑ i,(b i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hb i).le
  have hC : 0≤C := by dsimp [C]; positivity [K.coefficient_nonneg]
  obtain ⟨B,hB,hB0,hB'⟩ := weightedSchwartzL1_continuous_bound K.spaceOrder (E:=V)
  have hP : Tendsto P atTop (𝓝 0) := compactExp_pow_atTop_zero g hg m hδ hneg p
  let F : 𝓢(V,ℂ)→L[ℂ]𝓢(V,ℂ) := SchwartzMap.fourierTransformCLM ℂ
  have hF : Tendsto (fun t=>𝓕 (P t)) atTop (𝓝 0) := by
    simpa only [F,ContinuousLinearMap.map_zero,SchwartzMap.fourierTransformCLM_apply,Function.comp_def] using
      (F.continuous.tendsto 0).comp hP
  have hBT : Tendsto (fun t=>C*B (𝓕 (P t))) atTop (𝓝 0) := by
    simpa only [hB0,mul_zero,Function.comp_def] using ((hB.tendsto 0).comp hF).const_mul C
  have hL : Tendsto L atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ?_ hBT
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht0 : 0≤t := zero_le_one.trans ht
    let z := rayCutoff b v (t:ℂ)
    have hz : z∈positiveProductTube k := offset_ray_positive hb hv ht0
    have hnorm : ‖z‖≤‖b‖+t*‖v‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro i
      unfold z rayCutoff
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0]
      exact add_le_add (norm_le_pi_norm b i)
        (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i) ht0)
    have hn : 1+‖z‖≤(1+‖b‖+‖v‖)*t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (norm_nonneg b)]
    have hRe (i : Fin k) : (b i).re≤(z i).re := by
      unfold z rayCutoff
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      linarith [mul_nonneg ht0 (hv i)]
    have hsum : ∑ i,(z i).re⁻¹≤∑ i,(b i).re⁻¹ :=
      Finset.sum_le_sum fun i _=>inv_anti₀ (hb i) (hRe i)
    have hsumz : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
    have hK := K.coefficient_nonneg
    have hCoef : K.coefficient*(1+‖z‖)^p*(1+∑ i,(z i).re⁻¹)^p ≤ C*t^p := by
      refine (show _ ≤ K.coefficient*((1+‖b‖+‖v‖)*t)^p*(1+∑ i,(b i).re⁻¹)^p by gcongr).trans_eq ?_
      dsimp [C]
      rw [mul_pow]
      ring
    let I₀ := ∫ x, (1+‖x‖)^K.spaceOrder*‖U t x‖
    have hI₀ : 0≤I₀ := integral_nonneg fun _=>by positivity
    have hScale : (∫ x, (1+‖x‖)^K.spaceOrder*‖(𝓕 (P t)) x‖) = t^p*I₀ := by
      dsimp [P,I₀,U]
      simp only [FourierTransform.fourier_smul,smul_apply,smul_eq_mul,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht0]
      rw [←integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _=>by ring)
    change ‖testedPair K (U t) z‖≤_
    refine (testedPair_bound K (U t) hz).trans ?_
    calc
      _ ≤ (C*t^p)*I₀ := mul_le_mul_of_nonneg_right hCoef hI₀
      _ = C*(∫ x, (1+‖x‖)^K.spaceOrder*‖(𝓕 (P t)) x‖) := by rw [hScale]; ring
      _ ≤ C*B (𝓕 (P t)) := mul_le_mul_of_nonneg_left (hB' _) hC
  have hCst : Tendsto L atTop (𝓝 (testedPair K (𝓕 g) b)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop (0:ℝ)).mono fun t ht=> (hconst t ht).symm)
  exact tendsto_nhds_unique hCst hL

theorem boundary_negative_compact {k : ℕ} (K : Regulator k V) (W : 𝓢'(V,ℂ))
    (hW : ∀ f, Tendsto (fun e : Fin k→ℝ => testedPair K f (realVectorCutoff e))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W f)))
    (v : Fin k→ℝ) (hv : ∀ i,0≤v i)
    (g : 𝓢(V,ℂ)) (hg : HasCompactSupport (g:V→ℂ)) {δ : ℝ} (hδ : 0<δ)
    (hneg : ∀ p∈tsupport (g:V→ℂ), (transportMultiplier (K.lift v) p).re≤-δ) :
    W (𝓕 g)=0 := by
  haveI := positiveCutoffs_neBot k
  apply tendsto_nhds_unique (hW (𝓕 g))
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k)] with e he
  exact (negative_packet_zero_at_cutoff K _ (realVectorCutoff_mem he) v hv g hg hδ hneg).symm

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

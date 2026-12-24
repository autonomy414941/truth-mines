module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.CompactPacket
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Boundary

/-!
# Exact Fourier--Laplace transport of the tested analytic family

The moving compact Fourier packet has an actual Schwartz derivative.
The Cauchy--Riemann time derivative cancels this derivative exactly.
This also passes to the simultaneous tempered boundary and rules out
negative spectral directions by exponential decay against polynomial
regulator growth.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform LineDeriv BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The parameter derivative of a pairing with a moving Schwartz
test. The family of linear functionals is controlled by one
continuous local seminorm majorant. -/
private theorem moving_pair_hasDerivAt (J : ℝ→𝓢(E,ℂ)→ₗ[ℂ]ℂ) (g : ℝ→𝓢(E,ℂ))
    (g' : 𝓢(E,ℂ)) {t : ℝ} {D : ℂ}
    (hfix : HasDerivAt (fun t=>J t (g 0)) D t)
    (hcont : ContinuousAt (fun s=>J s g') t)
    (hmajor : ∃ b : 𝓢(E,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧ ∀ᶠ s in 𝓝 t,∀ f, ‖J s f‖≤b f)
    (hrem : Tendsto (fun h : ℝ=>(h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')) (𝓝 0) (𝓝 0)) :
    HasDerivAt (fun s=>J s (g (s-t))) (D+J t g') t := by
  obtain ⟨b,hb,hb₀,hjb⟩ := hmajor
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let l := 𝓝[≠] (0:ℝ)
  let U (h : ℝ) := (h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')
  have hshift : Tendsto (fun h : ℝ=>t+h) l (𝓝 t) := by
    have hc : Continuous (fun h : ℝ=>t+h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun h=>J (t+h) (U h)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hB : Tendsto (fun h=>b (U h)) l (𝓝 0) := by
      rw [←hb₀]
      exact (hb.tendsto 0).comp (hrem.mono_left nhdsWithin_le_nhds)
    exact squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) ((hshift.eventually hjb).mono fun h hJ=>hJ _) hB
  have hs : Tendsto (fun h=>J (t+h) g') l (𝓝 (J t g')) := hcont.tendsto.comp hshift
  have h0 := hfix.tendsto_slope_zero
  have hsum : Tendsto (fun h : ℝ => h⁻¹ • (J (t+h) (g 0)-J t (g 0))+
      J (t+h) g'+J (t+h) (U h)) l (𝓝 (D+J t g')) := by
    simpa only [add_zero] using (h0.add hs).add hu
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin (s:=({0} : Set ℝ)ᶜ)] with h hh
  have hn : h≠0 := by simpa using hh
  simp only [slope,add_sub_cancel_left,sub_self,Pi.add_apply,Complex.real_smul]
  have h1 : J (t+h) (U h) =
      (h:ℂ)⁻¹*(J (t+h) (g h)-J (t+h) (g 0)-(h:ℂ)*J (t+h) g') := by
    simp [U,smul_eq_mul]
  rw [h1]
  have hn' : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hn
  push_cast
  field_simp [hn']
  ring


variable [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume:Measure E).IsAddHaarMeasure]

/-- Linear functional at a genuine interior point; zero outside the
tube is merely the unused auxiliary extension for differentiating
along interior real rays. -/
def testedLinear {k : ℕ} (K : Regulator k E) (z : Fin k→ℂ) : 𝓢(E,ℂ)→ₗ[ℂ]ℂ := by
  classical
  by_cases hz : z∈positiveProductTube k
  · exact {
      toFun := fun f => testedPair K f z
      map_add' := fun f g=>by
        unfold testedPair
        simp only [add_apply,mul_add]
        exact integral_add (testedPair_integrable K f hz) (testedPair_integrable K g hz)
      map_smul' := fun c f=>by
        unfold testedPair
        simp only [smul_apply,smul_eq_mul]
        have e1 (x : E) : K.value z x*(c*f x)=c*(K.value z x*f x) := by ring
        simp_rw [e1,integral_const_mul,RingHom.id_apply] }
  · exact 0

theorem testedLinear_apply {k : ℕ} (K : Regulator k E) {z : Fin k→ℂ}
    (hz : z∈positiveProductTube k) (f : 𝓢(E,ℂ)) :
    testedLinear K z f=testedPair K f z := by
  simp [testedLinear,hz]

private theorem rayTestedLinear_hasDerivAt {k : ℕ} (K : Regulator k E)
    (b : Fin k→ℂ) (v : Fin k→ℝ) {t : ℝ} (ht : rayCutoff b v (t:ℂ)∈positiveProductTube k)
    (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s : ℝ=>testedLinear K (rayCutoff b v (s:ℂ)) f)
      (I*testedLinear K (rayCutoff b v (t:ℂ)) (timeGradient (K.lift v) f)) t := by
  rw [testedLinear_apply K ht]
  have h := testedPair_derivative K b v f t ht
  have hc : Continuous (fun s : ℝ => rayCutoff b v (s:ℂ)) :=
    (rayCutoff_continuous b v).comp Complex.continuous_ofReal
  have hPos : ∀ᶠ s : ℝ in 𝓝 t, rayCutoff b v (s:ℂ)∈positiveProductTube k :=
    hc.continuousAt.tendsto.eventually ((positiveProductTube_open k).mem_nhds ht)
  exact h.congr_of_eventuallyEq (hPos.mono fun s hs=>testedLinear_apply K hs f)

private theorem rayTestedLinear_locally_bounded {k : ℕ} (K : Regulator k E)
    (b : Fin k→ℂ) (v : Fin k→ℝ) {t : ℝ} (ht : rayCutoff b v (t:ℂ)∈positiveProductTube k) :
    ∃ B : 𝓢(E,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ᶠ s : ℝ in 𝓝 t, ∀ f, ‖testedLinear K (rayCutoff b v (s:ℂ)) f‖≤B f := by
  obtain ⟨d,R,hd,hR,hg⟩ := local_cutoff_bounds ht
  let A := K.coefficient*(1+R)^K.timeOrder*(1+(k:ℝ)*d⁻¹)^K.timeOrder
  have hA : 0≤A := by dsimp [A]; positivity [K.coefficient_nonneg]
  obtain ⟨B,hB,hB0,hB'⟩ := weightedSchwartzL1_continuous_bound (E:=E) K.spaceOrder
  refine ⟨fun f=>A*B f,continuous_const.mul hB,by simp [hB0],?_⟩
  have hc : Continuous (fun s : ℝ => rayCutoff b v (s:ℂ)) :=
    (rayCutoff_continuous b v).comp Complex.continuous_ofReal
  filter_upwards [hc.continuousAt.tendsto.eventually hg] with s hs f
  let z := rayCutoff b v (s:ℂ)
  have hz : z∈positiveProductTube k := fun i=>hd.trans_le (hs.1 i)
  rw [testedLinear_apply K hz]
  refine (testedPair_bound K f hz).trans ?_
  have hsum : ∑ i,(z i).re⁻¹ ≤ (k:ℝ)*d⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin k, d⁻¹ := Finset.sum_le_sum fun i _=> inv_anti₀ hd (hs.1 i)
      _ = _ := by simp [nsmul_eq_mul]
  have hsum0 : 0≤∑ i,(z i).re⁻¹ := Finset.sum_nonneg fun i _=>inv_nonneg.mpr (hz i).le
  have hK := K.coefficient_nonneg
  have hL : 0≤∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖ := integral_nonneg fun _=>by positivity
  change (K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i,(z i).re⁻¹)^K.timeOrder) *
    (∫ x,(1+‖x‖)^K.spaceOrder*‖f x‖) ≤ _
  have hC : K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i,(z i).re⁻¹)^K.timeOrder ≤ A := by
    dsimp [A]
    gcongr
    exact hs.2
  exact (mul_le_mul_of_nonneg_right hC hL).trans (mul_le_mul_of_nonneg_left (hB' f) hA)

section Fourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume:Measure V).IsAddHaarMeasure]

/-- The cutoff grows in the direction opposite to the physical time
lift. Normalize against the actual transform, with its factor 2π. -/
def transportMultiplier (d : V) : V→L[ℝ]ℂ :=
  (-(2*Real.pi):ℝ) • (Complex.ofRealCLM.comp ((innerSL ℝ).flip d))

@[simp] theorem transportMultiplier_apply (d p : V) :
    transportMultiplier d p=((-(2*Real.pi*inner ℝ p d):ℝ):ℂ) := by
  simp [transportMultiplier]
  exact real_inner_comm p d

theorem timeGradient_fourier_transport (d : V) (q : 𝓢(V,ℂ)) :
    timeGradient d (𝓕 q)=I • 𝓕 (exponentialVariation q (transportMultiplier d)) := by
  have he : timeGradient d (𝓕 q)=∂_{d} (𝓕 q) := rfl
  rw [he,SchwartzMap.lineDerivOp_fourier_eq,←FourierTransform.fourier_smul]
  apply congrArg (fun f : 𝓢(V,ℂ)=>𝓕 f)
  ext p
  have hm : (fun w : V=>inner ℝ w d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  rw [smul_apply,smul_apply,SchwartzMap.smulLeftCLM_apply_apply hm,exponentialVariation_apply,
    transportMultiplier_apply]
  push_cast
  simp only [Complex.real_smul,smul_eq_mul]
  ring


/-- Exact real-ray transport for every compact Fourier packet, on
any interval lying in the genuine positive-real time tube. -/
theorem ray_fourier_transport {k : ℕ} (K : Regulator k V) (b : Fin k→ℂ) (v : Fin k→ℝ)
    (q : 𝓢(V,ℂ)) (hq : HasCompactSupport (q:V→ℂ)) {s t : ℝ} (hst : s≤t)
    (hT : ∀ r∈Icc s t, rayCutoff b v (r:ℂ)∈positiveProductTube k) :
    testedPair K (𝓕 (compactExp q hq (transportMultiplier (K.lift v)) s)) (rayCutoff b v (s:ℂ)) =
      testedPair K (𝓕 (compactExp q hq (transportMultiplier (K.lift v)) t)) (rayCutoff b v (t:ℂ)) := by
  let J (r : ℝ) := testedLinear K (rayCutoff b v (r:ℂ))
  let m := transportMultiplier (K.lift v)
  let P (r : ℝ) := J r (𝓕 (compactExp q hq m r))
  have hD (r : ℝ) (hr : r∈Icc s t) : HasDerivAt P 0 r := by
    have hp := hT r hr
    let g (h : ℝ) := 𝓕 (compactExp q hq m (r+h))
    let g' := 𝓕 (exponentialVariation (compactExp q hq m r) m)
    have hrem : Tendsto (fun h : ℝ=>(h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')) (𝓝 0) (𝓝 0) := by
      let F : 𝓢(V,ℂ)→L[ℂ]𝓢(V,ℂ) := SchwartzMap.fourierTransformCLM ℂ
      have h := (F.continuous.tendsto 0).comp (compactExp_difference_quotient q hq m r)
      simpa only [F,g,g',Function.comp_def,ContinuousLinearMap.map_zero,map_smul,map_sub,
        SchwartzMap.fourierTransformCLM_apply,add_zero] using h
    have h0 := rayTestedLinear_hasDerivAt K b v hp (g 0)
    have h1 := (rayTestedLinear_hasDerivAt K b v hp g').continuousAt
    have h := moving_pair_hasDerivAt J g g' h0 h1 (rayTestedLinear_locally_bounded K b v hp) hrem
    have hg : (fun z=>J z (g (z-r)))=P := by
      funext z
      simp [P,g,show r+(z-r)=z by ring]
    have he : I*J r (timeGradient (K.lift v) (g 0))+J r g'=0 := by
      simp only [g,add_zero,timeGradient_fourier_transport,m,g',map_smul,smul_eq_mul]
      rw [←mul_assoc,Complex.I_mul_I,neg_one_mul,neg_add_cancel]
    rwa [hg,he] at h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hD r hr).hasDerivWithinAt)
    (fun r _ => show ‖(0:ℂ)‖ ≤ (0:ℝ) by simp)
    (convex_Icc s t)
    (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
  have hEq : P t = P s := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
  have hs := hT s (left_mem_Icc.2 hst)
  have ht := hT t (right_mem_Icc.2 hst)
  simpa only [P,J,m,testedLinear_apply K hs,testedLinear_apply K ht] using hEq.symm

end Fourier

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

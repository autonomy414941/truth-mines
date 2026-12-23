module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeMaskedTaylorProbe
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeAnalyticPairingProbe

@[expose] public section

noncomputable section
open Set Filter Complex Asymptotics
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open OSWForwardTubeExponentialTaylor OSWForwardTubeMaskedTaylor OSWForwardTubeAnalyticPairing

namespace OSWForwardTubeCompactTransportTest

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponential parameter modulation of an honest compact Schwartz
packet. The unbounded multiplier is used only on its compact support. -/
def compactExp (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) : 𝓢(E,ℂ) :=
  hq.mul_right.toSchwartzMap (q.smooth'.mul (d.contDiff.const_smul t).cexp)

@[simp] theorem compactExp_apply (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (d : E→L[ℝ]ℂ) (t : ℝ) (p : E) :
    compactExp q hq d t p=q p*Complex.exp (t • d p) := rfl

theorem compactExp_compact (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) :
    HasCompactSupport (compactExp q hq d t:E→ℂ) := hq.mul_right

@[simp] theorem compactExp_zero (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) :
    compactExp q hq d 0=q := by ext p; simp

theorem compactExp_add (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (s t : ℝ) :
    compactExp (compactExp q hq d s) (compactExp_compact q hq d s) d t=compactExp q hq d (s+t) := by
  ext p
  simp only [compactExp_apply,add_smul,Complex.exp_add,mul_assoc]

/-- Difference quotient in the full Schwartz topology for a compact
frequency packet. In particular this permits a moving test through
the existing cutoff differentiations without a uniformity guess. -/
theorem compactExp_difference_quotient (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) (d : E→L[ℝ]ℂ) (t : ℝ) :
    Tendsto (fun h : ℝ=> (h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t -
      (h:ℂ) • exponentialVariation (compactExp q hq d t) d)) (𝓝 0) (𝓝 (0:𝓢(E,ℂ))) := by
  classical
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ 0).2
  rintro ⟨k,n⟩ ε hε
  obtain ⟨R,hR⟩ := (hq.isBounded.exists_norm_le)
  let v := t • d
  let b := (‖v‖+1)*R
  have hdec : ∀ p∈tsupport (q:E→ℂ), (v p).re≤b-1*‖p‖ := by
    intro p hp
    have hpR : ‖p‖≤R := hR p hp
    have he : (v p).re≤‖v‖*‖p‖ :=
      (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans (v.le_opNorm p)
    dsimp [b]
    have hmul := mul_le_mul_of_nonneg_left hpR (show 0≤‖v‖+1 by positivity)
    nlinarith only [he,hmul]
  obtain ⟨C,hC,hO⟩ := maskedRemainder_bound q.hasTemperateGrowth v one_pos b hdec k n
  let D := C*‖d‖^2
  have hSmall : ∀ᶠ h : ℝ in 𝓝 0, ‖h • d‖≤1 ∧ ‖h • d‖≤(1:ℝ)/2 := by
    have hc : Tendsto (fun h : ℝ=>‖h • d‖) (𝓝 0) (𝓝 (0:ℝ)) := by
      simp_rw [norm_smul]
      have hC : Tendsto (fun h : ℝ=>‖h‖) (𝓝 0) (𝓝 (0:ℝ)) := by
        simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
      simpa only [zero_mul] using hC.mul_const ‖d‖
    exact (hc.eventually (Iio_mem_nhds (show (0:ℝ)<1/2 by norm_num))).mono fun _ h=>
      ⟨by linarith [show _ < (1:ℝ)/2 from h], le_of_lt h⟩
  have hT : Tendsto (fun h : ℝ=>D*‖h‖) (𝓝 0) (𝓝 (0:ℝ)) := by
    simpa using (continuous_norm.tendsto (0:ℝ)).const_mul D
  filter_upwards [hSmall,hT.eventually (Iio_mem_nhds hε)] with h hh hεh
  let rem := compactExp q hq d (t+h)-compactExp q hq d t -
    (h:ℂ) • exponentialVariation (compactExp q hq d t) d
  have hre : (rem:E→ℂ)=(fun p=>q p*exponentialRemainder v (h • d) p) := by
    funext p
    simp only [rem,sub_apply,compactExp_apply,smul_apply,exponentialVariation_apply,exponentialRemainder,
      v,add_smul,add_apply,Complex.exp_add,Complex.real_smul,smul_eq_mul]
    ring
  have hB : SchwartzMap.seminorm ℂ k n rem≤C*‖h • d‖^2 := by
    refine SchwartzMap.seminorm_le_bound ℂ k n rem (mul_nonneg hC (sq_nonneg _)) fun p=>?_
    rw [hre]
    exact hO (h • d) hh.1 hh.2 p
  change SchwartzMap.seminorm ℂ k n ((h:ℂ)⁻¹ • rem-0)<ε
  rw [sub_zero,map_smul_eq_mul]
  by_cases h0 : h=0
  · simp [h0,hε]
  · have he : ‖((h:ℂ)⁻¹)‖* (C*‖h • d‖^2) = D*‖h‖ := by
      rw [norm_inv,Complex.norm_real,norm_smul,mul_pow]
      have hn : ‖h‖≠0 := norm_ne_zero_iff.mpr h0
      dsimp [D]
      field_simp [hn]
    exact ((mul_le_mul_of_nonneg_left hB (norm_nonneg _)).trans_eq he).trans_lt hεh


theorem compactExp_continuousAt (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ))
    (d : E→L[ℝ]ℂ) (t : ℝ) : ContinuousAt (compactExp q hq d) t := by
  let U (h : ℝ) := (h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t-
    (h:ℂ) • exponentialVariation (compactExp q hq d t) d)
  let g := exponentialVariation (compactExp q hq d t) d
  have hu : Tendsto U (𝓝 0) (𝓝 0) := compactExp_difference_quotient q hq d t
  have hh : Tendsto (fun h : ℝ=>(h:ℂ)) (𝓝 0) (𝓝 (0:ℂ)) := by
    simpa only [ofReal_zero] using Complex.continuous_ofReal.tendsto (0:ℝ)
  have hlim : Tendsto (fun h : ℝ=>(h:ℂ) • (U h+g)) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hh.smul (hu.add tendsto_const_nhds)
  have H : Tendsto (fun h : ℝ=>compactExp q hq d (t+h)-compactExp q hq d t) (𝓝 0) (𝓝 0) := by
    apply hlim.congr
    intro h
    by_cases h0 : h=0
    · simp [h0]
    · have hc : (h:ℂ)≠0 := Complex.ofReal_ne_zero.mpr h0
      change (h:ℂ) • ((h:ℂ)⁻¹ • (compactExp q hq d (t+h)-compactExp q hq d t-(h:ℂ) • g)+g)=_
      rw [smul_add,smul_smul,mul_inv_cancel₀ hc,one_smul,sub_add_cancel]
  have hsub : Tendsto (fun s : ℝ=>s-t) (𝓝 t) (𝓝 0) := by
    have hsc : Continuous (fun s : ℝ=>s-t) := continuous_id.sub continuous_const
    simpa only [sub_self] using hsc.tendsto t
  let f := compactExp q hq d t
  have hconst : Tendsto (fun _ : ℝ=>f) (𝓝 t) (𝓝 f) := tendsto_const_nhds
  simpa only [ContinuousAt,Function.comp_def,show ∀ s : ℝ,t+(s-t)=s from fun s=>by ring, f,
    sub_add_cancel,zero_add] using (H.comp hsub).add hconst
end OSWForwardTubeCompactTransportTest

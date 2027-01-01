/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyFejer
public import TruthMines.Results.YangMills4DMassGap.LogFrequencyWidths
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The finite logarithmic spectral-measure window

Only cumulative mass up to the cutoff is used. Unit scaled shells
with a summable inverse-square majorant replace the equivalent
dyadic shell proof. No interacting spectral-mass estimate is assumed
outside the retained window other than the stated total mass bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Polynomial
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

theorem shifted_inverseSquare_sum_le (N:ℕ):
    (∑k∈range N,1/((k:ℝ)+1)^2) ≤ invSquareMass:=by
  let f:ℕ→ℝ:=fun k=>1/(k:ℝ)^2
  have hf:Summable f:=Real.summable_one_div_nat_pow.mpr (by decide:1<(2:ℕ))
  have H:=hf.sum_le_tsum (Finset.image (fun k:ℕ=>k+1) (range N)) (fun k _=>by dsimp [f];positivity)
  rw [Finset.sum_image (fun x _ y _ h=>by omega)] at H
  simpa [f,invSquareMass,Nat.cast_add] using H

/-- A bounded low interval with a cumulative polynomial mass upper
bound. The decreasing profile is a genuine integrand, not a
reweighting of the unknown spectral projection. -/
theorem low_window_integral {L eta M B:ℝ}(hL:0<L)(he:0≤eta)(hM:0≤M)(hB:0≤B)
    (p:ℕ)(ν:Measure ℝ)[IsFiniteMeasure ν](f:ℝ→ℝ)
    (hfi:IntegrableOn f (Icc 0 eta) ν)
    (hprof:∀s∈Icc 0 eta,f s≤B/(1+L^2*s)^(p+2))
    (hmass:∀s∈Icc 0 eta,ν.real (Icc 0 s)≤M*(1+L^2*s)^p):
    (∫s in Icc 0 eta,f s ∂ν)≤B*M*2^p*invSquareMass:=by
  let N:=⌊L^2*eta⌋₊+1
  let μ:=ν.restrict (Icc 0 eta)
  let b:ℕ→ℝ:=fun k=>B/(1+(k:ℝ))^(p+2)
  let F:ℕ→ℝ→ℝ:=fun k=>(Set.Iic (((k:ℝ)+1)/L^2)).indicator (fun _=>b k)
  have hb:∀k,0≤b k:=fun k=>by dsimp [b];positivity
  have hF:∀k s,0≤F k s:=fun k s=>by dsimp [F];exact Set.indicator_nonneg (fun _ _=>hb k) s
  have hFi:∀k,Integrable (F k) μ:=fun k=>by dsimp [F];exact (integrable_const (b k)).indicator measurableSet_Iic
  have hsum:Integrable (fun s=>∑k∈range N,F k s) μ:=
    integrable_finsetSum _ (fun k _=>hFi k)
  have hpoint:∀s∈Icc 0 eta,f s≤∑k∈range N,F k s:=by
    intro s hs
    let k:=⌊L^2*s⌋₊
    have ht:0≤L^2*s:=by positivity [hs.1]
    have hkle:(k:ℝ)≤L^2*s:=Nat.floor_le ht
    have hklt:L^2*s<(k:ℝ)+1:=Nat.lt_floor_add_one _
    have hkN:k<N:=by
      dsimp [N,k]
      exact Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _)))
    have hsI:s∈Set.Iic (((k:ℝ)+1)/L^2):=by
      change s≤_
      exact (le_div_iff₀ (sq_pos_of_pos hL)).mpr (by nlinarith only [hklt])
    have hf1:f s≤b k:=(hprof s hs).trans
      (div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _))
    calc
      _≤F k s:=by rw [show F k s=b k by simp [F,hsI]];exact hf1
      _≤_:=Finset.single_le_sum (f:=fun j:ℕ=>F j s) (fun j _=>hF j s) (mem_range.mpr hkN)
  have hle:(∫s,f s ∂μ)≤∫s,∑k∈range N,F k s ∂μ:=
    integral_mono_ae hfi hsum (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs;exact hpoint s hs)
  rw [integral_finsetSum _ (fun k _=>hFi k)] at hle
  have hterm(k:ℕ): (∫s,F k s ∂μ)≤B*M*2^p/(1+(k:ℝ))^2:=by
    let v:=min eta (((k:ℝ)+1)/L^2)
    have hv:v∈Icc 0 eta:=⟨le_min he (by positivity),min_le_left _ _⟩
    have hv':L^2*v≤(k:ℝ)+1:=by
      have H:=min_le_right eta (((k:ℝ)+1)/L^2)
      change v≤_ at H
      nlinarith [(le_div_iff₀ (sq_pos_of_pos hL)).mp H]
    have hset:Set.Iic (((k:ℝ)+1)/L^2)∩Icc 0 eta=Icc 0 v:=by
      ext s
      simp [v,and_comm,and_assoc,and_left_comm]
    have hmass':μ.real (Set.Iic (((k:ℝ)+1)/L^2))≤M*((k:ℝ)+2)^p:=by
      unfold μ
      rw [measureReal_restrict_apply measurableSet_Iic,hset]
      exact (hmass v hv).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [hv.1]) (by linarith) _) hM)
    have Hpow:((k:ℝ)+2)^p≤(2:ℝ)^p*(1+(k:ℝ))^p:=by
      rw [←mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) _
    have Hcancel:b k*(M*((2:ℝ)^p*(1+(k:ℝ))^p))=B*M*2^p/(1+(k:ℝ))^2:=by
      unfold b
      rw [pow_add]
      field_simp
    change (∫s,(Set.Iic (((k:ℝ)+1)/L^2)).indicator (fun _=>b k) s ∂μ)≤_
    rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_comm]
    calc
      _≤b k*(M*((k:ℝ)+2)^p):=mul_le_mul_of_nonneg_left hmass' (hb k)
      _≤b k*(M*((2:ℝ)^p*(1+(k:ℝ))^p)):=mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left Hpow hM) (hb k)
      _=_:=Hcancel
  apply hle.trans
  calc
    _≤∑k∈range N,B*M*2^p/(1+(k:ℝ))^2:=Finset.sum_le_sum (fun k _=>hterm k)
    _=B*M*2^p*(∑k∈range N,1/((k:ℝ)+1)^2):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _≤_:=mul_le_mul_of_nonneg_left (shifted_inverseSquare_sum_le N) (by positivity)

/-- Source polynomial evaluated against a genuine finite measure.
The tail above the logarithmic window costs only the total mass,
using the squared filter, while the retained part uses local mass. -/
theorem logFrequency_integral_bound {L eta c M Tmass:ℝ}(hL:1≤L)(hc:0<c)
    (he:0≤eta)(he1:eta<1/2)(hM:0≤M)(_hT:0≤Tmass)
    (d:ℕ){j:ℕ}(hj:0<j)(hjL:c*L≤j)(p:ℕ)
    (hdecay:14*Real.log L≤(d:ℝ)*Real.sqrt (2*eta))
    (ν:Measure ℝ)[IsFiniteMeasure ν]
    (hmass:∀s∈Icc 0 eta,ν.real (Icc 0 s)≤M*(1+L^2*s)^p)
    (htot:ν.real (Icc 0 (1/2:ℝ))≤Tmass):
    (∫s in Icc 0 (1/2:ℝ),|(logFrequencyPolynomial eta d j (p+2)).eval s|^2 ∂ν)≤
      ((1+c⁻¹^2)^(2*(p+2)))*M*2^p*invSquareMass+4*Tmass/L^28:=by
  let P:=logFrequencyPolynomial eta d j (p+2)
  let f:ℝ→ℝ:=fun s=>|P.eval s|^2
  let B:ℝ:=(1+c⁻¹^2)^(2*(p+2))
  have hB:0≤B:=by dsimp [B];positivity
  have hLc:0<L:=zero_lt_one.trans_le hL
  have hcont:Continuous f:=(P.continuous.abs).pow 2
  have hlow:IntegrableOn f (Icc 0 eta) ν:=hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hhigh:IntegrableOn f (Ioc eta (1/2:ℝ)) ν:=
    (hcont.continuousOn.integrableOn_compact (μ:=ν) (isCompact_Icc (a:=eta) (b:=(1/2:ℝ)))).mono_set Ioc_subset_Icc_self
  have hprofile(s:ℝ)(hs:s∈Icc 0 eta):f s≤B/(1+L^2*s)^(p+2):=by
    have hs':s∈Icc 0 (1/2:ℝ):=⟨hs.1,hs.2.trans he1.le⟩
    have H:=pow_le_pow_left₀ (abs_nonneg _) (logFrequencyPolynomial_scaled he he1 d hj (p+2) hLc hc hjL hs') 2
    change f s≤_ at H
    rw [←pow_mul,div_pow] at H
    have hpow:(1+L^2*s)^(p+2)≤(1+L^2*s)^(2*(p+2)):=
      pow_le_pow_right₀ (by nlinarith [mul_nonneg (sq_nonneg L) hs.1]) (by omega)
    have H':f s≤B/(1+L^2*s)^(2*(p+2)):=by simpa only [B,Nat.mul_comm] using H
    exact H'.trans (div_le_div_of_nonneg_left hB
      (show 0<(1+L^2*s)^(p+2) by positivity [hs.1]) hpow)
  have HL:=low_window_integral hLc he hM hB p ν f hlow hprofile hmass
  have htail(s:ℝ)(hs:s∈Ioc eta (1/2:ℝ)):f s≤4/L^28:=by
    have H:=logFrequencyPolynomial_tail he he1 d hj (p+2) hs.1.le hs.2
    have Hexp:Real.exp (-(d:ℝ)*Real.sqrt (2*eta))≤1/L^14:=by
      have H:=Real.exp_le_exp.mpr (show -(d:ℝ)*Real.sqrt (2*eta)≤ -(14*Real.log L) by linarith)
      rw [Real.exp_neg,show (14:ℝ)*Real.log L=(14:ℕ)*Real.log L by norm_num,Real.exp_nat_mul,Real.exp_log hLc,←one_div] at H
      exact H
    have Hsq:=pow_le_pow_left₀ (abs_nonneg _) (H.trans (mul_le_mul_of_nonneg_left Hexp (by norm_num))) 2
    change f s≤_ at Hsq
    exact Hsq.trans_eq (by ring)
  have HT:(∫s in Ioc eta (1/2:ℝ),f s ∂ν)≤4*Tmass/L^28:=by
    have H:=setIntegral_mono_on hhigh (integrableOn_const (by simp)) measurableSet_Ioc htail
    rw [setIntegral_const,smul_eq_mul] at H
    have hmeasure:ν.real (Ioc eta (1/2:ℝ))≤Tmass:=
      (measureReal_mono (show Ioc eta (1/2:ℝ)⊆Icc 0 (1/2:ℝ) from
         fun s hs=>⟨he.trans hs.1.le,hs.2⟩)).trans htot
    exact H.trans (by
      calc
        _≤Tmass*(4/L^28):=mul_le_mul_of_nonneg_right hmeasure (by positivity)
        _=_:=by ring)
  have hdis:Disjoint (Icc (0:ℝ) eta) (Ioc eta (1/2:ℝ)):=Set.disjoint_left.mpr (fun _ hs ht=>not_lt_of_ge hs.2 ht.1)
  have hunion:Icc (0:ℝ) (1/2:ℝ)=Icc 0 eta∪Ioc eta (1/2:ℝ):=by
    ext s; simp only [Set.mem_Icc,Set.mem_union,Set.mem_Ioc]
    constructor
    · intro H;by_cases hs:s≤eta
      · exact Or.inl ⟨H.1,hs⟩
      · exact Or.inr ⟨lt_of_not_ge hs,H.2⟩
    · rintro (H|H)
      · exact ⟨H.1,H.2.trans he1.le⟩
      · exact ⟨he.trans H.1.le,H.2⟩
  change (∫s in Icc 0 (1/2:ℝ),f s ∂ν)≤_
  rw [hunion,setIntegral_union hdis measurableSet_Ioc hlow hhigh]
  exact add_le_add HL HT

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicExponentialMoments
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeLimitCutoff5

/-!
# Fixed-width lower and upper logarithmic cutoffs

The existing verified two-annulus cutoff is used with the
logarithm reversed. The lower transition is fixed, the upper
transition is translated to arbitrarily large logarithmic
radius, and its first two derivative bounds are uniform. The
upper transition disappears for each fixed regularized weight
by dominated convergence against the actual finite energy.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff Topology ENNReal

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

open TruthMines.Results.FiveDimDegenerateHawkingRigidity

def tailCutoff (T:ℝ) (N:ℕ) (t:ℝ):ℝ := nativeLogCutoff5 (-T-1) N (-t)

lemma tailCutoff_smooth (T:ℝ) (N:ℕ):ContDiff ℝ ∞ (tailCutoff T N) :=
  (nativeLogCutoff_smooth5 _ _).comp contDiff_id.neg

lemma tailCutoff_nonneg (T:ℝ) (N:ℕ) (t:ℝ):0≤tailCutoff T N t :=by
  unfold tailCutoff nativeLogCutoff5
  exact mul_nonneg (Real.smoothTransition.nonneg _)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _))

lemma tailCutoff_le_one (T:ℝ) (N:ℕ) (t:ℝ):tailCutoff T N t≤1 :=by
  unfold tailCutoff nativeLogCutoff5
  calc
    _≤1*(1-Real.smoothTransition (-t-(-T-1))):=
      mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    _≤1:=by rw [one_mul];linarith [Real.smoothTransition.nonneg (-t-(-T-1))]

lemma tailCutoff_one {T t:ℝ} {N:ℕ} (hT:T+1≤t) (hN:t≤(N:ℝ)-1):
    tailCutoff T N t=1 :=
  nativeLogCutoff_one5 (by linarith) (by linarith)

lemma tailCutoff_zero_lower {T t:ℝ} {N:ℕ} (h:t≤T):
    tailCutoff T N t=0 :=
  nativeLogCutoff_zero_outer5 (by linarith)

lemma tailCutoff_zero_upper {T t:ℝ} {N:ℕ} (h:(N:ℝ)≤t):
    tailCutoff T N t=0 :=
  nativeLogCutoff_zero_inner5 (by linarith)

lemma tailCutoff_deriv (T:ℝ) (N:ℕ) (t:ℝ):
    deriv (tailCutoff T N) t= -deriv (nativeLogCutoff5 (-T-1) N) (-t) :=by
  have hg:=((nativeLogCutoff_smooth5 (-T-1) N).contDiffAt (x:= -t)).differentiableAt (by simp)
  have h:=hg.hasDerivAt.comp t (hasDerivAt_id t).neg
  change deriv (fun x:ℝ=>nativeLogCutoff5 (-T-1) N (-x)) t=
    -deriv (nativeLogCutoff5 (-T-1) N) (-t)
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using h.deriv

lemma tailCutoff_deriv2 (T:ℝ) (N:ℕ) (t:ℝ):
    deriv (deriv (tailCutoff T N)) t=deriv (deriv (nativeLogCutoff5 (-T-1) N)) (-t) :=by
  have hs:ContDiff ℝ ∞ (deriv (nativeLogCutoff5 (-T-1) N)):=
    (contDiff_infty_iff_deriv.mp (nativeLogCutoff_smooth5 (-T-1) N)).2
  have hg:=(hs.contDiffAt (x:= -t)).differentiableAt (by simp)
  have h:=(hg.hasDerivAt.comp t (hasDerivAt_id t).neg).neg
  rw [show deriv (tailCutoff T N)=fun s=> -deriv (nativeLogCutoff5 (-T-1) N) (-s)
    from funext (tailCutoff_deriv T N)]
  change deriv (-(fun x:ℝ=>deriv (nativeLogCutoff5 (-T-1) N) (-x))) t=
    deriv (deriv (nativeLogCutoff5 (-T-1) N)) (-t)
  simpa only [Function.comp_def,id_eq,mul_neg,mul_one,neg_neg] using h.deriv

theorem tailCutoff_deriv_bound :
    ∃ C≥0,∀ T:ℝ,∀ N:ℕ,∀ t:ℝ,|deriv (tailCutoff T N) t|≤C ∧
      |deriv (deriv (tailCutoff T N)) t|≤C :=by
  obtain ⟨C,hC,h⟩:=nativeLogCutoff_deriv_uniform5
  refine ⟨C,hC,fun T N t=>?_⟩
  rw [tailCutoff_deriv,tailCutoff_deriv2,abs_neg]
  exact h (-T-1) N (-t)

theorem tailCutoff_deriv_support (T:ℝ) (N:ℕ) (t:ℝ)
    (h:t∉Icc T (T+1)∪Icc ((N:ℝ)-1) N):
    deriv (tailCutoff T N) t=0 ∧ deriv (deriv (tailCutoff T N)) t=0 :=by
  have h':-t∉Icc (-(N:ℝ)) (1-(N:ℝ))∪Icc (-T-1) (-T-1+1):=by
    rintro (hN|hT)
    · exact h (Or.inr ⟨by linarith [hN.2],by linarith [hN.1]⟩)
    · exact h (Or.inl ⟨by linarith [hT.2],by linarith [hT.1]⟩)
  obtain ⟨h1,h2⟩:=nativeLogCutoff_deriv_support5 _ _ _ h'
  rw [tailCutoff_deriv,tailCutoff_deriv2,h1,h2,neg_zero]
  exact ⟨rfl,rfl⟩

section Measure
variable {M:Type*} [MeasurableSpace M] (μ:Measure M)

lemma lintegral_upper_tail_tendsto {t:M→ℝ} (ht:Measurable t) {F:M→ℝ≥0∞}
    (hF:Measurable F) (hfin:(∫⁻ p,F p ∂μ)≠(⊤:ℝ≥0∞)):
    Tendsto (fun N:ℕ=>∫⁻ p in {p| (N:ℝ)-1≤t p},F p ∂μ) atTop (𝓝 0) :=by
  let A:=fun N:ℕ=>{p:M|(N:ℝ)-1≤t p}
  have hm(N:ℕ):MeasurableSet (A N):=measurableSet_le measurable_const ht
  have he(N:ℕ):(∫⁻ p in A N,F p ∂μ)=∫⁻ p,(A N).indicator F p ∂μ:=
    (lintegral_indicator (hm N) F).symm
  change Tendsto (fun N:ℕ=>∫⁻ p in A N,F p ∂μ) atTop (𝓝 0)
  simp_rw [he]
  have hlim:∀ᵐ p∂μ,Tendsto (fun N:ℕ=>(A N).indicator F p) atTop (𝓝 0):=by
    apply ae_of_all
    intro p
    have h0: (fun N:ℕ=>(A N).indicator F p)=ᶠ[atTop]fun _=>0:=by
      obtain ⟨N,hN⟩:=exists_nat_gt (t p+1)
      filter_upwards [eventually_ge_atTop N] with n hn
      apply Set.indicator_of_notMem
      change ¬ (n:ℝ)-1≤t p
      have hc: (N:ℝ)≤n:=by exact_mod_cast hn
      linarith
    exact tendsto_const_nhds.congr' h0.symm
  have h:=tendsto_lintegral_of_dominated_convergence F (f:=fun _=>0)
    (fun N=>hF.indicator (hm N)) (fun N=>ae_of_all _ fun p=>Set.indicator_le_self _ _ _) hfin hlim
  simpa using h

/-- Removing the upper truncation. The hypothesis is the
compact-test estimate with its actual lower-boundary constant and
the genuine upper energy tail. No assertion of untruncated
finiteness or vanishing is used to justify the cutoff removal. -/
theorem tailEstimate_remove_upper {t:M→ℝ} (ht:Measurable t) {F:M→ℝ≥0∞}
    (hF:Measurable F) (hfin:(∫⁻ p,F p ∂μ)≠(⊤:ℝ≥0∞)) {T:ℝ} {B C:ℝ≥0∞}
    (hC:C≠(⊤:ℝ≥0∞))
    (hest:∀ᶠ N:ℕ in atTop,
      (∫⁻ p,ENNReal.ofReal (tailCutoff T N (t p)^2)*F p ∂μ)≤
        B+C*(∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ)):
    (∫⁻ p in {p|T+1≤t p},F p ∂μ)≤B :=by
  let A:={p:M|T+1≤t p}
  let μ':=μ.restrict A
  have hA:MeasurableSet A:=measurableSet_le measurable_const ht
  have hdom:(∫⁻ p,F p ∂μ')≠(⊤:ℝ≥0∞):=ne_of_lt
    (lt_of_le_of_lt (setLIntegral_le_lintegral A F) (lt_top_iff_ne_top.mpr hfin))
  let G:=fun N:ℕ=>fun p:M=>ENNReal.ofReal (tailCutoff T N (t p)^2)*F p
  have hm(N:ℕ):Measurable (G N):=
    (ENNReal.measurable_ofReal.comp (((tailCutoff_smooth T N).continuous.measurable.comp ht).pow_const _)).mul hF
  have hle(N:ℕ):G N≤ᵐ[μ']F:=ae_of_all _ fun p=>by
    have h0:tailCutoff T N (t p)^2≤1:=by
      nlinarith [tailCutoff_nonneg T N (t p),tailCutoff_le_one T N (t p),
        mul_nonneg (tailCutoff_nonneg T N (t p)) (sub_nonneg.mpr (tailCutoff_le_one T N (t p)))]
    exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h0) (by positivity)).trans_eq (by simp)
  have hlim:∀ᵐ p∂μ',Tendsto (fun N=>G N p) atTop (𝓝 (F p)):=by
    filter_upwards [ae_restrict_mem (μ:=μ) hA] with p hp
    have he:(fun N=>G N p)=ᶠ[atTop]fun _=>F p :=by
      obtain ⟨N,hN⟩:=exists_nat_gt (t p+1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hc:(N:ℝ)≤n:=by exact_mod_cast hn
      change T+1≤t p at hp
      simp [G,tailCutoff_one hp (show t p≤(n:ℝ)-1 by linarith)]
    exact tendsto_const_nhds.congr' he.symm
  have hl:=tendsto_lintegral_of_dominated_convergence F hm hle hdom hlim
  have hr:=lintegral_upper_tail_tendsto μ ht hF hfin
  have hright:Tendsto (fun N:ℕ=>B+C*(∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ))
      atTop (𝓝 B):=by
    have hmul:=ENNReal.Tendsto.const_mul (a:=C) hr (Or.inr hC)
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add hmul
  exact le_of_tendsto_of_tendsto hl hright (by
    filter_upwards [hest] with N hN
    exact (setLIntegral_le_lintegral A (G N)).trans hN)

end Measure
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

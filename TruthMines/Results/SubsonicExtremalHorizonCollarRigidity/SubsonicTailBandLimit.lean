/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicTailCutoff

/-!
# Removing the upper cutoff using the interior band only

On the interior band the radial cutoff is identically one.
Consequently the actual scaled derivatives there are recovered
from the conjugated energy without introducing a derivative of
the phase into the cutoff error. The expanding interior bands
exhaust the tail, and the outer transition annulus contribution
vanishes by the previously established weighted tail convergence.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem tailBand_remove_upper {M:Type*} [MeasurableSpace M] (μ:Measure M)
    {t:M→ℝ} (ht:Measurable t) {F:M→ℝ≥0∞} (hF:Measurable F)
    (hfin:(∫⁻ p,F p ∂μ)≠∞) {T:ℝ} {B C:ℝ≥0∞} (hC:C≠∞)
    (hest:∀ᶠ N:ℕ in atTop,
      (∫⁻ p in {p|T+1≤t p ∧ t p≤(N:ℝ)-1},F p ∂μ)≤
        B+C*(∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ)):
    (∫⁻ p in {p|T+1≤t p},F p ∂μ)≤B :=by
  let A:={p:M|T+1≤t p}
  let A' (N:ℕ):Set M:={p|T+1≤t p ∧ t p≤(N:ℝ)-1}
  have hA:MeasurableSet A:=measurableSet_le measurable_const ht
  have hA'(N:ℕ):MeasurableSet (A' N):=
    (measurableSet_le measurable_const ht).inter (measurableSet_le ht measurable_const)
  have hlim:∀ᵐ p∂μ,Tendsto (fun N:ℕ=>(A' N).indicator F p) atTop (𝓝 (A.indicator F p)):=by
    apply ae_of_all
    intro p
    have he:(fun N:ℕ=>(A' N).indicator F p)=ᶠ[atTop]fun _=>A.indicator F p:=by
      obtain ⟨N,hN⟩:=exists_nat_gt (t p+1)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hc:(N:ℝ)≤n:=by exact_mod_cast hn
      have htn:t p≤(n:ℝ)-1:=by linarith
      by_cases hp:p∈A
      · rw [Set.indicator_of_mem hp,Set.indicator_of_mem (show p∈A' n from ⟨hp,htn⟩)]
      · rw [Set.indicator_of_notMem hp,Set.indicator_of_notMem (fun h:p∈A' n=>hp h.1)]
    exact tendsto_const_nhds.congr' he.symm
  have hL:=tendsto_lintegral_of_dominated_convergence F
    (fun N=>hF.indicator (hA' N)) (fun N=>ae_of_all _ fun p=>Set.indicator_le_self _ _ _)
    hfin hlim
  simp_rw [lintegral_indicator (hA' _) F,lintegral_indicator hA F] at hL
  have htail:=lintegral_upper_tail_tendsto μ ht hF hfin
  have hr:Tendsto (fun N:ℕ=>B+C*(∫⁻ p in {p|(N:ℝ)-1≤t p},F p ∂μ))
      atTop (𝓝 B):=by
    simpa only [mul_zero,add_zero] using tendsto_const_nhds.add
      (ENNReal.Tendsto.const_mul (a:=C) htail (Or.inr hC))
  exact le_of_tendsto_of_tendsto hL hr hest

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeWeightedIKIntegralRellich5

@[expose] public noncomputable section

open Filter Finset Function Set MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

/-- Both differentiated cutoffs are controlled by the two actual
logarithmic transition annuli, with a uniform constant independent
of the Carleman rate and of the inner cutoff location. -/
theorem nativeWeightedRemainder_integral_le4
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) :
    ∃ K≥0,∀ (δ η τ t₀ a : ℝ) (N : ℕ),
      (∀ X∈S.U_shell,|calR4 S g X|≤Real.exp (a+1)→X∈compactNativeShell S) →
      1-(N:ℝ)≤a →
      nativeEnergyIntegral4 S (nativeWeightedRemainderShell4 P δ η τ t₀ a N)≤
        K*((∫ X in nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ)),
          nativeLimitWeighted5 S g δ η τ t₀ (nativePreparedEnergy4 P) X)+
          (∫ X in nativeLimitBand5 S g a (a+1),
          nativeLimitWeighted5 S g δ η τ t₀ (nativePreparedEnergy4 P) X)) := by
  obtain ⟨C,hC,hb⟩:=nativeLogCutoff_deriv_uniform5
  let K:=2*C^2
  refine ⟨K,by positivity,?_⟩
  intro δ η τ t₀ a N hsmall hN
  let I:=nativeLimitBand5 S g (-(N:ℝ)) (1-(N:ℝ))
  let O:=nativeLimitBand5 S g a (a+1)
  let J:=nativeLimitBand5 S g (-(N:ℝ)) (a+1)
  let F:=nativeLimitWeighted5 S g δ η τ t₀ (nativePreparedEnergy4 P)
  let R:=nativeWeightedRemainderShell4 P δ η τ t₀ a N
  let μ:=nativeLogDensity4 S
  have hIc:=nativeLimitBand_compact5 D (-(N:ℝ)) (1-(N:ℝ))
  have hOc:=nativeLimitBand_compact5 D a (a+1)
  have hIs:=nativeLimitBand_signed5 S g (-(N:ℝ)) (1-(N:ℝ))
  have hOs:=nativeLimitBand_signed5 S g a (a+1)
  have hFc:=nativeLimitWeighted_continuous5 D δ η τ t₀ (nativePreparedEnergy_continuousOn4 D P)
  have hIi : Integrable (I.indicator F):=(integrable_indicator_iff hIc.measurableSet).2
    ((hFc.mono hIs).integrableOn_compact hIc)
  have hOi : Integrable (O.indicator F):=(integrable_indicator_iff hOc.measurableSet).2
    ((hFc.mono hOs).integrableOn_compact hOc)
  have hRi : Integrable (fun X=>μ X*R X):=nativeWeightedCompact_integrable4
    (nativeLimitBand_compact5 D (-(N:ℝ)) (a+1)) (nativeLimitBand_signed5 S g (-(N:ℝ)) (a+1))
    (nativeWeightedRemainderShell_continuousOn4 D P δ η τ t₀ a N)
    (fun X hx=>nativeWeightedRemainderShell_zero_off4 D P δ η τ t₀ a N hsmall hN hx)
  have hFnon (X : Vec4) : 0≤F X:=by unfold F nativeLimitWeighted5; exact mul_nonneg (mul_nonneg (sq_nonneg _) (nativePreparedEnergy_nonneg4 P X)) (nativeLogDensity_nonneg4 S X)
  have hI₀ : ∀ X,0≤I.indicator F X:=fun X=>by by_cases hx:X∈I <;> simp [hx,hFnon]
  have hO₀ : ∀ X,0≤O.indicator F X:=fun X=>by by_cases hx:X∈O <;> simp [hx,hFnon]
  have hpoint (X : Vec4) : μ X*R X≤K*(I.indicator F X+O.indicator F X) := by
    by_cases hs:X∈nativeSignedShell4 S
    · have hIeq : I=nativeSignedShell4 S∩(fun X=>nativeCalibratedLog4 S g X) ⁻¹' Icc (-(N:ℝ)) (1-(N:ℝ)):=
        nativeLimitBand_eq_signed_annulus5 (by linarith [hN]) hsmall
      have hOeq : O=nativeSignedShell4 S∩(fun X=>nativeCalibratedLog4 S g X) ⁻¹' Icc a (a+1):=
        nativeLimitBand_eq_signed_annulus5 le_rfl hsmall
      by_cases hi:X∈I
      · have hsum:F X≤I.indicator F X+O.indicator F X:=by rw [Set.indicator_of_mem hi]; exact le_add_of_nonneg_right (hO₀ X)
        have hr : μ X*R X≤K*F X:=by
          let t:=nativeCalibratedLog4 S g X
          obtain ⟨h₁,h₂⟩:=hb a N t
          have h₁':(deriv (nativeLogCutoff5 a N) t)^2≤C^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
          have h₂':(deriv (deriv (nativeLogCutoff5 a N)) t)^2≤C^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
          unfold R nativeWeightedRemainderShell4
          rw [Set.indicator_of_mem hs]
          unfold nativeWeightedRemainder4 nativeLimitCutoffRate4 nativeLimitCutoffRateDerivative4 F nativeLimitWeighted5 K
          change μ X*((nativeCappedAmplitude4 S g δ η τ t₀ X)^2*((deriv (nativeLogCutoff5 a N) t)^2+
            (deriv (deriv (nativeLogCutoff5 a N)) t)^2)*nativePreparedEnergy4 P X)≤_
          have h:=mul_le_mul_of_nonneg_right (show (deriv (nativeLogCutoff5 a N) t)^2+
              (deriv (deriv (nativeLogCutoff5 a N)) t)^2≤2*C^2 by linarith [h₁',h₂'])
            (show 0≤μ X*(nativeCappedAmplitude4 S g δ η τ t₀ X)^2*nativePreparedEnergy4 P X from
              mul_nonneg (mul_nonneg (nativeLogDensity_nonneg4 S X) (sq_nonneg _)) (nativePreparedEnergy_nonneg4 P X))
          nlinarith only [h]
        exact hr.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤K))
      · by_cases ho:X∈O
        · have hsum:F X≤I.indicator F X+O.indicator F X:=by rw [Set.indicator_of_notMem hi,Set.indicator_of_mem ho,zero_add]
          have hr : μ X*R X≤K*F X:=by
            let t:=nativeCalibratedLog4 S g X
            obtain ⟨h₁,h₂⟩:=hb a N t
            have h₁':(deriv (nativeLogCutoff5 a N) t)^2≤C^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2
            have h₂':(deriv (deriv (nativeLogCutoff5 a N)) t)^2≤C^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₂ 2
            unfold R nativeWeightedRemainderShell4
            rw [Set.indicator_of_mem hs]
            unfold nativeWeightedRemainder4 nativeLimitCutoffRate4 nativeLimitCutoffRateDerivative4 F nativeLimitWeighted5 K
            change μ X*((nativeCappedAmplitude4 S g δ η τ t₀ X)^2*((deriv (nativeLogCutoff5 a N) t)^2+
              (deriv (deriv (nativeLogCutoff5 a N)) t)^2)*nativePreparedEnergy4 P X)≤_
            have h:=mul_le_mul_of_nonneg_right (show (deriv (nativeLogCutoff5 a N) t)^2+
                (deriv (deriv (nativeLogCutoff5 a N)) t)^2≤2*C^2 by linarith [h₁',h₂'])
              (show 0≤μ X*(nativeCappedAmplitude4 S g δ η τ t₀ X)^2*nativePreparedEnergy4 P X from
                mul_nonneg (mul_nonneg (nativeLogDensity_nonneg4 S X) (sq_nonneg _)) (nativePreparedEnergy_nonneg4 P X))
            nlinarith only [h]
          exact hr.trans (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤K))
        · have ht:nativeCalibratedLog4 S g X∉Icc (-(N:ℝ)) (1-(N:ℝ))∪Icc a (a+1):=by
            intro h
            rcases h with h|h
            · exact hi (by rw [hIeq]; exact ⟨hs,h⟩)
            · exact ho (by rw [hOeq]; exact ⟨hs,h⟩)
          obtain ⟨h₁,h₂⟩:=nativeLogCutoff_deriv_support5 a N _ ht
          simp [R,nativeWeightedRemainderShell4,hs,nativeWeightedRemainder4,nativeLimitCutoffRate4,nativeLimitCutoffRateDerivative4,h₁,h₂,hi,ho]
    · have hi:X∉I:=fun h=>hs (hIs h)
      have ho:X∉O:=fun h=>hs (hOs h)
      simp [R,nativeWeightedRemainderShell4,hs,hi,ho]
  have hInt:=integral_mono hRi ((hIi.add hOi).const_mul K) hpoint
  unfold nativeEnergyIntegral4
  rw [integral_const_mul] at hInt
  change (∫ X,μ X*R X)≤K*(∫ X,I.indicator F X+O.indicator F X) at hInt
  rw [integral_add hIi hOi,integral_indicator hIc.measurableSet,integral_indicator hOc.measurableSet] at hInt
  exact hInt

end TruthMines.Results.FiveDimDegenerateHawkingRigidity


/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationCorrection

/-! # Large deviations: lower bound on open spectral sets

Independent Fejér-smoothed samples satisfy the empirical weak law. The
expected nonnegative pair error is small; on a positive-probability
event the raw Vandermonde weight has the required exponential size.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Finset Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

private theorem rawIntegral_domination {ρ : UN 1→ℝ} {M : ℝ} (hM : 0<M)
    (hb : ∀ u, ρ u≤M) (N : ℕ) [NeZero N] (V : C(UN 1,ℝ))
    (G : Set (ProbabilityMeasure (UN 1))) :
    (∫ z in {z | empiricalProb (N:=N) z∈G}, rawLogGasWeight N V z
      ∂circleProduct (circleWeightedHaar ρ) N)≤M^N*restrictedRawPartition N V G := by
  let E : Set (FullTorus N) := {z | empiricalProb z∈G}
  have hDom := Measure.restrict_mono (Subset.rfl : E⊆E) (circleProduct_domination M hb N)
  rw [Measure.restrict_smul] at hDom
  have hi := (continuous_rawLogGasWeight N V.continuous).integrable_of_hasCompactSupport
    (μ:=fullHaar N) (HasCompactSupport.of_compactSpace _)
  have h := integral_mono_measure hDom (ae_of_all _ (rawLogGasWeight_nonneg N V))
    (hi.integrableOn.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  rw [integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hM.le,smul_eq_mul] at h
  exact h

private theorem small_badSets_large_good {N : ℕ} (μ : Measure (FullTorus N)) [IsProbabilityMeasure μ]
    {A B : Set (FullTorus N)} (hA : NullMeasurableSet A μ) (hB : NullMeasurableSet B μ)
    (ha : μ Aᶜ≤1/4) (hb : μ B≤1/4) :
    (1:ℝ)/2≤μ.real (A∩Bᶜ) := by
  have hE : NullMeasurableSet (A∩Bᶜ) μ := hA.inter hB.compl
  have hcomp : μ (A∩Bᶜ)ᶜ≤1/2 := by
    rw [Set.compl_inter,compl_compl]
    exact (measure_union_le _ _).trans (by
      calc
        _ ≤ 1/4+1/4 := add_le_add ha hb
        _ = ENNReal.ofReal ((1:ℝ)/4+1/4) := by
          rw [ENNReal.ofReal_add (by norm_num) (by norm_num),
            ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]
          norm_num
        _ = (1:ℝ≥0∞)/2 := by
          rw [show ((1:ℝ)/4+1/4)=1/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
          norm_num)
  have hh := ENNReal.toReal_mono (by norm_num : (1/2:ℝ≥0∞)≠⊤) hcomp
  have hreal : μ.real (A∩Bᶜ)ᶜ≤1/2 := by simpa [measureReal_def] using hh
  have hsum := measureReal_add_measureReal_compl₀ (μ:=μ) hE
  rw [probReal_univ] at hsum
  linarith

/-- Eventual lower weight estimate for any smooth probability in an open
spectral set. The density is allowed to vanish. -/
theorem eventually_restrictedRawPartition_lower_smooth {ρ : UN 1→ℝ}
    (hρ : Continuous ρ) (hn : ∀ u, 0≤ρ u) (hmean : (∫ u, ρ u ∂unHaar 1)=1)
    (V : C(UN 1,ℝ)) {G : Set (ProbabilityMeasure (UN 1))} (hG : IsOpen G)
    (hν : (⟨circleWeightedHaar ρ,circleWeightedHaar_probability hρ hn hmean⟩ :
      ProbabilityMeasure (UN 1))∈G)
    {b : ℝ} (hb : b<(∫ u,V u ∂circleWeightedHaar ρ)+logEnergy (circleWeightedHaar ρ)) :
    ∀ᶠ n : ℕ in atTop, Real.exp (((n+1:ℕ):ℝ)^2*b)≤
      restrictedRawPartition (n+1) V G := by
  let ν : Measure (UN 1) := circleWeightedHaar ρ
  let : IsProbabilityMeasure ν := circleWeightedHaar_probability hρ hn hmean
  let P : ProbabilityMeasure (UN 1) := ⟨ν,inferInstance⟩
  have hP : P∈G := hν
  have hi (u : UN 1) : Integrable (circleLogKernel u) ν :=
    integrable_circleWeightedHaar hρ hn (integrable_circleLogKernel_haar u)
  have hc : Continuous (logPotential ν) := weightedPotential_continuous hρ hn hmean
  let L := (∫ u,V u ∂ν)+logEnergy ν
  let δ : ℝ := (L-b)/4
  have hδ : 0<δ := by dsimp [δ,L]; linarith
  have hkT := correctedEnergy_tendsto ν hi hc
  obtain ⟨k,hk⟩ := (hkT.eventually (Iio_mem_nhds (show logEnergy ν<logEnergy ν+δ/4 by linarith))).exists
  let U : Set (ProbabilityMeasure (UN 1)) := G∩{P' | L-δ<
    (∫ u,V u ∂P'.toMeasure)+correctedEnergy P'.toMeasure P'.toMeasure k}
  have hU : IsOpen U := hG.inter (isOpen_lt continuous_const
    ((ProbabilityMeasure.continuous_integral_continuousMap V).add (correctedEnergy_continuous k)))
  have hPU : P∈U := by
    refine ⟨hP,?_⟩
    change L-δ<(∫ u,V u ∂ν)+correctedEnergy ν ν k
    dsimp [L]
    linarith [correctedEnergy_ge ν hi hc k]
  have ht := empiricalProb_open_bad_tendsto P hU hPU
  let M := max 1 ‖(⟨ρ,hρ⟩ : C(UN 1,ℝ))‖
  have hM : 0<M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMbd (u : UN 1) : ρ u≤M := ((le_abs_self _).trans
    (ContinuousMap.norm_coe_le_norm ⟨ρ,hρ⟩ u)).trans (le_max_right _ _)
  have hdiag := (tendsto_const_div_atTop_nhds_zero_nat (correctedDiagonal k)).comp
    ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  have hscale := (tendsto_const_div_atTop_nhds_zero_nat (Real.log M+Real.log 2)).comp
    ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (0:ℝ≥0∞)<1/4 by norm_num)),
    hdiag.eventually (Iio_mem_nhds hδ),hscale.eventually (Iio_mem_nhds hδ)] with n hbad hdi hs
  let N := n+1
  let μ := circleProduct ν N
  let A : Set (FullTorus N) := {z | empiricalProb z∈U}
  let B : Set (FullTorus N) := {z | δ≤pairCostCorrection k z}
  let E := A∩Bᶜ
  let H : Set (FullTorus N) := {z | empiricalProb z∈G}
  have hA : MeasurableSet A := (hU.preimage continuous_empiricalProb).measurableSet
  have hB : NullMeasurableSet B μ :=
    (pairCostCorrection_integrable ν hi hc N k).aemeasurable.nullMeasurable measurableSet_Ici
  have hE : NullMeasurableSet E μ := hA.nullMeasurableSet.inter hB.compl
  have hBbad : μ B≤1/4 := by
    have hp := pairCostCorrection_bad_le ν hi hc N k hδ
    have hx : (correctedEnergy ν ν k-logEnergy ν)/δ≤1/4 := by
      apply (div_le_iff₀ hδ).2
      linarith
    exact hp.trans ((ENNReal.ofReal_le_ofReal hx).trans (by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]; norm_num))
  have hAabad : μ Aᶜ≤1/4 := hbad.le
  have hprob : (1:ℝ)/2≤μ.real E := small_badSets_large_good μ hA.nullMeasurableSet hB hAabad hBbad
  have hN : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by dsimp [N]; omega)
  have hweight (z : FullTorus N) (hz : z∈E) (hinj : Function.Injective z) :
      Real.exp ((N:ℝ)^2*(b+δ))≤rawLogGasWeight N V z := by
    rw [rawLogGasWeight_of_injective V hinj,Real.exp_le_exp,mul_comm]
    apply (le_div_iff₀ (sq_pos_of_pos hN)).1
    rw [action_corrected_eq V k z]
    have hzU : empiricalProb z∈U := hz.1
    have hzR : L-δ<(∫ u,V u ∂circleEmpirical z)+
        correctedEnergy (circleEmpirical z) (circleEmpirical z) k := hzU.2
    have hzC : pairCostCorrection k z<δ := lt_of_not_ge hz.2
    change correctedDiagonal k/(N:ℝ)<δ at hdi
    dsimp [δ] at hzR hzC hdi ⊢
    linarith
  have hSub : E⊆H := fun z hz => (show empiricalProb z∈U from hz.1).1
  have hGint : Integrable (rawLogGasWeight N V) μ :=
    (continuous_rawLogGasWeight N V.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF : (1/2:ℝ)*Real.exp ((N:ℝ)^2*(b+δ))≤
      M^N*restrictedRawPartition N V G := calc
    _ ≤ μ.real E*Real.exp ((N:ℝ)^2*(b+δ)) :=
      mul_le_mul_of_nonneg_right hprob (Real.exp_pos _).le
    _ = ∫ _ in E, Real.exp ((N:ℝ)^2*(b+δ)) ∂μ := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ z in E, rawLogGasWeight N V z ∂μ := by
      apply integral_mono_ae (integrable_const _) hGint.integrableOn
      filter_upwards [ae_restrict_mem₀ hE,ae_restrict_of_ae
        (circleProduct_ae_injective ν N)] with z hz hi
      exact hweight z hz hi
    _ ≤ ∫ z in H, rawLogGasWeight N V z ∂μ :=
      integral_mono_measure (Measure.restrict_mono hSub le_rfl)
        (ae_of_all _ (rawLogGasWeight_nonneg N V)) hGint.integrableOn
    _ ≤ _ := rawIntegral_domination hM hMbd N V G
  have hscale' : (N:ℝ)*Real.log M+Real.log 2≤(N:ℝ)^2*δ := by
    change (Real.log M+Real.log 2)/(N:ℝ)<δ at hs
    have h1 := (div_lt_iff₀ hN).1 hs
    have h2 := mul_le_mul_of_nonneg_left h1.le hN.le
    have h3 := mul_le_mul_of_nonneg_right hN1 (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    nlinarith
  have hleft : Real.exp ((N:ℝ)*Real.log M)=M^N := by
    rw [Real.exp_nat_mul,Real.exp_log hM]
  have hright : Real.exp (-Real.log 2)=1/2 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),one_div]
  have hpow : M^N*Real.exp ((N:ℝ)^2*b)≤(1/2:ℝ)*Real.exp ((N:ℝ)^2*(b+δ)) := by
    rw [←hleft,←hright,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith
  exact le_of_mul_le_mul_left (hpow.trans hF) (pow_pos hM N)

/-- Lower estimate for any (possibly singular) finite-cost probability.
Fejér smoothing approximates in the actual weak topology without
increasing the logarithmic cost. -/
theorem eventually_restrictedRawPartition_lower (V : C(UN 1,ℝ))
    {G : Set (ProbabilityMeasure (UN 1))} (hG : IsOpen G)
    (P : ProbabilityMeasure (UN 1)) (hP : P∈G) {a : ℝ}
    (ha : unitaryCost V P<ENNReal.ofReal a) :
    ∀ᶠ n : ℕ in atTop, Real.exp (((n+1:ℕ):ℝ)^2*(Real.log 3+‖V‖-a))≤
      restrictedRawPartition (n+1) V G := by
  obtain ⟨m,hm⟩ := (eventually_smoothProb_mem V P hG hP ha).exists
  let ρ := smoothCircleWeight P.toMeasure m
  have hρ := continuous_smoothCircleWeight P.toMeasure m
  have hn := smoothCircleWeight_nonneg P.toMeasure m
  have hmean := integral_smoothCircleWeight P.toMeasure m
  have hi := integrable_smoothCircle_log P.toMeasure m
  have hc : Continuous (logPotential (smoothCircle P.toMeasure m)) :=
    weightedPotential_continuous hρ hn hmean
  let : NullSingletonClass (smoothProb P m).toMeasure := instSmoothCircleNullSingleton P.toMeasure m
  rw [unitaryCost_of_continuous_potential V (smoothProb P m) hi hc] at hm
  have hb : Real.log 3+‖V‖-a<(∫ u,V u ∂circleWeightedHaar ρ)+
      logEnergy (circleWeightedHaar ρ) := by
    have hh := (ENNReal.ofReal_lt_ofReal_iff'.mp hm.2).1
    change Real.log 3+‖V‖-((∫ u,V u ∂circleWeightedHaar ρ)+
      logEnergy (circleWeightedHaar ρ))<a at hh
    linarith
  exact eventually_restrictedRawPartition_lower_smooth hρ hn hmean V hG hm.1 hb

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

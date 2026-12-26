/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogGasProduct
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogEnergySmoothing
public import Mathlib.Analysis.Convex.Integral

/-! # Finite circular logarithmic-gas bounds

The partition function is the actual Vandermonde-squared integral on
the Haar torus. Upper bounds use the corrected empirical logarithmic
energy, lower bounds use Jensen on genuine independent samples with
bounded Haar density.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set Matrix
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open UnitaryWeylIntegration

def logEnergy (ν : Measure (UN 1)) : ℝ := ∫ u, logPotential ν u ∂ν

def correctedEnergy (μ ν : Measure (UN 1)) (n : ℕ) : ℝ :=
  ∫ u, correctedPotential ν n u ∂μ

theorem correctedEnergy_eq (μ ν : Measure (UN 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) :
    correctedEnergy μ ν n=regularEnergy μ ν (radialParameter n)-Real.log (radialParameter n)/2 := by
  unfold correctedEnergy regularEnergy
  simp_rw [correctedPotential_eq]
  rw [integral_sub ((continuous_regularPotential ν (radialParameter_pos n).le
    (radialParameter_lt_one n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _)]
  simp

theorem correctedEnergy_negative (μ ν : Measure (UN 1)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (n : ℕ) : correctedEnergy μ μ n≤2*correctedEnergy μ ν n-correctedEnergy ν ν n := by
  simp_rw [correctedEnergy_eq]
  linarith [regularEnergy_negative μ ν (radialParameter_pos n).le (radialParameter_lt_one n)]

theorem correctedPotential_ge (ν : Measure (UN 1)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (n : ℕ) (u : UN 1) :
    logPotential ν u≤correctedPotential ν n u := by
  unfold logPotential correctedPotential
  apply integral_mono_ae (hi u) (integrable_correctedLogKernel ν n u)
  filter_upwards [ν.ae_ne u] with v hv
  exact circleLogKernel_le_corrected n hv.symm

theorem correctedEnergy_ge (ν : Measure (UN 1)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν)) (n : ℕ) :
    logEnergy ν≤correctedEnergy ν ν n := by
  unfold logEnergy correctedEnergy
  exact integral_mono (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_correctedPotential ν n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (correctedPotential_ge ν hi n)

def correctedDiagonal (n : ℕ) : ℝ := Real.log (1/(((n:ℝ)+1)*((n:ℝ)+2)))/2

theorem correctedLogKernel_diagonal (n : ℕ) (u : UN 1) : correctedLogKernel n u u=correctedDiagonal n := by
  rw [correctedLogKernel_eq,correctedDiagonal]
  simp

theorem correctedEnergy_empirical {N : ℕ} (z : FullTorus N) (n : ℕ) :
    correctedEnergy (circleEmpirical z) (circleEmpirical z) n =
      (N:ℝ)⁻¹^2*∑ i, ∑ j, correctedLogKernel n (z i) (z j) := by
  unfold correctedEnergy correctedPotential
  simp_rw [circleEmpirical_integral,← Finset.mul_sum]
  ring

theorem logPairSum_le_corrected {N : ℕ} [NeZero N] (z : FullTorus N)
    (hz : Function.Injective z) (n : ℕ) :
    logPairSum z/(N:ℝ)^2≤correctedEnergy (circleEmpirical z) (circleEmpirical z) n-
      correctedDiagonal n/N := by
  have h : logPairSum z≤∑ i, ∑ j ∈ Finset.univ.erase i, correctedLogKernel n (z i) (z j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j hj
    exact circleLogKernel_le_corrected n (fun h => (Finset.mem_erase.mp hj).1 (hz h).symm)
  have hd (i : Fin N) :
      (∑ j ∈ Finset.univ.erase i, correctedLogKernel n (z i) (z j)) =
        (∑ j, correctedLogKernel n (z i) (z j))-correctedDiagonal n := by
    have he := Finset.sum_erase_add Finset.univ (fun j => correctedLogKernel n (z i) (z j))
      (Finset.mem_univ i)
    rw [correctedLogKernel_diagonal] at he
    linarith
  simp_rw [hd,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [correctedEnergy_empirical]
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  rw [div_le_iff₀ (by positivity)]
  have he : ((N:ℝ)⁻¹^2*(∑ i,∑ j, correctedLogKernel n (z i) (z j))-
      correctedDiagonal n/N)*(N:ℝ)^2 =
      (∑ i,∑ j, correctedLogKernel n (z i) (z j))-N*correctedDiagonal n := by
    field_simp
  rwa [he]

/-- Logarithm of the unnormalized joint density away from collisions. -/
def logGasAction (N : ℕ) (V : UN 1 → ℝ) (z : FullTorus N) : ℝ :=
  (N:ℝ)*∑ i, V (z i) + logPairSum z

/-- Actual unnormalized circular log-gas Gibbs weight. -/
def rawLogGasWeight (N : ℕ) (V : UN 1 → ℝ) (z : FullTorus N) : ℝ :=
  Real.exp ((N:ℝ)*∑ i, V (z i))*‖(Matrix.vandermonde (fun i => un1Entry (z i))).det‖^2

theorem rawLogGasWeight_nonneg (N : ℕ) (V : UN 1 → ℝ) (z : FullTorus N) :
    0≤rawLogGasWeight N V z := by unfold rawLogGasWeight; positivity

theorem continuous_rawLogGasWeight (N : ℕ) {V : UN 1 → ℝ} (hV : Continuous V) :
    Continuous (rawLogGasWeight N V) := by
  have hc : Continuous (fun z : FullTorus N => ‖(Matrix.vandermonde (fun i => un1Entry (z i))).det‖^2) := by
    have he : (fun z : FullTorus N => ‖(Matrix.vandermonde (fun i => un1Entry (z i))).det‖^2) =
        fun z => cueDensity N z*(N.factorial:ℝ) := by
      funext z
      unfold cueDensity
      exact (div_mul_cancel₀ _ (by positivity)).symm
    rw [he]
    exact continuous_cueDensity.mul continuous_const
  exact (Real.continuous_exp.comp (continuous_const.mul
    (continuous_finsetSum _ (fun i _ => hV.comp (continuous_apply i))))).mul hc

theorem rawLogGasWeight_of_injective {N : ℕ} (V : UN 1 → ℝ) {z : FullTorus N}
    (hz : Function.Injective z) : rawLogGasWeight N V z=Real.exp (logGasAction N V z) := by
  have hn : (Matrix.vandermonde (fun i => un1Entry (z i))).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (un1Entry_injective.comp hz)
  unfold rawLogGasWeight logGasAction
  rw [Real.exp_add,← vandermonde_logPairSum hz,Real.exp_log (pow_pos (norm_pos_iff.mpr hn) 2)]

theorem rawLogGasWeight_of_not_injective {N : ℕ} (V : UN 1 → ℝ) {z : FullTorus N}
    (hz : ¬Function.Injective z) : rawLogGasWeight N V z=0 := by
  have h : ¬Function.Injective (fun i => un1Entry (z i)) := fun he => hz (fun _ _ hij => he (congrArg un1Entry hij))
  have hn : (Matrix.vandermonde (fun i => un1Entry (z i))).det=0 := by
    by_contra hh
    exact h (Matrix.det_vandermonde_ne_zero_iff.mp hh)
  simp [rawLogGasWeight,hn]

def rawLogGasPartition (N : ℕ) (V : UN 1 → ℝ) : ℝ :=
  ∫ z, rawLogGasWeight N V z ∂fullHaar N

def rawLogGasFreeEnergy (N : ℕ) (V : UN 1 → ℝ) : ℝ :=
  Real.log (rawLogGasPartition N V)/(N:ℝ)^2

theorem rawLogGasPartition_pos (N : ℕ) {V : UN 1 → ℝ} (hV : Continuous V) :
    0<rawLogGasPartition N V := by
  have hi := (continuous_rawLogGasWeight N hV).integrable_of_hasCompactSupport
    (μ:=fullHaar N) (HasCompactSupport.of_compactSpace _)
  have he : rawLogGasWeight N V =ᵐ[fullHaar N] fun z => Real.exp (logGasAction N V z) := by
    filter_upwards [circleProduct_ae_injective (unHaar 1) N] with z hz
    exact rawLogGasWeight_of_injective V hz
  unfold rawLogGasPartition
  rw [integral_congr_ae he]
  exact integral_exp_pos (hi.congr he)

theorem logGasAction_empirical {N : ℕ} [NeZero N] (V : UN 1 → ℝ) (z : FullTorus N) :
    logGasAction N V z/(N:ℝ)^2=
      (∫ u, V u ∂circleEmpirical z)+logPairSum z/(N:ℝ)^2 := by
  rw [circleEmpirical_integral,logGasAction]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp

theorem rawLogGasFreeEnergy_upper (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) {V : UN 1→ℝ} (hV : Continuous V)
    (C ε : ℝ) (n : ℕ)
    (hb : ∀ u, V u+2*logPotential ν u≤C)
    (happrox : ∀ u, correctedPotential ν n u≤logPotential ν u+ε)
    (N : ℕ) [NeZero N] :
    rawLogGasFreeEnergy N V≤C-logEnergy ν+2*ε-correctedDiagonal n/N := by
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  let B := C-logEnergy ν+2*ε-correctedDiagonal n/N
  have haction (z : FullTorus N) (hz : Function.Injective z) :
      logGasAction N V z/(N:ℝ)^2≤B := by
    rw [logGasAction_empirical]
    let μ := circleEmpirical z
    have hpair := logPairSum_le_corrected z hz n
    have hneg := correctedEnergy_negative μ ν n
    have hEn := correctedEnergy_ge ν hi hc n
    have hInt : (∫ u, V u+2*correctedPotential ν n u ∂μ)≤C+2*ε := by
      rw [← show (∫ _ : UN 1, C+2*ε ∂μ)=C+2*ε by simp]
      apply integral_mono ((hV.add (continuous_const.mul (continuous_correctedPotential ν n))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)
      intro u
      change V u+2*correctedPotential ν n u≤C+2*ε
      linarith [hb u,happrox u]
    have hvi : Integrable V μ := hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hci : Integrable (fun u => 2*correctedPotential ν n u) μ :=
      (continuous_const.mul (continuous_correctedPotential ν n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_add hvi hci,integral_const_mul] at hInt
    change (∫ u, V u ∂μ)+2*correctedEnergy μ ν n≤_ at hInt
    change logPairSum z/(N:ℝ)^2≤correctedEnergy μ μ n-correctedDiagonal n/N at hpair
    change (∫ u, V u ∂μ)+logPairSum z/(N:ℝ)^2≤B
    dsimp [B]
    linarith
  have hw (z : FullTorus N) : rawLogGasWeight N V z≤Real.exp ((N:ℝ)^2*B) := by
    by_cases hz : Function.Injective z
    · rw [rawLogGasWeight_of_injective V hz,Real.exp_le_exp]
      have hh := (div_le_iff₀ (show 0<(N:ℝ)^2 by positivity)).mp (haction z hz)
      linarith [mul_comm B ((N:ℝ)^2)]
    · rw [rawLogGasWeight_of_not_injective V hz]
      exact (Real.exp_pos _).le
  have hZ : rawLogGasPartition N V≤Real.exp ((N:ℝ)^2*B) := by
    unfold rawLogGasPartition
    rw [← show (∫ _ : FullTorus N, Real.exp ((N:ℝ)^2*B) ∂fullHaar N)=
        Real.exp ((N:ℝ)^2*B) by simp]
    exact integral_mono ((continuous_rawLogGasWeight N hV).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _) hw
  have hlog := Real.log_le_log (rawLogGasPartition_pos N hV) hZ
  rw [Real.log_exp] at hlog
  unfold rawLogGasFreeEnergy
  apply (div_le_iff₀ (by positivity : 0<(N:ℝ)^2)).2
  exact hlog.trans_eq (mul_comm _ _)

theorem circleProduct_fieldIntegral (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    {V : UN 1→ℝ} (hV : Continuous V) (N : ℕ) :
    (∫ z : FullTorus N, ∑ i, V (z i) ∂circleProduct ν N)=(N:ℝ)*(∫ u,V u ∂ν) := by
  rw [integral_finsetSum]
  · have h (i : Fin N) : (∫ z : FullTorus N, V (z i) ∂circleProduct ν N)=∫ u,V u ∂ν := by
      have he := circleProduct_eval ν i
      calc _ = ∫ u,V u ∂Measure.map (fun z : FullTorus N => z i) (circleProduct ν N) :=
            (integral_map he.measurable.aemeasurable hV.aestronglyMeasurable).symm
        _ = _ := by rw [he.map_eq]
    simp_rw [h]
    simp
  · intro i _
    exact (circleProduct_eval ν i).integrable_comp_of_integrable
      (hV.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem logGasAction_integrable (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν))
    {V : UN 1→ℝ} (hV : Continuous V) (N : ℕ) :
    Integrable (logGasAction N V) (circleProduct ν N) := by
  unfold logGasAction
  exact ((continuous_const.mul (continuous_finsetSum _ (fun i _ => hV.comp
    (continuous_apply i)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).add
      (circleProduct_logPairSum_integrable ν hi hc N)

theorem logGasAction_integral (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν))
    {V : UN 1→ℝ} (hV : Continuous V) (N : ℕ) :
    (∫ z, logGasAction N V z ∂circleProduct ν N)=
      (N:ℝ)^2*(∫ u,V u ∂ν)+(N:ℝ)*(N-1:ℕ)*logEnergy ν := by
  unfold logGasAction logEnergy
  have hf : Integrable (fun z : FullTorus N => (N:ℝ)*∑ i, V (z i)) (circleProduct ν N) :=
    (continuous_const.mul (continuous_finsetSum _ (fun i _ => hV.comp (continuous_apply i)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hf (circleProduct_logPairSum_integrable ν hi hc N),integral_const_mul,
    circleProduct_fieldIntegral ν hV, circleProduct_logPairSum_integral ν hi hc N]
  ring

theorem rawLogGasFreeEnergy_lower {ρ : UN 1→ℝ} (hρ : Continuous ρ) (hn : ∀ u, 0≤ρ u)
    (hmean : (∫ u, ρ u ∂unHaar 1)=1) (M : ℝ) (hM : 0<M) (hbound : ∀ u, ρ u≤M)
    (hc : Continuous (logPotential (circleWeightedHaar ρ)))
    {V : UN 1→ℝ} (hV : Continuous V) (N : ℕ) [NeZero N] :
    (∫ u,V u ∂circleWeightedHaar ρ)+logEnergy (circleWeightedHaar ρ)-
      (logEnergy (circleWeightedHaar ρ)+Real.log M)/N≤rawLogGasFreeEnergy N V := by
  let ν := circleWeightedHaar ρ
  let : IsProbabilityMeasure ν := circleWeightedHaar_probability hρ hn hmean
  have hi (u : UN 1) : Integrable (circleLogKernel u) ν :=
    integrable_circleWeightedHaar hρ hn (integrable_circleLogKernel_haar u)
  have hG : Integrable (rawLogGasWeight N V) (circleProduct ν N) :=
    (continuous_rawLogGasWeight N hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : rawLogGasWeight N V =ᵐ[circleProduct ν N] fun z => Real.exp (logGasAction N V z) := by
    filter_upwards [circleProduct_ae_injective ν N] with z hz
    exact rawLogGasWeight_of_injective V hz
  have hJ := convexOn_exp.map_integral_le (Real.continuous_exp.continuousOn) isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) (logGasAction_integrable ν hi hc hV N) (hG.congr he)
  have hDom := circleProduct_domination (ρ:=ρ) M hbound N
  have hH : Integrable (rawLogGasWeight N V) (fullHaar N) :=
    (continuous_rawLogGasWeight N hV).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD := integral_mono_measure hDom (ae_of_all _ (rawLogGasWeight_nonneg N V))
    (hH.smul_measure (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  rw [integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal hM.le,smul_eq_mul] at hD
  change (∫ z, rawLogGasWeight N V z ∂circleProduct ν N)≤M^N*rawLogGasPartition N V at hD
  rw [← integral_congr_ae he] at hJ
  have hlog := Real.log_le_log (Real.exp_pos _) (hJ.trans hD)
  rw [Real.log_exp,Real.log_mul (pow_ne_zero _ hM.ne') (rawLogGasPartition_pos N hV).ne',
    Real.log_pow,logGasAction_integral ν hi hc hV N] at hlog
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  unfold rawLogGasFreeEnergy
  apply (le_div_iff₀ (by positivity : 0<(N:ℝ)^2)).2
  have hnum : ((N-1:ℕ):ℝ)=N-1 := by rw [Nat.cast_sub (NeZero.pos N),Nat.cast_one]
  rw [hnum] at hlog
  change ((∫ u,V u ∂ν)+logEnergy ν-(logEnergy ν+Real.log M)/N)*(N:ℝ)^2≤_
  have hcalc : ((∫ u,V u ∂ν)+logEnergy ν-(logEnergy ν+Real.log M)/N)*(N:ℝ)^2 =
      (N:ℝ)^2*(∫ u,V u ∂ν)+(N:ℝ)*(N-1)*logEnergy ν-N*Real.log M := by
    field_simp
    ring
  rw [hcalc]
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

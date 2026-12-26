/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogGasPartition

/-! # Circular logarithmic-gas variational limit

An atomless equilibrium probability with continuous logarithmic
potential and the variational equality on its support determines the
large-N logarithm of the exact Haar-torus partition integral.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open Finset MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

theorem rawLogGasFreeEnergy_tendsto (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) {V : UN 1 → ℝ} (hV : Continuous V) (C : ℝ)
    (hb : ∀ u, V u+2*logPotential ν u≤C)
    (heq : ∀ᵐ u ∂ν, V u+2*logPotential ν u=C) :
    Tendsto (fun N => rawLogGasFreeEnergy N V) atTop
      (𝓝 ((∫ u,V u ∂ν)+logEnergy ν)) := by
  let L := (∫ u,V u ∂ν)+logEnergy ν
  have hC : C-logEnergy ν=L := by
    have h := integral_congr_ae heq
    have hv := hV.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
    have hu : Integrable (fun u => 2*logPotential ν u) ν :=
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    rw [integral_add hv hu,integral_const_mul,integral_const] at h
    simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
    change (∫ u,V u ∂ν)+2*logEnergy ν=C at h
    dsimp [L]
    linarith
  change Tendsto (fun N => rawLogGasFreeEnergy N V) atTop (𝓝 L)
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (L-a)/3
    have hε : 0<ε := by dsimp [ε]; linarith
    have ht := (smoothCircle_tendsto ν hV).add (logEnergy_smooth_tendsto ν hi hc)
    change Tendsto (fun m => (∫ u,V u ∂smoothCircle ν m)+logEnergy (smoothCircle ν m)) atTop (𝓝 L) at ht
    obtain ⟨m,hm⟩ := (ht.eventually (Ioi_mem_nhds (show a+ε<L by dsimp [ε]; linarith))).exists
    let ρ := smoothCircleWeight ν m
    have hρ : Continuous ρ := continuous_smoothCircleWeight ν m
    let M := 1+‖(⟨ρ,hρ⟩ : C(UN 1,ℝ))‖
    have hM : 0<M := by dsimp [M]; positivity
    have hbM (u : UN 1) : ρ u≤M := by
      have hh := (le_abs_self (ρ u)).trans (ContinuousMap.norm_coe_le_norm ⟨ρ,hρ⟩ u)
      dsimp [M]
      linarith
    have hd := tendsto_const_div_atTop_nhds_zero_nat (logEnergy (smoothCircle ν m)+Real.log M)
    filter_upwards [eventually_ge_atTop (1:ℕ),hd.eventually (Iio_mem_nhds hε)] with N hN hD
    let : NeZero N := ⟨by omega⟩
    have h := rawLogGasFreeEnergy_lower hρ (smoothCircleWeight_nonneg ν m)
      (integral_smoothCircleWeight ν m) M hM hbM
      (continuous_logPotential_smooth ν hi hc m) hV N
    change a+ε<(∫ u,V u ∂smoothCircle ν m)+logEnergy (smoothCircle ν m) at hm
    change (logEnergy (smoothCircle ν m)+Real.log M)/(N:ℝ)<ε at hD
    change (∫ u,V u ∂smoothCircle ν m)+logEnergy (smoothCircle ν m)-
      (logEnergy (smoothCircle ν m)+Real.log M)/(N:ℝ)≤rawLogGasFreeEnergy N V at h
    linarith
  · intro b hb'
    let ε := (b-L)/4
    have hε : 0<ε := by dsimp [ε]; linarith
    have hu := correctedPotential_tendstoUniformly ν hi hc
    rw [Metric.tendstoUniformly_iff] at hu
    obtain ⟨n,hn⟩ := (hu ε hε).exists
    have hn' (u : UN 1) : correctedPotential ν n u≤logPotential ν u+ε := by
      have h := hn u
      rw [Real.dist_eq,abs_lt] at h
      linarith [h.1]
    have hd := tendsto_const_div_atTop_nhds_zero_nat (correctedDiagonal n)
    filter_upwards [eventually_ge_atTop (1:ℕ),hd.eventually (Ioi_mem_nhds (show -ε<0 by linarith))]
      with N hN hD
    let : NeZero N := ⟨by omega⟩
    have h := rawLogGasFreeEnergy_upper ν hi hc hV C ε n hb hn' N
    rw [hC] at h
    change -ε<correctedDiagonal n/(N:ℝ) at hD
    dsimp [ε] at h hD
    linarith

/-- The normalized torus log-gas partition integral (the actual
Vandermonde joint density has the factor 1/N!). -/
def logGasPartition (N : ℕ) (V : UN 1 → ℝ) : ℝ :=
  rawLogGasPartition N V/N.factorial

def logGasFreeEnergy (N : ℕ) (V : UN 1 → ℝ) : ℝ :=
  Real.log (logGasPartition N V)/(N:ℝ)^2

theorem logGasFreeEnergy_eq (N : ℕ) {V : UN 1→ℝ} (hV : Continuous V) :
    logGasFreeEnergy N V=rawLogGasFreeEnergy N V-Real.log (N.factorial:ℝ)/(N:ℝ)^2 := by
  rw [logGasFreeEnergy,logGasPartition,Real.log_div (rawLogGasPartition_pos N hV).ne'
    (by positivity),rawLogGasFreeEnergy,sub_div]

theorem log_factorial_div_square_tendsto :
    Tendsto (fun N : ℕ => Real.log (N.factorial:ℝ)/(N:ℝ)^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun N : ℕ => Real.log (N:ℝ)/(N:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall (fun N => by
    have hh : (1:ℝ)≤N.factorial := by exact_mod_cast Nat.factorial_pos N
    exact div_nonneg (Real.log_nonneg hh) (by positivity))) _ ht
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have hp : 0<(N:ℝ) := by exact_mod_cast hN
  have h := Real.log_le_log (show 0<(N.factorial:ℝ) by positivity)
    (show (N.factorial:ℝ)≤(N:ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
  rw [Real.log_pow] at h
  calc Real.log (N.factorial:ℝ)/(N:ℝ)^2≤((N:ℝ)*Real.log N)/(N:ℝ)^2 :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by field_simp

/-- The exact circular log-gas variational limit. -/
theorem logGasFreeEnergy_tendsto (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) {V : UN 1 → ℝ} (hV : Continuous V) (C : ℝ)
    (hb : ∀ u, V u+2*logPotential ν u≤C)
    (heq : ∀ᵐ u ∂ν, V u+2*logPotential ν u=C) :
    Tendsto (fun N => logGasFreeEnergy N V) atTop
      (𝓝 ((∫ u,V u ∂ν)+logEnergy ν)) := by
  have ht := (rawLogGasFreeEnergy_tendsto ν hi hc hV C hb heq).sub
    log_factorial_div_square_tendsto
  simpa only [logGasFreeEnergy_eq _ hV,sub_zero] using ht

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

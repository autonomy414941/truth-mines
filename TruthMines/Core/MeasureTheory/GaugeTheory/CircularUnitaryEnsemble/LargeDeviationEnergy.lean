/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LogGasLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! # Extended logarithmic energy and its continuous monotone approximation on weak probability measures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Topology ENNReal BigOperators
open Set Filter MeasureTheory Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

def correctedCostKernel (n : ℕ) (p : UN 1 × UN 1) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 3-correctedLogKernel n p.1 p.2)

def trueCostKernel (p : UN 1 × UN 1) : ℝ≥0∞ :=
  if p.1=p.2 then ⊤ else ENNReal.ofReal (Real.log 3-circleLogKernel p.1 p.2)

theorem correctedCostKernel_monotone (p : UN 1 × UN 1) :
    Monotone (fun n => correctedCostKernel n p) := by
  intro i j hij
  exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (correctedLogKernel_antitone p.1 p.2 hij) _)

theorem diagonalCost_tendsto : Tendsto (fun n => ENNReal.ofReal
    (Real.log 3-correctedDiagonal n)) atTop (𝓝 ⊤) := by
  apply ENNReal.tendsto_ofReal_nhds_top.mpr
  have h : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/2) atTop atTop := by
    have h := Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def,div_eq_mul_inv,mul_comm] using
      h.const_mul_atTop (show (0:ℝ)<2⁻¹ by norm_num)
  refine tendsto_atTop_mono (fun n => ?_) h
  unfold correctedDiagonal
  rw [one_div,Real.log_inv,Real.log_mul (by positivity) (by positivity)]
  have h2 : 0≤Real.log ((n:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have h3 : 0≤Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

theorem correctedCostKernel_iSup (p : UN 1 × UN 1) :
    (⨆ n, correctedCostKernel n p)=trueCostKernel p := by
  have h := tendsto_atTop_iSup (correctedCostKernel_monotone p)
  apply tendsto_nhds_unique h
  by_cases hp : p.1=p.2
  · rw [trueCostKernel,ite_eq_left hp]
    have he (n : ℕ) : correctedLogKernel n p.1 p.2 = correctedDiagonal n := by
      rw [hp,correctedLogKernel_diagonal]
    simpa [correctedCostKernel,he] using diagonalCost_tendsto
  · rw [trueCostKernel,ite_eq_right hp]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.sub (correctedLogKernel_tendsto hp))

def trueCost (ν : Measure (UN 1)) : ℝ≥0∞ :=
  ∫⁻ p, trueCostKernel p ∂ν.prod ν

def correctedCost (ν : Measure (UN 1)) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log 3-correctedEnergy ν ν n)

theorem correctedCost_integral (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (n : ℕ) :
    (∫⁻ p, correctedCostKernel n p ∂ν.prod ν)=correctedCost ν n := by
  have hc := continuous_correctedLogKernel n
  have hi : Integrable (fun p : UN 1 × UN 1 => correctedLogKernel n p.1 p.2) (ν.prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold correctedCostKernel correctedCost correctedEnergy correctedPotential
  have hif : Integrable (fun p : UN 1 × UN 1 => Real.log 3-correctedLogKernel n p.1 p.2) (ν.prod ν) :=
    (integrable_const _).sub hi
  rw [← ofReal_integral_eq_lintegral_ofReal hif
    (ae_of_all _ (fun p => sub_nonneg.mpr (correctedLogKernel_le n p.1 p.2))),
    integral_sub (integrable_const _) hi,integral_prod _ hi]
  simp

theorem trueCost_eq_iSup (ν : Measure (UN 1)) [IsProbabilityMeasure ν] :
    trueCost ν=⨆ n, correctedCost ν n := by
  unfold trueCost
  simp_rw [← correctedCostKernel_iSup]
  have hm (n : ℕ) : Measurable (correctedCostKernel n) := ENNReal.measurable_ofReal.comp
    (continuous_const.sub (continuous_correctedLogKernel n)).measurable
  rw [lintegral_iSup hm]
  · simp_rw [correctedCost_integral]
  · intro i j hij p
    exact correctedCostKernel_monotone p hij

theorem correctedEnergy_continuous (n : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (UN 1) => correctedEnergy ν.toMeasure ν.toMeasure n) := by
  have h := ProbabilityMeasure.continuous_prod.comp
    (continuous_id.prodMk continuous_id : Continuous (fun ν : ProbabilityMeasure (UN 1) => (ν,ν)))
  have hf := ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_correctedLogKernel n⟩ : C(UN 1 × UN 1,ℝ))
  have hh := hf.comp h
  have he : (fun ν : ProbabilityMeasure (UN 1) => ∫ p, correctedLogKernel n p.1 p.2 ∂(ν.prod ν).toMeasure) =
      fun ν => correctedEnergy ν.toMeasure ν.toMeasure n := by
    funext ν
    rw [ProbabilityMeasure.toMeasure_prod,integral_prod]
    · rfl
    · exact (continuous_correctedLogKernel n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← he]
  exact hh

theorem correctedCost_continuous (n : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (UN 1) => correctedCost ν.toMeasure n) :=
  ENNReal.continuous_ofReal.comp (continuous_const.sub (correctedEnergy_continuous n))

theorem correctedCost_monotone (ν : Measure (UN 1)) [IsProbabilityMeasure ν] :
    Monotone (correctedCost ν) := by
  intro i j hij
  rw [← correctedCost_integral,← correctedCost_integral]
  exact lintegral_mono (fun p => correctedCostKernel_monotone p hij)

theorem correctedEnergy_le_log_three (ν : Measure (UN 1)) [IsProbabilityMeasure ν] (n : ℕ) :
    correctedEnergy ν ν n ≤ Real.log 3 := by
  have hp (u : UN 1) : correctedPotential ν n u≤Real.log 3 := by
    unfold correctedPotential
    calc
      _ ≤ ∫ _ : UN 1, Real.log 3 ∂ν := integral_mono
        (integrable_correctedLogKernel ν n u) (integrable_const _) (correctedLogKernel_le n u)
      _ = _ := by simp
  unfold correctedEnergy
  calc
    _ ≤ ∫ _ : UN 1, Real.log 3 ∂ν := integral_mono
      ((continuous_correctedPotential ν n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) hp
    _ = _ := by simp

theorem correctedEnergy_tendsto (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) :
    Tendsto (correctedEnergy ν ν) atTop (𝓝 (logEnergy ν)) := by
  have hu := correctedPotential_tendstoUniformly ν hi hc
  rw [Metric.tendsto_nhds]
  rw [Metric.tendstoUniformly_iff] at hu
  intro ε hε
  filter_upwards [hu (ε/2) (by linarith)] with n hn
  unfold correctedEnergy logEnergy
  rw [dist_eq_norm,← integral_sub
    ((continuous_correctedPotential ν n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hb : ∀ u, ‖correctedPotential ν n u-logPotential ν u‖≤ε/2 := fun u => by
    simpa only [dist_comm (logPotential ν u) (correctedPotential ν n u),dist_eq_norm] using (hn u).le
  exact lt_of_le_of_lt (by simpa [measureReal_def] using
    norm_integral_le_of_norm_le_const (μ:=ν) (ae_of_all _ hb)) (by linarith)

theorem trueCost_eq_of_continuous_potential (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) :
    trueCost ν=ENNReal.ofReal (Real.log 3-logEnergy ν) := by
  rw [trueCost_eq_iSup]
  have ht := tendsto_atTop_iSup (correctedCost_monotone ν)
  exact tendsto_nhds_unique ht ((ENNReal.continuous_ofReal.tendsto _).comp
    (tendsto_const_nhds.sub (correctedEnergy_tendsto ν hi hc)))

/-- A shift of the standard logarithmic energy minus external field energy
to a nonnegative extended-real functional. In particular atoms have infinite
logarithmic cost, rather than the real-valued convention `log 0 = 0`. -/
def fieldCost (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖V‖-∫ u, V u ∂ν.toMeasure)

def unitaryCost (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1)) : ℝ≥0∞ :=
  trueCost ν.toMeasure+fieldCost V ν

def unitaryCostApprox (V : C(UN 1,ℝ)) (n : ℕ) (ν : ProbabilityMeasure (UN 1)) : ℝ≥0∞ :=
  correctedCost ν.toMeasure n+fieldCost V ν

theorem fieldIntegral_le_norm (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1)) :
    (∫ u, V u ∂ν.toMeasure)≤‖V‖ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const
    (μ:=ν.toMeasure) (ae_of_all _ (ContinuousMap.norm_coe_le_norm V))

theorem continuous_unitaryCostApprox (V : C(UN 1,ℝ)) (n : ℕ) :
    Continuous (unitaryCostApprox V n) :=
  (correctedCost_continuous n).add (ENNReal.continuous_ofReal.comp
    (continuous_const.sub (ProbabilityMeasure.continuous_integral_continuousMap V)))

theorem unitaryCostApprox_monotone (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1)) :
    Monotone (fun n => unitaryCostApprox V n ν) := by
  intro i j hij
  exact add_le_add (correctedCost_monotone ν.toMeasure hij) le_rfl

theorem unitaryCost_eq_iSup (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1)) :
    unitaryCost V ν=⨆ n, unitaryCostApprox V n ν := by
  unfold unitaryCost
  rw [trueCost_eq_iSup]
  exact tendsto_nhds_unique ((tendsto_atTop_iSup (correctedCost_monotone ν.toMeasure)).add
    tendsto_const_nhds) (tendsto_atTop_iSup (unitaryCostApprox_monotone V ν))

theorem unitaryCostApprox_toReal (V : C(UN 1,ℝ)) (n : ℕ) (ν : ProbabilityMeasure (UN 1)) :
    (unitaryCostApprox V n ν).toReal=Real.log 3+‖V‖-
      ((∫ u, V u ∂ν.toMeasure)+correctedEnergy ν.toMeasure ν.toMeasure n) := by
  unfold unitaryCostApprox correctedCost fieldCost
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (correctedEnergy_le_log_three ν.toMeasure n)),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (fieldIntegral_le_norm V ν))]
  ring

theorem unitaryCost_of_continuous_potential (V : C(UN 1,ℝ)) (ν : ProbabilityMeasure (UN 1))
    [NullSingletonClass ν.toMeasure] (hi : ∀ u, Integrable (circleLogKernel u) ν.toMeasure)
    (hc : Continuous (logPotential ν.toMeasure)) :
    unitaryCost V ν = ENNReal.ofReal (Real.log 3+‖V‖-
      ((∫ u, V u ∂ν.toMeasure)+logEnergy ν.toMeasure)) := by
  unfold unitaryCost fieldCost
  rw [trueCost_eq_of_continuous_potential ν.toMeasure hi hc,← ENNReal.ofReal_add]
  · congr 1
    ring
  · exact sub_nonneg.mpr ((correctedEnergy_ge ν.toMeasure hi hc 0).trans
      (correctedEnergy_le_log_three ν.toMeasure 0))
  · exact sub_nonneg.mpr (fieldIntegral_le_norm V ν)

theorem unitaryCost_closed_sublevel (V : C(UN 1,ℝ)) (a : ℝ≥0∞) :
    IsClosed {ν | unitaryCost V ν ≤ a} := by
  have he : {ν | unitaryCost V ν≤a} = ⋂ n, {ν | unitaryCostApprox V n ν≤a} := by
    ext ν
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,unitaryCost_eq_iSup,iSup_le_iff]
  rw [he]
  exact isClosed_iInter (fun n => isClosed_le (continuous_unitaryCostApprox V n) continuous_const)


end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

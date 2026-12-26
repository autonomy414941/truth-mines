/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationEmpirical
public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationSmoothing

/-! # Large deviations: upper bound on closed spectral sets

Compactness and the monotone continuous approximate energy give a single
cutoff valid on an entire closed set, including measures of infinite energy.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

/-- The unnormalized finite-dimensional spectral integral on an event. -/
def restrictedRawPartition (N : ℕ) [NeZero N] (V : C(UN 1,ℝ))
    (F : Set (ProbabilityMeasure (UN 1))) : ℝ :=
  ∫ z in {z | empiricalProb (N:=N) z∈F}, rawLogGasWeight N V z ∂fullHaar N

theorem restrictedRawPartition_nonneg (N : ℕ) [NeZero N] (V : C(UN 1,ℝ))
    (F : Set (ProbabilityMeasure (UN 1))) : 0≤restrictedRawPartition N V F :=
  integral_nonneg (rawLogGasWeight_nonneg N V)

@[simp] theorem restrictedRawPartition_univ (N : ℕ) [NeZero N] (V : C(UN 1,ℝ)) :
    restrictedRawPartition N V Set.univ=rawLogGasPartition N V := by
  simp [restrictedRawPartition,rawLogGasPartition]

theorem exists_uniform_cost_cutoff (V : C(UN 1,ℝ)) {F : Set (ProbabilityMeasure (UN 1))}
    (hF : IsClosed F) {a : ℝ≥0∞} (ha : ∀ ν∈F, a<unitaryCost V ν) :
    ∃ n : ℕ, ∀ ν∈F, a<unitaryCostApprox V n ν := by
  let U : ℕ → Set (ProbabilityMeasure (UN 1)) := fun n => {ν | a<unitaryCostApprox V n ν}
  have hU (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const (continuous_unitaryCostApprox V n)
  have hcover : F⊆⋃ n, U n := by
    intro ν hν
    have hh := ha ν hν
    rw [unitaryCost_eq_iSup,lt_iSup_iff] at hh
    obtain ⟨n,hn⟩ := hh
    exact mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨s,hs⟩ := hF.isCompact.elim_finite_subcover U hU hcover
  refine ⟨s.sup id,?_⟩
  intro ν hν
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hs hν)
  obtain ⟨hns,han⟩ := mem_iUnion.mp hn
  exact (show a<unitaryCostApprox V n ν from han).trans_le
    (unitaryCostApprox_monotone V ν (Finset.le_sup (f:=id) hns))

/-- On closed sets the log-gas bound is uniform over every spectral
configuration, with no regularity assumption on the candidate probabilities. -/
theorem restrictedRawPartition_upper (V : C(UN 1,ℝ)) {F : Set (ProbabilityMeasure (UN 1))}
    (hF : IsClosed F) {a : ℝ} (ha : ∀ ν∈F, ENNReal.ofReal a<unitaryCost V ν) :
    ∃ n : ℕ, ∀ N : ℕ, ∀ [NeZero N],
      restrictedRawPartition N V F ≤ Real.exp ((N:ℝ)^2*
        (Real.log 3+‖V‖-a-correctedDiagonal n/N)) := by
  obtain ⟨n,hn⟩ := exists_uniform_cost_cutoff V hF ha
  refine ⟨n,?_⟩
  intro N instN
  let E : Set (FullTorus N) := {z | empiricalProb z∈F}
  have hE : MeasurableSet E := (hF.preimage continuous_empiricalProb).measurableSet
  have hB (z : FullTorus N) (hz : z∈E) :
      rawLogGasWeight N V z≤Real.exp ((N:ℝ)^2*
        (Real.log 3+‖V‖-a-correctedDiagonal n/N)) := by
    by_cases hi : Function.Injective z
    · rw [rawLogGasWeight_of_injective V hi,Real.exp_le_exp]
      rw [mul_comm]
      have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
      apply (div_le_iff₀ (sq_pos_of_pos hN)).1
      rw [logGasAction_empirical]
      have hpair := logPairSum_le_corrected z hi n
      have hcost := hn (empiricalProb z) hz
      have hfin : unitaryCostApprox V n (empiricalProb z)≠⊤ := ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩
      have hc := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).2 hcost
      rw [unitaryCostApprox_toReal] at hc
      have hle : a≤(ENNReal.ofReal a).toReal := by
        by_cases ha' : 0≤a
        · rw [ENNReal.toReal_ofReal ha']
        · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ha'),ENNReal.toReal_zero]
          exact le_of_not_ge ha'
      change (ENNReal.ofReal a).toReal<Real.log 3+‖V‖-
        ((∫ u, V u ∂circleEmpirical z)+correctedEnergy (circleEmpirical z) (circleEmpirical z) n) at hc
      linarith
    · rw [rawLogGasWeight_of_not_injective V hi]
      positivity
  change (∫ z in E, rawLogGasWeight N V z ∂fullHaar N)≤_
  calc
    _ ≤ ∫ _ in E, Real.exp ((N:ℝ)^2*(Real.log 3+‖V‖-a-correctedDiagonal n/N)) ∂fullHaar N :=
      setIntegral_mono_on
        ((continuous_rawLogGasWeight N V.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn (integrable_const _).integrableOn hE hB
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      have hm : ((fullHaar N).real E)≤1 := by
        rw [measureReal_def]
        apply ENNReal.toReal_le_of_le_ofReal zero_le_one
        simpa using (measure_mono (μ:=fullHaar N) (subset_univ E))
      exact mul_le_of_le_one_left (Real.exp_pos _).le hm

/-- A strict cost bound implies the corresponding eventual exponential
upper estimate, with arbitrary positive tolerance in the rate. -/
theorem eventually_restrictedRawPartition_upper (V : C(UN 1,ℝ))
    {F : Set (ProbabilityMeasure (UN 1))} (hF : IsClosed F) {a b : ℝ}
    (ha : ∀ ν∈F, ENNReal.ofReal a<unitaryCost V ν) (hb : b<a) :
    ∀ᶠ n : ℕ in atTop, restrictedRawPartition (n+1) V F ≤ Real.exp
      (((n+1:ℕ):ℝ)^2*(Real.log 3+‖V‖-b)) := by
  obtain ⟨k,hk⟩ := restrictedRawPartition_upper V hF ha
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (correctedDiagonal k)).comp
    ((tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  filter_upwards [ht.eventually (Ioi_mem_nhds (show b-a<0 by linarith))] with n hn
  apply (hk (n+1)).trans
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change b-a<correctedDiagonal k/((n+1:ℕ):ℝ) at hn
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

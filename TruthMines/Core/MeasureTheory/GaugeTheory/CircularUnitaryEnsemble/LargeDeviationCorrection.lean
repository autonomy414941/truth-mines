/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.LargeDeviationUpper

/-! # Control of the pair logarithm under independent smooth samples

The collision-free logarithmic action differs from its continuous
empirical-energy approximation by an integrable nonnegative pair sum.
Its mean is explicitly proportional to the energy approximation error.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Topology ENNReal
open MeasureTheory Filter Finset Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open UnitaryWeylIntegration

/-- The positive approximation error, summed over the distinct labels. -/
def pairCostCorrection {N : ℕ} (k : ℕ) (z : FullTorus N) : ℝ :=
  (N:ℝ)⁻¹^2*∑ i, ∑ j ∈ Finset.univ.erase i,
    (correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j))

theorem pairCostCorrection_nonneg {N : ℕ} (k : ℕ) {z : FullTorus N}
    (hz : Function.Injective z) : 0≤pairCostCorrection k z := by
  unfold pairCostCorrection
  apply mul_nonneg (sq_nonneg _)
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => sub_nonneg.mpr
    (circleLogKernel_le_corrected k (fun h => (Finset.mem_erase.mp hj).1 (hz h).symm))

theorem action_corrected_eq {N : ℕ} [NeZero N] (V : C(UN 1,ℝ)) (k : ℕ)
    (z : FullTorus N) :
    logGasAction N V z/(N:ℝ)^2 =
      (∫ u,V u ∂circleEmpirical z)+correctedEnergy (circleEmpirical z) (circleEmpirical z) k-
        correctedDiagonal k/N-pairCostCorrection k z := by
  have hd (i : Fin N) : (∑ j ∈ Finset.univ.erase i, correctedLogKernel k (z i) (z j)) =
      (∑ j, correctedLogKernel k (z i) (z j))-correctedDiagonal k := by
    have h := Finset.sum_erase_add Finset.univ (fun j => correctedLogKernel k (z i) (z j))
      (Finset.mem_univ i)
    rw [correctedLogKernel_diagonal] at h
    linarith
  have hsum : (∑ i, ∑ j ∈ Finset.univ.erase i,
      (correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j))) =
      (∑ i,∑ j, correctedLogKernel k (z i) (z j))-N*correctedDiagonal k-logPairSum z := by
    simp only [Finset.sum_sub_distrib,hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,logPairSum]
  unfold pairCostCorrection
  rw [hsum,logGasAction_empirical,correctedEnergy_empirical]
  have hN : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  field_simp
  ring

private theorem pairCorrection_integrable_prod (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν))
    (k : ℕ) :
    Integrable (fun p : UN 1 × UN 1 => correctedLogKernel k p.1 p.2-circleLogKernel p.1 p.2)
      (ν.prod ν) :=
  ((continuous_correctedLogKernel k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).sub (integrable_circleLogKernel_prod ν hi hc)

theorem pairCostCorrection_integrable (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν))
    (N k : ℕ) : Integrable (pairCostCorrection (N:=N) k) (circleProduct ν N) := by
  unfold pairCostCorrection
  apply Integrable.const_mul _ _
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j hj
  exact (circleProduct_eval_pair ν i j (Ne.symm (Finset.mem_erase.mp hj).1)).integrable_comp_of_integrable
    (pairCorrection_integrable_prod ν hi hc k)

theorem pairCostCorrection_integral (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    (hi : ∀ u, Integrable (circleLogKernel u) ν) (hc : Continuous (logPotential ν))
    (N k : ℕ) :
    (∫ z : FullTorus N, pairCostCorrection k z ∂circleProduct ν N)=
      (N:ℝ)⁻¹^2*N*(N-1:ℕ)*(correctedEnergy ν ν k-logEnergy ν) := by
  have hI (i j : Fin N) (hij : i≠j) :
      Integrable (fun z : FullTorus N =>
        correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j)) (circleProduct ν N) :=
    (circleProduct_eval_pair ν i j hij).integrable_comp_of_integrable
      (pairCorrection_integrable_prod ν hi hc k)
  have he (i j : Fin N) (hij : i≠j) :
      (∫ z : FullTorus N, correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j)
        ∂circleProduct ν N)=correctedEnergy ν ν k-logEnergy ν := by
    have hp := circleProduct_eval_pair ν i j hij
    have hm : (∫ z : FullTorus N, correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j)
      ∂circleProduct ν N) =
      ∫ p : UN 1 × UN 1, correctedLogKernel k p.1 p.2-circleLogKernel p.1 p.2 ∂ν.prod ν := by
      have hm : Measurable (fun p : UN 1 × UN 1 =>
          correctedLogKernel k p.1 p.2-circleLogKernel p.1 p.2) :=
        (continuous_correctedLogKernel k).measurable.sub measurable_circleLogKernel
      rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
    have hkc : Integrable (fun p : UN 1 × UN 1 => correctedLogKernel k p.1 p.2) (ν.prod ν) :=
      (continuous_correctedLogKernel k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hkl : Integrable (fun p : UN 1 × UN 1 => circleLogKernel p.1 p.2) (ν.prod ν) :=
      integrable_circleLogKernel_prod ν hi hc
    rw [hm,integral_sub hkc hkl,integral_prod _ hkc,integral_prod _ hkl]
    rfl
  unfold pairCostCorrection
  rw [integral_const_mul,integral_finsetSum]
  · have hsum (i : Fin N) :
        (∫ z : FullTorus N, ∑ j ∈ Finset.univ.erase i,
          (correctedLogKernel k (z i) (z j)-circleLogKernel (z i) (z j)) ∂circleProduct ν N) =
          (N-1:ℕ)*(correctedEnergy ν ν k-logEnergy ν) := by
      rw [integral_finsetSum _ (fun j hj => hI i j (Ne.symm (Finset.mem_erase.mp hj).1))]
      rw [Finset.sum_congr rfl (fun j hj => he i j (Ne.symm (Finset.mem_erase.mp hj).1))]
      simp
      ring
    simp_rw [hsum]
    simp
    ring
  · intro i _
    exact integrable_finsetSum _ (fun j hj => hI i j (Ne.symm (Finset.mem_erase.mp hj).1))

theorem pairCostCorrection_mean_le (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) (N k : ℕ) [NeZero N] :
    (∫ z : FullTorus N, pairCostCorrection k z ∂circleProduct ν N)≤
      correctedEnergy ν ν k-logEnergy ν := by
  rw [pairCostCorrection_integral ν hi hc N k]
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hco : (N:ℝ)⁻¹^2*N*(N-1:ℕ)≤1 := by
    rw [Nat.cast_sub (NeZero.pos N),Nat.cast_one]
    field_simp
    nlinarith
  exact mul_le_of_le_one_left (sub_nonneg.mpr (correctedEnergy_ge ν hi hc k)) hco

/-- Markov's bound for the error under the genuine independent law.
In particular no unbounded-kernel law of large numbers is assumed. -/
theorem pairCostCorrection_bad_le (ν : Measure (UN 1)) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] (hi : ∀ u, Integrable (circleLogKernel u) ν)
    (hc : Continuous (logPotential ν)) (N k : ℕ) [NeZero N] {δ : ℝ} (hδ : 0<δ) :
    (circleProduct ν N) {z | δ≤pairCostCorrection k z} ≤
      ENNReal.ofReal ((correctedEnergy ν ν k-logEnergy ν)/δ) := by
  have hn : 0≤ᵐ[circleProduct ν N] pairCostCorrection (N:=N) k := by
    filter_upwards [circleProduct_ae_injective ν N] with z hz
    exact pairCostCorrection_nonneg k hz
  have h := (mul_meas_ge_le_integral_of_nonneg hn
    (pairCostCorrection_integrable ν hi hc N k) δ).trans
    (pairCostCorrection_mean_le ν hi hc N k)
  have hh : (circleProduct ν N).real {z | δ≤pairCostCorrection k z} ≤
      (correctedEnergy ν ν k-logEnergy ν)/δ := by
    apply (le_div_iff₀ hδ).2
    simpa [mul_comm] using h
  rw [measureReal_def] at hh
  have hfin : (circleProduct ν N) {z | δ≤pairCostCorrection k z}≠⊤ :=
    measure_ne_top _ _
  exact (ENNReal.le_ofReal_iff_toReal_le hfin (div_nonneg
    (sub_nonneg.mpr (correctedEnergy_ge ν hi hc k)) hδ.le)).2 hh

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

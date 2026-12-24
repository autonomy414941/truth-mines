module

public import Mathlib.Analysis.Complex.TaylorSeries
public import TruthMines.Core.Probability.StatMech.ClusterExpansion.Convergence
public import TruthMines.Core.Probability.StatMech.ContinuousGas.Activity

/-!
# Polymer systems as gases on a discrete space

The polymer systems of `ClusterExpansion` on a countable type `P` whose weights have the form
`z * m x`, with `m x ≥ 0` and one complex number `z`, are gases in the sense of `Activity`. The
space is `P` with the measure for which `{x}` has the mass `m x`, and `z` is the activity. Two
incompatible polymers have the Boltzmann factor `0`, and all other pairs have the factor `1`
(`hardCoreFactor`). General weights `w : P → ℂ`, for example weights with different signs, are not
of this form, and `ClusterExpansion` is more general in this respect. Let `Λ` be a finite set of
polymers.

* `fixedPartition_hardCoreFactor`: the partition function of this gas in `Λ` is `polymerPartition`
  for the weights `z * m x`. For the counting measure it is the partition function of the hard-core
  lattice gas (`fixedPartition_hardCoreFactor_count`).
* `logCoeff_hardCoreFactor`: the coefficients of the Mayer series of this gas are the sums of the
  weights of the clusters in `Λ` for `z = 1`, with the Ursell functions of the cluster expansion.

The first statement holds for all complex activities `z`, and the second one is an identity between
coefficients, so neither needs a small activity. The Mayer series is obtained from the recursive
definition of `clusterCoeff`, which does not mention graphs. The second statement identifies it with
the expansion of `ClusterExpansion`, which is a sum over connected graphs.

Reference: S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University
Press, 2017, Chapter 5.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.ContinuousGas

open Finset MeasureTheory
open scoped Nat

variable {P : Type*} (G : SimpleGraph P)

open Classical in
/-- The Boltzmann factor of the hard-core interaction of polymers: it is `0` if the polymers are
incompatible, that is, equal or adjacent in `G`, and `1` otherwise. -/
noncomputable def hardCoreFactor (x y : P) : ℝ := if x = y ∨ G.Adj x y then 0 else 1

variable {G}

open Classical in
theorem pairWeight_hardCoreFactor {n : ℕ} (s : Fin n → P) :
    pairWeight (hardCoreFactor G) (List.ofFn s) =
      if incompatibilityGraph G s = ⊥ then 1 else 0 := by
  rw [pairWeight_ofFn]
  split_ifs with h
  · refine prod_eq_one fun i _ ↦ prod_eq_one fun j hj ↦ ite_eq_right fun hij ↦ ?_
    exact SimpleGraph.eq_bot_iff_forall_not_adj.1 h i j ⟨(mem_Ioi.1 hj).ne, hij⟩
  · obtain ⟨i, j, hij⟩ : ∃ i j, (incompatibilityGraph G s).Adj i j := by
      simpa [SimpleGraph.eq_bot_iff_forall_not_adj] using h
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.1.symm)
    exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_Ioi.2 hlt) (ite_eq_left hij.2))

variable [Countable P] [MeasurableSpace P] [MeasurableSingletonClass P]

/-- The hard-core interaction is stable, with the constant `1`. -/
theorem isStableFactor_hardCoreFactor : IsStableFactor (hardCoreFactor G) 1 where
  nonneg x y := by rw [hardCoreFactor]; split_ifs <;> norm_num
  symm x y := by rw [hardCoreFactor, hardCoreFactor, G.adj_comm x y, eq_comm (a := x)]
  measurable := measurable_of_countable _
  weight_le L := by
    classical
    rw [one_pow, ← List.ofFn_get L, pairWeight_hardCoreFactor]
    split_ifs <;> norm_num

theorem isRegularFactor_hardCoreFactor (μ : Measure P) [IsFiniteMeasure μ] :
    IsRegularFactor (hardCoreFactor G) μ (μ.real Set.univ) := fun x ↦ by
  have h (y : P) : |hardCoreFactor G x y - 1| ≤ 1 := by
    rw [hardCoreFactor]
    split_ifs <;> norm_num
  have h₁ : Integrable (fun y ↦ hardCoreFactor G x y - 1) μ :=
    .of_bound (measurable_of_countable _).aestronglyMeasurable 1 (.of_forall h)
  refine ⟨h₁, (integral_mono h₁.abs (integrable_const 1) h).trans_eq (by simp)⟩

variable (μ : Measure P) [SigmaFinite μ] (Λ : Finset P)

omit [MeasurableSingletonClass P] in
theorem isFiniteMeasure_restrict_finset : IsFiniteMeasure (μ.restrict (Λ : Set P)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  rw [← Set.biUnion_of_singleton (Λ : Set P)]
  exact measure_biUnion_lt_top Λ.finite_toSet fun x _ ↦
    Measure.sigmaFinite_iff_measure_singleton_lt_top.1 ‹_› x

/-- The coefficients of the partition function are the derivatives at `0` of the partition function
of the polymer system. -/
theorem volumeCoeff_hardCoreFactor (n : ℕ) :
    (volumeCoeff (hardCoreFactor G) (μ.restrict Λ) n [] : ℂ) = (n ! : ℂ)⁻¹ *
      iteratedDeriv n (fun t : ℂ ↦ polymerPartition G Λ fun x ↦ t * (μ.real {x} : ℂ)) 0 := by
  classical
  have h₁ : (Set.univ.pi fun _ : Fin n ↦ (Λ : Set P)) =
      (Fintype.piFinset fun _ : Fin n ↦ Λ : Finset (Fin n → P)) := (Fintype.coe_piFinset _).symm
  have h₂ : IntegrableOn (fun s : Fin n → P ↦ pairWeight (hardCoreFactor G) (List.ofFn s))
      (Fintype.piFinset fun _ : Fin n ↦ Λ : Finset (Fin n → P)) (Measure.pi fun _ ↦ μ) := by
    rw [← h₁, IntegrableOn, Measure.restrict_pi_pi]
    have := isFiniteMeasure_restrict_finset μ Λ
    refine Integrable.of_bound (C := 1) (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun s ↦ ?_)
    rw [pairWeight_hardCoreFactor]
    split_ifs <;> norm_num
  rw [iteratedDeriv_eq_compatibleSum, compatibleSum, volumeCoeff]
  simp only [List.nil_append]
  rw [← Measure.restrict_pi_pi, h₁, setIntegral_finset _ h₂]
  push_cast
  congr 1
  refine sum_congr rfl fun s _ ↦ ?_
  rw [pairWeight_hardCoreFactor, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    smul_eq_mul, mul_comm]
  simp only [measureReal_def]
  split_ifs <;> push_cast <;> rfl

/-- **Polymer systems with the weights `z * μ {x}` are gases with a hard-core interaction.** The
partition function of the gas in a finite set of polymers is the partition function of the polymer
system with these weights, for every complex activity `z`. -/
theorem fixedPartition_hardCoreFactor (z : ℂ) :
    fixedPartition (hardCoreFactor G) (μ.restrict Λ) z [] =
      polymerPartition G Λ fun x ↦ z * (μ.real {x} : ℂ) := by
  have h : Differentiable ℂ fun t : ℂ ↦ polymerPartition G Λ fun x ↦ t * (μ.real {x} : ℂ) := by
    unfold polymerPartition
    fun_prop
  rw [← Complex.taylorSeries_eq_of_entire' 0 z h, fixedPartition]
  exact tsum_congr fun n ↦ by rw [volumeCoeff_hardCoreFactor, sub_zero]

/-- The hard-core lattice gas on a graph is the gas for the counting measure on the vertices. -/
theorem fixedPartition_hardCoreFactor_count (z : ℂ) :
    fixedPartition (hardCoreFactor G) (Measure.count.restrict (Λ : Set P)) z [] =
      polymerPartition G Λ fun _ ↦ z := by
  simp [fixedPartition_hardCoreFactor, measureReal_def]

/-- **The Mayer series of a polymer system with the weights `z * μ {x}` is its cluster expansion.**
The coefficient of `z ^ n` in the logarithm of the partition function of the gas is the sum over the
clusters of `n` polymers in `Λ` of their weights for `z = 1`. -/
theorem logCoeff_hardCoreFactor (n : ℕ) :
    (logCoeff (hardCoreFactor G) (μ.restrict Λ) n : ℂ) =
      ∑ s ∈ Fintype.piFinset fun _ : Fin n ↦ Λ,
        polymerClusterWeight G (fun x ↦ (μ.real {x} : ℂ)) ⟨n, s⟩ := by
  rw [← clusterSum_div]
  rcases n with _ | k
  · simp [logCoeff, clusterSum]
  have := isFiniteMeasure_restrict_finset μ Λ
  set g := hardCoreFactor G
  set ν := μ.restrict (Λ : Set P)
  set w : P → ℂ := fun x ↦ (μ.real {x} : ℂ)
  have hg : IsStableFactor g 1 := isStableFactor_hardCoreFactor
  have hν := isRegularFactor_hardCoreFactor (G := G) ν
  have h₁ (k : ℕ) : ((∫ x, clusterCoeff g ν k [x] ∂ν : ℝ) : ℂ) =
      clusterSum (ι := Fin (k + 1)) G Λ w / k ! := by
    induction k using Nat.strong_induction_on with | _ k ih
    -- the recursion for the coefficients of the partition function, in both descriptions
    have h₂ := congrArg (Complex.ofReal) (succ_mul_volumeCoeff_nil_eq_sum hg hν k)
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h₂
    push_cast at h₂
    have h₃ : ((k : ℂ) + 1) * (volumeCoeff g ν (k + 1) [] : ℂ) = ∑ i ∈ range (k + 1),
        clusterSum (ι := Fin (i + 1)) G Λ w / i ! * (volumeCoeff g ν (k - i) [] : ℂ) := by
      rw [volumeCoeff_hardCoreFactor, iteratedDeriv_succ_polymerPartition, mul_sum, mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
      rw [volumeCoeff_hardCoreFactor, Nat.cast_choose ℂ hik, Nat.factorial_succ]
      have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero k)
      have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero i)
      have := Nat.cast_ne_zero (R := ℂ).2 (Nat.factorial_ne_zero (k - i))
      have := Nat.cast_add_one_ne_zero (R := ℂ) k
      push_cast
      field_simp
      exact mul_comm _ _
    rw [h₂, sum_range_succ, sum_range_succ,
      sum_congr rfl fun i hi ↦ by rw [ih i (mem_range.1 hi)]] at h₃
    simpa [volumeCoeff_zero, pairWeight] using add_left_cancel h₃
  have h₄ := congrArg (Complex.ofReal) (logCoeff_succ g ν k)
  push_cast at h₄
  rw [h₁ k] at h₄
  have h₅ := Nat.cast_add_one_ne_zero (R := ℂ) k
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm, ← div_div, ← h₄,
    mul_div_cancel_left₀ _ h₅]

end TruthMines.Core.Probability.StatMech.ContinuousGas

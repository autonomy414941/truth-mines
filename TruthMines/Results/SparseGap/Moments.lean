module

public import TruthMines.Results.SparseGap.Compression
public import TruthMines.Core.NumberTheory.MahlerMeasure.AngularBessel

/-!
# Exact moment matching

The even moments of an exponential sum are weighted counts of its
short additive relations. We keep the coefficients fixed throughout.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.SparseGap

open Finset Real MeasureTheory Core.NumberTheory.MahlerMeasure.LogKernel
open scoped ComplexConjugate

variable {ι : Type*}

def wave (s : Finset ι) (a : ι → ℕ) (c : ι → ℂ) (t : ℝ) :=
  ∑ i ∈ s, c i * turn t ^ a i

@[fun_prop] lemma wave_cont (s : Finset ι) (a : ι → ℕ) (c : ι → ℂ) :
    Continuous (wave s a c) := by
  unfold wave
  fun_prop

lemma norm_wave_le (s : Finset ι) (a : ι → ℕ) {c : ι → ℂ}
    (hc : ∀ i, ‖c i‖ ≤ 1) (t : ℝ) : ‖wave s a c t‖ ≤ #s := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul, norm_pow, norm_turn, one_pow, mul_one]
  simpa using sum_le_sum (s := s) fun i _ ↦ hc i

variable [Fintype ι] {a b : ι → ℕ} {n N : ℕ}

private def entry (a : ι → ℕ) (c : ι → ℂ) (u v : Fin n → ι) (t : ℝ) : ℂ :=
  (conj (∏ j, c (u j)) * ∏ j, c (v j)) *
    (mode (∑ j, a (u j)) t * conj (mode (∑ j, a (v j)) t))

private lemma expand_wave (a : ι → ℕ) (c : ι → ℂ) (n : ℕ) (t : ℝ) :
    (((‖wave univ a c t‖ ^ 2) ^ n : ℝ) : ℂ) =
      ∑ u : Fin n → ι, ∑ v : Fin n → ι, entry a c u v t := by
  classical
  have he (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = conj z * z := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_pow,he,mul_pow,← map_pow,wave,Fintype.sum_pow, map_sum,
    sum_mul_sum]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  rw [prod_mul_distrib,prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum,
    map_mul, entry, mode, mode, starRingEnd_self_apply]
  ring

private lemma moment_formula (a : ι → ℕ) (c : ι → ℂ) (n : ℕ) :
    ((∫ t in (0 : ℝ)..(2*π), (‖wave univ a c t‖ ^ 2) ^ n : ℝ) : ℂ) =
      ∑ u : Fin n → ι, ∑ v : Fin n → ι,
        (conj (∏ j, c (u j)) * ∏ j, c (v j)) *
          (if (∑ j, a (u j)) = ∑ j, a (v j) then (↑(2*π) : ℂ) else 0) := by
  classical
  have hc (u v : Fin n → ι) : Continuous (entry a c u v) := by unfold entry; fun_prop
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [expand_wave]
  rw [intervalIntegral.integral_finsetSum (fun u _ ↦
    (continuous_finsetSum _ (fun v _ ↦ hc u v)).intervalIntegrable _ _)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (fun v _ ↦ (hc u v).intervalIntegrable _ _)]
  refine sum_congr rfl fun v _ ↦ ?_
  simp only [entry, intervalIntegral.integral_const_mul, mode_orthogonal]

theorem even_moment (h : Matches N a b) (c : ι → ℂ) (hn : n ≤ N) :
    (∫ t in (0 : ℝ)..(2*π), (‖wave univ a c t‖ ^ 2) ^ n) =
    ∫ t in (0 : ℝ)..(2*π), (‖wave univ b c t‖ ^ 2) ^ n := by
  apply Complex.ofReal_injective
  rw [moment_formula,moment_formula]
  simp only [h n hn]

end TruthMines.Results.SparseGap

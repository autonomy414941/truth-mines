module

public import TruthMines.Results.BlackwellConverse.Statement
import TruthMines.Results.BlackwellConverse.Capacity

/-!
# Exponential converse and strict separation from the Hekstra–Willems bound

We need no assumption on a numerical optimizer. Two equally likely product
components suffice, with probabilities (6/7, 1/2) and (1/2, 6/7). Compare
the equal-rate functional in Agentic Information Theory, problem
`binary-multiplier-two-way-channel`, and Bloemen (1996), Table 6.2.
-/

noncomputable section

namespace TruthMines.Results.BlackwellConverse

open Finset Real TruthMines.BMC TruthMines.BMC.Parallel

private theorem parallel_bounded : BddAbove Parallel.values := by
  refine ⟨1, ?_⟩
  rintro _ ⟨k, w, a, b, hw, hsum, _, hb, rfl⟩
  have hn : 0 ≤ ∑ i, w i * b i := sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hb i).1
  have hu : ∑ i, w i * b i ≤ 1 := (sum_le_sum
    (fun i _ ↦ mul_le_of_le_one_right (hw i) (hb i).2)).trans_eq hsum
  have he (x : ℝ) : bits x ≤ 1 :=
    (div_le_iff₀ (log_pos (by norm_num) : 0 < log 2)).mpr (by
      rw [one_mul]; exact binEntropy_le_log_two)
  unfold value
  exact (min_le_left ..).trans ((min_le_right ..).trans
    ((mul_le_of_le_one_right hn (he _)).trans hu))

/-- A lower bound in bits from one integer inequality. -/
private theorem bits_ge (a b k : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : 2^k * a^a * b^b ≤ (a+b)^(a+b)) :
    (k : ℝ) / (a + (b : ℝ)) ≤ bits (a / (a + (b : ℝ))) := by
  have h₁ : 0 < (a : ℝ) := by exact_mod_cast ha
  have h₂ : 0 < (b : ℝ) := by exact_mod_cast hb
  have h₃ : 0 < (a : ℝ) + b := by positivity
  have hc : (2 : ℝ)^k * (a : ℝ)^a * (b : ℝ)^b ≤ ((a : ℝ) + b)^(a+b) := by exact_mod_cast h
  have hl := log_le_log (by positivity) hc
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow, Nat.cast_add] at hl
  have hh : 1 - (a : ℝ) / (a + (b : ℝ)) = b / (a + (b : ℝ)) := by field_simp; ring
  unfold bits
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog_def]
  rw [hh, log_div h₁.ne' h₃.ne', log_div h₂.ne' h₃.ne',
    le_div_iff₀ (log_pos (by norm_num))]
  field_simp
  linarith

private theorem parallel_witness : ∃ z ∈ Parallel.values, 0.6404 ≤ z := by
  let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 6/7 else 1/2
  let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 1/2 else 6/7
  let w : Fin 2 → ℝ := fun _ ↦ 1/2
  refine ⟨value w a b, ⟨2, w, a, b, ?_, ?_, ?_, ?_, rfl⟩, ?_⟩
  · norm_num [w]
  · norm_num [w, Fin.sum_univ_two]
  · norm_num [a, Fin.forall_fin_two]
  · norm_num [b, Fin.forall_fin_two]
  have h₁ := bits_ge 600 100 414 (by decide) (by decide) (by decide +kernel)
  have h₂ := bits_ge 100 4800 704 (by decide) (by decide) (by decide +kernel)
  have h₃ := bits_ge 300 400 689 (by decide) (by decide) (by decide +kernel)
  have h₄ := bits_ge 1200 700 1803 (by decide) (by decide) (by decide +kernel)
  have hhalf : bits (1/2) = 1 := by
    rw [bits, one_div, binEntropy_two_inv, div_self (log_pos (by norm_num)).ne']
  have hs : bits (1/7) = bits (6/7) := by
    rw [show (1:ℝ)/7 = 1 - 6/7 by norm_num, bits, binEntropy_one_sub]; rfl
  norm_num [value, crossover, a, b, w, Fin.sum_univ_two] at h₁ h₂ h₃ h₄ ⊢
  simp only [hs, hhalf]
  constructor <;> constructor <;> linarith

/-- If the sum of the two rates is at least `2 * (0.639083 + γ)` bits per
use, the probability of joint success is at most `exp (-n * γ² / 1024)`. -/
public theorem blackwell_exponential_converse : Claim.blackwell_exponential_converse := by
  intro A B _ _ _ _ n f g talk γ hγ hγ' hr
  exact BMC.blackwell_exponential_converse talk hγ hγ' hr

/-- Blackwell's symmetric capacity is at most 0.639083 bits per use. -/
public theorem symmetricCapacity_le : Claim.symmetricCapacity_le :=
  BMC.symmetricCapacity_le

/-- The adaptive parallel-channel bound is not tight for Blackwell's channel. -/
public theorem symmetricCapacity_lt_hwParallelBound : Claim.symmetricCapacity_lt_hwParallelBound := by
  obtain ⟨z, hz, hv⟩ := parallel_witness
  exact lt_of_le_of_lt BMC.symmetricCapacity_le ((show (0.639083 : ℝ) < 0.6404 by norm_num).trans_le
    (hv.trans (le_csSup parallel_bounded hz)))

end TruthMines.Results.BlackwellConverse

module

public import TruthMines.Results.FiniteSums.Orders
public import TruthMines.Results.FiniteSums.Selection
public import TruthMines.Results.FiniteSums.Transfer

/-!
# Dimension-free Rényi comparison for independent finite sums
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

variable {δ a : ℝ}

/-- Explicit power sum bound, of order k/δ in the logarithm at order 2⁻ᵏ. -/
theorem dyadic_comparison (ps : List (Law G)) (hd : 0 < δ)
    (hp : ∀ p ∈ ps, p.Floor δ) (k : ℕ) :
    log ((roll ps).M (dyad k)) ≤ 8 * (k + 1 : ℝ) / δ * (roll ps).Hinf := by
  obtain ⟨r,hr,hc,he⟩ := compare ps hd hp (roll ps).maximum.choose_spec.1
  have hh := log_le_log ((roll ps).M_pos _) (hc.power (dyad_pos k) (dyad_le k))
  rw [← dyad_succ,log_pow] at hh
  refine hh.trans ?_
  have hw := (hr.M_le (k+1)).trans (mul_le_mul_of_nonneg_left he (by positivity))
  push_cast at *
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold Hinf
  ring

/-- All orders a ≥ 2⁻ᵏ, including Shannon entropy at a = 1. -/
theorem entropy_comparison (ps : List (Law G)) (hd : 0 < δ)
    (hp : ∀ p ∈ ps, p.Floor δ) (k : ℕ) (hk : 0 < k) (ha : dyad k ≤ a) :
    (roll ps).R a ≤ 16 * (k + 1 : ℝ) / δ * (roll ps).Hinf := by
  have ht : dyad k ≤ 1/2 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [dyad_succ]
    linarith [dyad_le j]
  refine ((roll ps).lower_order (by linarith : dyad k < 1) ha).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - dyad k)]
  refine (dyadic_comparison ps hd hp k).trans ?_
  have hh := (roll ps).Hinf_nn
  calc
    _ = 16 * (k + 1 : ℝ) / δ * (roll ps).Hinf * (1/2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- A single constant works simultaneously for every abelian group,
every number of independent variables and all finite supports. -/
theorem dimension_free (ha : 0 < a) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Type} [AddCommGroup G] (ps : List (Law G)),
      (∀ p ∈ ps, p.Floor δ) → (roll ps).R a ≤ C * (roll ps).Hinf := by
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1/2:ℝ) < 1)
  refine ⟨16 * (↑(k+1 : ℕ) + 1 : ℝ) / δ, by positivity, ?_⟩
  intro G _ ps hp
  apply entropy_comparison ps hd hp (k+1) (by omega)
  rw [dyad_succ]
  change dyad k < a at hk
  linarith

end Law

end TruthMines.Results.FiniteSums

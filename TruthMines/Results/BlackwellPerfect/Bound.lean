module

public import TruthMines.Results.BlackwellPerfect.Certificate
public import TruthMines.Results.BlackwellPerfect.Rectangles

/-!
# A finite-block zero-error converse

The sum of squared amplitudes over all pairs is at most the local
alphabet size, for each of the two terminals. Apply Cauchy–Schwarz
and the rectangle lower bound to the same inner product.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Perfect

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ} {f : A → B → B} {g : A → B → A}

private theorem budget_total {L : A → B → ℝ} (h : Budget f L) (he : ∀ a b, f a b = b) :
    (∑ a, ∑ b, (L a b)^2) ≤ (Fintype.card A : ℝ) := by
  simpa using sum_le_sum (s := univ) (fun a _ ↦ h a univ (fun b _ ↦ he a b))

theorem cardinal_bound (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    (mass (Fintype.card A) * mass (Fintype.card B) * base^n)^2 ≤
      (Fintype.card A : ℝ) * Fintype.card B := by
  obtain ⟨rule⟩ := rule_exists
  obtain ⟨L,R,hl,hr,ho⟩ := paths rule talk (fun _ ↦ ()) (fun _ ↦ ())
  have hh := ho () () (fun a _ b _ ↦ he a b)
  simp [group] at hh
  have hc := sum_mul_sq_le_sq_mul_sq (univ : Finset (A × B))
    (fun p ↦ L p.1 p.2) (fun p ↦ R p.2 p.1)
  simp only [Fintype.sum_prod_type] at hc
  have hn := mul_nonneg
    (mul_nonneg (mass_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))
      (mass_nonneg (Nat.cast_nonneg (Fintype.card B)))) (pow_nonneg base_pos.le n)
  refine (pow_le_pow_left₀ hn hh 2).trans (hc.trans ?_)
  refine mul_le_mul (budget_total hl (fun a b ↦ (he a b).1)) ?_ ?_ (Nat.cast_nonneg _)
  · rw [sum_comm]
    exact budget_total hr (fun b a ↦ (he a b).2)
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The rounding to 0.623 uses one integer comparison. -/
private theorem log_base : -(8/9 : ℝ) * log base ≤ 0.623 * log 2 := by
  have he : (1250 : ℕ)^8000 ≤ 2^5607 * 769^8000 := by decide +kernel
  have hr : (1250 : ℝ)^8000 ≤ 2^5607 * 769^8000 := by exact_mod_cast he
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hh
  rw [base,Real.log_div (by positivity) (by positivity)]
  norm_num only [Nat.cast_ofNat] at hh
  linarith

variable [Nonempty A] [Nonempty B]

theorem sum_rate (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    log (Fintype.card A) + log (Fintype.card B) ≤ 2 * 0.623 * n * log 2 := by
  have ha : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := base_pos
  have hc := cardinal_bound talk he
  unfold mass at hc
  have hh := Real.log_le_log (by positivity) hc
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow ha,Real.log_rpow hb,
    Real.log_mul ha.ne' hb.ne'] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left log_base (Nat.cast_nonneg n)]


end TruthMines.BMC.Perfect

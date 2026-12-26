module

public import TruthMines.Results.BlackwellShannon.Paths

/-!
# A weighted converse for perfect feedback codes

Hölder gives |A|² |B| as an upper bound on the cube of the sum
of L²R. On the other hand, each left message contributes at least
|B|^(10/9) (29/50)^n to the sum.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Asymmetric

open Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History

variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ} {f : A → B → B} {g : A → B → A}

private theorem budget_total {L : A → B → ℝ} (h : Funded f L) (he : ∀ a b, f a b = b) :
    (∑ a, ∑ b, (L a b)^3) ≤ (Fintype.card A : ℝ) := by
  simpa using sum_le_sum (s := univ) (fun a _ ↦ h.2 a univ (fun b _ ↦ he a b))

theorem cardinal_bound (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    ((Fintype.card A : ℝ) * (power (Fintype.card B) * base^n))^3 ≤
      (Fintype.card A : ℝ)^2 * Fintype.card B := by
  obtain ⟨rule⟩ := rule_exists
  obtain ⟨L,R,hl,hr,ho⟩ := paths rule talk (fun _ ↦ ())
  have hh := sum_le_sum (s := univ) (fun a _ ↦ ho a () (fun b _ ↦ (he a b).1))
  simp [group,nsmul_eq_mul] at hh
  have hc := mixed_cube (univ : Finset (A × B)) (fun p ↦ L p.1 p.2) (fun p ↦ R p.2 p.1)
    (fun p _ ↦ hl.1 _ _) (fun p _ ↦ hr.1 _ _)
  simp only [Fintype.sum_prod_type] at hc
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
    (mul_nonneg (power_nonneg (Nat.cast_nonneg (Fintype.card B))) (pow_nonneg base_pos.le n))
  refine (pow_le_pow_left₀ hn hh 3).trans (hc.trans ?_)
  have ha := budget_total hl (fun a b ↦ (he a b).1)
  have hb := budget_total hr (fun b a ↦ (he a b).2)
  rw [sum_comm] at hb
  have hL : 0 ≤ ∑ a, ∑ b, (L a b)^3 :=
    sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ pow_nonneg (hl.1 a b) _
  have hR : 0 ≤ ∑ a, ∑ b, (R b a)^3 :=
    sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ pow_nonneg (hr.1 b a) _
  exact mul_le_mul (pow_le_pow_left₀ hL ha 2) hb hR (sq_nonneg _)

theorem log_base : -9 * log base ≤ 7.073 * log 2 := by
  have he : (50 : ℕ)^9000 ≤ 2^7073 * 29^9000 := by decide +kernel
  have hr : (50 : ℝ)^9000 ≤ 2^7073 * 29^9000 := by exact_mod_cast he
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hh
  rw [base,Real.log_div (by positivity) (by positivity)]
  norm_num only [Nat.cast_ofNat] at hh
  linarith

variable [Nonempty A] [Nonempty B]

theorem weighted_log (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    3 * log (Fintype.card A) + 7 * log (Fintype.card B) ≤ n * (-9 * log base) := by
  have ha : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := base_pos
  have hc := cardinal_bound talk he
  unfold power at hc
  have hh := Real.log_le_log (by positivity) hc
  rw [Real.log_pow,Real.log_mul ha.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hb,Real.log_pow,
    Real.log_mul (by positivity) hb.ne',Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem weighted_rate (talk : Talk n f g) (he : ∀ a b, f a b = b ∧ g a b = a) :
    3 * log (Fintype.card A) + 7 * log (Fintype.card B) ≤ n * (7.073 * log 2) :=
  (weighted_log talk he).trans (mul_le_mul_of_nonneg_left log_base (Nat.cast_nonneg n))


end TruthMines.BMC.Asymmetric

module

public import TruthMines.Results.UniformSquarefree.Witness
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Divisor bounds for integers of polynomial height -/

@[expose] public section

open Real Finset SquarefreeBoxes
open scoped Classical
noncomputable section
namespace UniformSquarefree

def SmallCost (u : ℕ → ℝ) :=
  ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → u n ≤ C * (n : ℝ)^ε

lemma prime_cost {B : ℝ} (hB : 1 ≤ B) :
    SmallCost (fun n => B ^ #n.primeFactors) := fun hε => choice_growth hB hε

lemma exponent_cost {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (p : ℕ), p.Prime → ∀ e : ℕ,
      (e : ℝ) + 1 ≤ B * ((p : ℝ)^e)^ε := by
  let a := (2 : ℝ)^ε - 1
  have ha : 0 < a := sub_pos.mpr (one_lt_rpow (by norm_num) he)
  refine ⟨1 + a⁻¹,le_add_of_nonneg_right (by positivity),?_⟩
  intro p hp e
  have hb : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hh : 1 + e * a ≤ ((p : ℝ)^e)^ε := by
    refine (one_add_mul_le_pow (by linarith : -2 ≤ a) e).trans ?_
    rw [show 1 + a = (2 : ℝ)^ε by unfold a; ring,
      ← rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),mul_comm ε,
      rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by norm_num) hb e) he.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [add_mul,one_mul,mul_add,← mul_assoc,mul_right_comm _ (e : ℝ),inv_mul_cancel₀ ha.ne']
  nlinarith [inv_pos.mpr ha]

lemma divisor_cost : SmallCost (fun n => (#n.divisors : ℝ)) := by
  intro ε he
  obtain ⟨B,hB,h⟩ := exponent_cost (half_pos he)
  obtain ⟨C,hC,hc⟩ := choice_growth hB (half_pos he)
  refine ⟨C,hC,?_⟩
  intro n hn
  dsimp only
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, B * ((p : ℝ)^(n.factorization p))^(ε/2) := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      simpa only [Nat.cast_add,Nat.cast_one] using h p (Nat.mem_primeFactors.mp hp).1
        (n.factorization p)
    _ = B ^ #n.primeFactors * (n : ℝ)^(ε/2) := by
      rw [prod_mul_distrib,prod_const,finsetProd_rpow _ _ (fun _ _ => by positivity)]
      simp only [← Nat.cast_pow, ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right (hc n hn) (by positivity)).trans ?_
      rw [mul_assoc, ← rpow_add (Nat.cast_pos.mpr hn), add_halves]

end UniformSquarefree

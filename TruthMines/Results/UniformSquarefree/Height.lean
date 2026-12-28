module

public import TruthMines.Results.UniformSquarefree.Costs

/-! # Subpolynomial factors in the common height parameter -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma SmallCost.height {u : ℕ → ℝ} (hu : SmallCost u) {A ε : ℝ} (hA : 0 < A)
    (L : ℕ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H : ℝ}, 1 ≤ H → ∀ {n : ℕ}, 0 < n → (n : ℝ) ≤ A * H^L →
      u n ≤ C * H^ε := by
  let δ := ε / (L+1)
  have he : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := hu he
  refine ⟨C * A^δ,by positivity,?_⟩
  intro H hH n hn hs
  have hp := zero_lt_one.trans_le hH
  refine (h n hn).trans ((mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hs he.le) hC.le).trans ?_)
  rw [Real.mul_rpow hA.le (by positivity),← Real.rpow_natCast_mul hp.le,← mul_assoc]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH ?_) (by positivity)
  have hδ : (L + 1) * δ = ε := by unfold δ; field_simp
  linarith

lemma value_height {f : ℤ[X]} {d N n : ℕ} {H : ℝ} (h : Input f d N H) (hn : n < 2 * N) :
    (value f n : ℝ) ≤ (d + 1 : ℝ) * H ^ (d+1) := by
  have hp := zero_lt_one.trans_le h.one
  have hn' : (n : ℝ) ≤ H := le_trans (by exact_mod_cast hn.le : (n : ℝ) ≤ 2 * N) h.fits
  rw [TruthMines.Core.NumberTheory.PowerFree.value,abs_cast,eval_eq_sum_range' (n := d+1) (by have := h.degree; omega)]
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (d+1), H^(d+1) := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),pow_succ']
      have hb := h.bounded i
      rw [abs_cast] at hb
      exact mul_le_mul hb ((pow_le_pow_left₀ (Nat.cast_nonneg _) hn' i).trans
        (pow_le_pow_right₀ h.one (Nat.le_of_lt_succ (mem_range.mp hi))))
        (by positivity) hp.le
    _ = _ := by simp

end UniformSquarefree

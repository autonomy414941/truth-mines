module

public import TruthMines.Results.UniformSquarefree.Moduli

/-! # Summing the local error over the small residual moduli -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

theorem small_total (d L : ℕ) {A δ : ℝ} (hA : 0 < A) (he : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {f N H}, Input f d N H → ∀ {k D : ℕ}, 0 < k → 0 < D → (D : ℝ) ≤ A * H^L →
    ∀ s : Finset ℕ, (∀ m ∈ s, 0 < m ∧ (residual m D : ℝ) ≤ window k N) →
      ∑ m ∈ s, changeAt f k N m ≤ C * window k N * H^(δ+δ) := by
  obtain ⟨B,hB,hb⟩ := divisor_cost.height hA L he
  have h₁ : 1 ≤ (d : ℝ) + 1 := by simp
  obtain ⟨K,hK,hh⟩ := SmallCost.height (prime_cost h₁) hA (L+1) he
  refine ⟨B * (3 * (K + d)),by positivity,?_⟩
  intro f N H hi k D hk hd hD s hs
  have hp := zero_lt_one.trans_le hi.one
  have hw := window_pos hi.pos k
  have hu := one_le_rpow hi.one he.le
  have hc : (#s : ℝ) ≤ (B * H^δ) * window k N :=
    (moduli_card hd hw.le hs).trans (mul_le_mul_of_nonneg_right (hb hi.one hd hD) hw.le)
  calc
    _ ≤ ∑ _ ∈ s, 3 * (K + d) * H^δ := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm',ht⟩ := hs m hm
      have hmH : (m : ℝ) ≤ A * H^(L+1) := by
        rw [pow_succ,← mul_assoc]
        have hl : (N : ℝ) ≤ H := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) N] :
          (N : ℝ) ≤ 2 * N) hi.fits
        exact (modulus_le hd ht).trans (mul_le_mul hD ((window_le hk hi.pos).trans hl)
          hw.le (by positivity))
      refine (change_small hi.ne_zero hi.degree k N hm').trans ?_
      have hx := hh hi.one hm' hmH
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) d) hu]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,Real.rpow_add hp]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (le_of_eq (by ring))

end UniformSquarefree

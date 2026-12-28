module

public import TruthMines.Results.UniformSquarefree.Amplify

/-! # The absolute discrepancy on an arbitrary finite collection of moduli -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma finite_bound (d : ℕ) {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f N H}, Input f d N H →
      ∀ s : Finset ℕ, (∀ m ∈ s, 0 < m) → errors f k N s ≤ C * window k N * H ^ ε := by
  let δ := min ε (1/4)
  have hd : 0 < δ := lt_min he (by norm_num)
  let q := (2 : ℝ)^(1/(k : ℝ)+δ)
  have hq : q < 2 := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have ha := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hk'
    have hb : δ ≤ 1/4 := min_le_right ..
    exact (rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by linarith : 1/(k : ℝ)+δ < 1)).trans_eq (Real.rpow_one _)
  obtain ⟨A,hA,h⟩ := doubling d hk hd
  let C := A / (2-q)
  have hC : 0 < C := div_pos hA (sub_pos.mpr hq)
  have heq : C * (2-q) = A := div_mul_cancel₀ _ (sub_pos.mpr hq).ne'
  refine ⟨C,hC,?_⟩
  intro f N H hi s hs
  have hw := window_pos hi.pos k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hi.one
    (show δ ≤ ε from min_le_left ..)) (mul_pos hC hw).le)
  refine bounded_excess (E := fun n => errors f k n s) hi
    (fun n Y => C * window k n * Y^δ) (M := ∑ m ∈ s, (rho f (m^k) + f.natDegree)) ?_ ?_ ?_
  · exact fun n => sum_le_sum (fun m hm => small_error hi.ne_zero k n (hs m hm))
  · intro n Y hy
    have hn := window_pos hy.pos k
    have hp := zero_lt_one.trans_le hy.one
    exact mul_nonneg (mul_pos hC hn).le (by positivity)
  intro n Y hy
  rw [mul_assoc C, mul_assoc C,window_twice _ _ hy.one]
  have hu := h hy s hs
  rw [← heq] at hu
  unfold q at hu
  linarith

end UniformSquarefree

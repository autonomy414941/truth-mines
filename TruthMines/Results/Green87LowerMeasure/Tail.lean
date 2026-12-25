module

public import TruthMines.Results.Green87LowerMeasure.Barrier
public import TruthMines.Results.Green87LowerMeasure.Collisions

/-! Persistence through an arbitrary number of further blocks. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

def margin (n : ℕ) (a : List ℤ) := 1 - (2:ℝ)^(370*n) * (1 - tau a)

lemma payoff_nonneg (n : ℕ) (c : ℝ) (i : ℕ) (a : List ℤ) : 0 ≤ payoff n c i a := by
  have hh : 0 ≤ renew (i-a.length) := le_trans (by positivity) (renew_lower _)
  have ht : 0 ≤ tau a := by unfold tau; positivity
  unfold payoff
  split <;> positivity

lemma margin_le (n : ℕ) (a : List ℤ) : margin n a ≤ 1 :=
  sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr (tau_le _)))

lemma terminal (n : ℕ) (hn : 1 ≤ n) {c : ℝ} (hc : c ≤ 1)
    (t i : ℕ) (a : List ℤ) (hi : a.length+t ≤ i) :
    (t*margin n a - pen t) / 4 ≤ payoff n c i a := by
  by_cases hv : margin n a ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) t) hv
    exact le_trans (by linarith [pen_nonneg t]) (payoff_nonneg ..)
  have hm : 1 - 1 / (2:ℝ)^(370*n) ≤ tau a := by
    have hh : 1 - tau a ≤ 1 / (2:ℝ)^(370*n) := by
      rw [le_div_iff₀ (by positivity)]
      unfold margin at hv
      linarith
    linarith
  have hh : 1/2 ≤ tau a := by
    have ht : (2:ℝ)^1 ≤ 2^(370*n) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one] at ht
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) ht
    linarith
  have ht : 1/2 ≤ tau a ^ c := by
    have h := rpow_le_rpow_of_exponent_ge (by linarith : 0 < tau a) (tau_le _) hc
    rw [Real.rpow_one] at h
    exact hh.trans h
  have hu : (t:ℝ)/2 ≤ renew (i-a.length) := by
    have h : (t:ℝ) ≤ ↑(i-a.length) := Nat.cast_le.mpr (by omega)
    linarith [renew_lower (i-a.length)]
  rw [payoff, ite_eq_left hm]
  exact le_trans (by linarith [pen_nonneg t,
    mul_le_mul_of_nonneg_left (margin_le n a) (Nat.cast_nonneg (α:=ℝ) t)])
    (mul_le_mul hu ht (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) t)]))

lemma scaled_cost (n t i : ℕ) (a : List ℤ)
    (hi : i = a.length + 370*n + 1040 + t) :
    ((t:ℝ)+1) * 2^(370*n) * cost i a ≤ (3/4:ℝ)^t / 64 := by
  subst i
  simp only [cost, pow_add]
  rw [div_pow]
  field_simp
  have he := height_decay t
  rw [div_pow] at he
  field_simp at he
  have h : (4:ℝ)^t = 2^t * 2^t := by rw [← mul_pow]; norm_num
  refine le_trans (b := (2:ℝ)^10 * 2^t * 3^t) ?_ (by gcongr <;> norm_num)
  nlinarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^t),
    pow_pos (by norm_num : (0:ℝ) < 3) t]

private lemma tail_step (n t i j : ℕ) (a : List ℤ)
    (hi : i = a.length + 370*n + 1040 + t) (f : List ℤ → ℝ)
    (ih : ∀ a' : List ℤ, a'.length = a.length+j →
      (↑(t+1-j) * margin n a' - pen (t+1-j))/4 ≤ f a') :
    ((↑(t+1-j):ℝ)*margin n a - pen (t+1-j) - (3/4:ℝ)^t / 64 * 2^j) / 4 ≤
      draws i f j a := by
  let z := t+1-j
  apply le_trans _ (draws_affine i j f a (((z:ℝ) - pen z)/4) ((z:ℝ)*2^(370*n)/4)
    (by positivity) (by
      intro a' h'
      refine le_trans (le_of_eq ?_) (ih a' h')
      unfold margin z
      ring))
  have hz : (z:ℝ) ≤ (t:ℝ)+1 := by exact_mod_cast Nat.sub_le (t+1) j
  have hp : 0 ≤ cost i a := by unfold cost; positivity
  have hl : (z:ℝ) * 2^(370*n) * cost i a ≤ (3/4:ℝ)^t / 64 := by
    exact le_trans (by gcongr) (scaled_cost n t i a hi)
  have hm := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)^j)
  change ((z:ℝ)*margin n a - pen z - (3/4:ℝ)^t / 64 * 2^j) / 4 ≤ _
  unfold margin
  linarith [show 0 ≤ (z:ℝ) * 2^(370*n) * cost i a by positivity]

lemma tail_lower (n : ℕ) (hn : 1 ≤ n) {c : ℝ} (hc : c ≤ 1)
    (l t i : ℕ) (a : List ℤ) (hi : i = a.length + 370*n + 1040 + t) :
    (t*margin n a - pen t) / 4 ≤ walk (payoff n c) l i a := by
  induction l generalizing t i a with
  | zero => rw [walk_zero]; exact terminal n hn hc t i a (by omega)
  | succ l ih =>
    by_cases h : 0 < (t:ℝ)*margin n a - pen t
    · rw [walk_succ, le_div_iff₀ (exp_pos _), div_mul_eq_mul_div, mul_comm _ (exp 1)]
      apply le_trans (div_le_div_of_nonneg_right (pen_step (margin n a) t h) (by norm_num))
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (range_mono (show t+2 ≤ i+2-a.length by omega))
        (fun j _ _ => div_nonneg
          (draws_nonneg _ (walk_nonneg (payoff_nonneg n c) _ _) _ _) (by positivity)))
      rw [Finset.sum_div]
      apply sum_le_sum
      intro j hj
      rw [div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply tail_step n t i j a hi
      intro a' h'
      exact ih (t+1-j) (i+1) a' (by have := mem_range.mp hj; omega)
    · exact le_trans (by linarith) (walk_nonneg (payoff_nonneg n c) _ _ _)

end TruthMines.Results.Green87LowerMeasure

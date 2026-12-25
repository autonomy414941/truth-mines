module

public import TruthMines.Results.Green87LowerMeasure.Poisson

/-! A convex correction to the linear height function. Its gain on a
zero-arrival block compensates for subset-sum collisions in all other cases. -/
@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure
open Finset Real

def pen (t : ℕ) : ℝ := 3 * (1 - (3/4:ℝ)^t)

lemma pen_zero : pen 0 = 0 := by norm_num [pen]

lemma pen_succ (t : ℕ) : pen (t+1) = pen t + (3/4:ℝ)^(t+1) := by
  unfold pen
  rw [pow_succ]
  ring

lemma pen_nonneg (t : ℕ) : 0 ≤ pen t := by
  induction t with
  | zero => rw [pen_zero]
  | succ t ih => rw [pen_succ]; positivity

lemma pen_chord {u t : ℕ} (hut : u ≤ t) :
    pen u + ((t:ℝ)-u) * (3/4:ℝ)^t ≤ pen t := by
  induction t with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hut; simp
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hut with rfl|hlt
    · simp
    have hu : (u:ℝ) ≤ t := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (Nat.le_succ t))
      (sub_nonneg.mpr hu)
    rw [pen_succ, Nat.cast_succ]
    rw [Nat.succ_eq_add_one] at hp
    linarith [ih (Nat.lt_succ_iff.mp hlt)]

lemma pen_tangent (F : ℝ) (t j : ℕ) (hj : j ≤ t+1) :
    t*F - pen t + (1-j)*(F - (3/4:ℝ)^t) + (if j=0 then (3/4:ℝ)^t/4 else 0)
      ≤ (↑(t+1-j) : ℝ)*F - pen (t+1-j) := by
  rw [Nat.cast_sub hj, Nat.cast_succ]
  split
  · subst j
    rw [Nat.sub_zero, pen_succ, pow_succ, Nat.cast_zero]
    linarith
  · rename_i h
    have he := pen_chord (show t+1-j ≤ t by omega)
    rw [Nat.cast_sub hj, Nat.cast_succ] at he
    linarith

lemma height_decay (t : ℕ) :
    ((t:ℝ)+1) ≤ 2 * (3/2:ℝ)^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.cast_succ, pow_succ]
    linarith [one_le_pow₀ (n := t) (by norm_num : (1:ℝ) ≤ 3/2)]

/-- One step of the barrier estimate, including the sum of loss allowances. -/
lemma pen_step (F : ℝ) (t : ℕ) (h : 0 < (t:ℝ)*F - pen t) :
    exp 1 * (t*F - pen t) ≤
      ∑ j ∈ range (t+2),
        ((↑(t+1-j):ℝ)*F - pen (t+1-j) - (3/4:ℝ)^t / 64 * 2^j) / j.factorial := by
  let v : ℝ := t*F - pen t
  let s : ℝ := F - (3/4:ℝ)^t
  have ht : v ≤ t*s := by
    have hh := pen_chord (Nat.zero_le t)
    rw [pen_zero, Nat.cast_zero] at hh
    unfold v s
    linarith
  have hs : 0 ≤ s := by
    by_contra! hneg
    exact (h.trans_le ht).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le)
  have he : (∑ j ∈ range (t+2), (2:ℝ)^j / j.factorial) ≤ 16 := by
    refine (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2) _).trans ?_
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_lt_three, exp_pos 1]
  have hb : (∑ j ∈ range (t+2), (3/4:ℝ)^t/64 * (2^j / j.factorial)) ≤
      ∑ j ∈ range (t+2), (if j=0 then (3/4:ℝ)^t/4 else 0) / j.factorial := by
    rw [← Finset.mul_sum, sum_eq_single_of_mem (f := fun j : ℕ => (if j=0 then (3/4:ℝ)^t/4 else 0) / j.factorial) 0 (by simp)]
    · simp only [↓reduceIte, Nat.factorial_zero, Nat.cast_one, div_one]
      exact le_trans (mul_le_mul_of_nonneg_left he (by positivity)) (by linarith)
    · intro j _ hj
      simp [hj]
  refine (linear_lower t h.le hs ht).trans ?_
  refine le_trans (le_add_of_nonneg_right (sub_nonneg.mpr hb)) ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_div_assoc, ← sub_div, ← add_div]
  exact div_le_div_of_nonneg_right
    (by linarith [pen_tangent F t j (show j ≤ t+1 by have := mem_range.mp hj; omega)])
    (by positivity)

end TruthMines.Results.Green87LowerMeasure

module

public import TruthMines.MetricVoting.Four.Statement
import TruthMines.MetricVoting.Geometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four candidates, necessity of the extremal-family inequality

We lift arbitrary nonnegative real weights on the five ballot types to a limit
of finite electorates. Each benchmark uses a singleton cut and the same profile.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.Four

open Finset

private def favorite {V : Type} (P : V → C → ℕ) (h : Valid P) (i : C) : Cut P where
  charged v := decide (0 < P v i)
  outside j := decide (j ≠ i)
  last v := P v i
  after_out v j hj := by simp [mt (congrArg (P v)) (ne_of_gt hj)]
  free v j hv hj := by
    have H := (h v).1
    simp at hv hj
    have hn := mt (@H j i) hj
    omega

private def gap (D : ℝ) (r : C → ℕ) (i j : C) : ℝ :=
  (if r i < r j then 2 else 0) + (1 - D) * (if 0 < r i then 1 else 0)

private theorem excess {V : Type} [Fintype V] (P : V → C → ℕ) (h : Valid P)
    (D : ℝ) (i j : C) :
    ∑ v, gap D (P v) i j =
      (favorite P h i).sumCost j - D * (favorite P h i).sumCost i := by
  simp only [Cut.sumCost, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [gap, favorite, Cut.base, decide_eq_true_eq, lt_self_iff_false, ite_false]
  by_cases hx : P v i < P v j <;> by_cases hy : 0 < P v i <;> simp [hx, hy]
  ring

private theorem finite_test {D : ℝ} (hd : Attainable D) (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i) {V : Type} [Fintype V] (P : V → C → ℕ) (h : Valid P) :
    ∃ j, ∑ v, ∑ i, w i * gap (max D 0) (P v) i j ≤ 0 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he => exact ⟨0, by simp⟩
  | inr hn =>
    obtain ⟨p, hp⟩ := hd V P h
    have row (i : C) : ∑ j, p.prob j * (∑ v, gap (max D 0) (P v) i j) ≤ 0 := by
      simp only [excess P h, mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul, sub_nonpos]
      by_contra! hlt
      obtain ⟨d,a,hd',_,_,hh⟩ := (favorite P h i).beats h p i hlt
      exact hh.not_ge (hp d hd' a)
    let f (j : C) := ∑ v, ∑ i, w i * gap (max D 0) (P v) i j
    have H : ∑ j, p.prob j * f j ≤ 0 := by
      have hh (j : C) : f j = ∑ i, w i * ∑ v, gap (max D 0) (P v) i j := by
        unfold f
        rw [sum_comm]
        simp only [mul_sum]
      simp only [hh, mul_sum, mul_left_comm (p.prob _) (w _)]
      rw [sum_comm]
      apply sum_nonpos
      intro i _
      simpa only [mul_sum] using mul_nonpos_of_nonneg_of_nonpos (hw i) (row i)
    obtain ⟨j,_,hj⟩ := univ.exists_min_image f univ_nonempty
    refine ⟨j, le_trans ?_ H⟩
    calc
      f j = ∑ k, p.prob k * f j := by rw [← sum_mul, p.total, one_mul]
      _ ≤ _ := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hj k hk) (p.nonneg k)

private theorem real_weights (f : Fin 5 → C → ℝ)
    (h : ∀ n : Fin 5 → ℕ, ∃ j, ∑ i, (n i : ℝ) * f i j ≤ 0)
    (q : Fin 5 → ℝ) (hq : ∀ i, 0 ≤ q i) : ∃ j, ∑ i, q i * f i j ≤ 0 := by
  by_contra! hall
  let g (j : C) := ∑ i, q i * f i j
  obtain ⟨a,_,ha⟩ := univ.exists_min_image g univ_nonempty
  let B := ∑ i, ∑ j, |f i j|
  obtain ⟨N,hN⟩ := exists_nat_gt (B / g a)
  have hpos : 0 < g a := hall a
  obtain ⟨j,hj⟩ := h (fun i => ⌊N * q i⌋₊)
  have bound : N * g j - ∑ i, (⌊N * q i⌋₊ : ℝ) * f i j ≤ B := by
    unfold B g
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc, ← sub_mul]
    have hn : 0 ≤ N * q i - (⌊N * q i⌋₊ : ℝ) :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) (hq i)))
    have hu : N * q i - (⌊N * q i⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (N * q i)]
    calc
      _ ≤ 1 * |f i j| := mul_le_mul_of_nonneg_left (le_abs_self _) hn |>.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      _ ≤ _ := by
        rw [one_mul]
        exact single_le_sum (f := fun t => |f i t|) (fun _ _ => abs_nonneg _) (mem_univ j)
  have hlt := (div_lt_iff₀ hpos).mp hN
  have ha' := mul_le_mul_of_nonneg_left (ha j (mem_univ j)) (Nat.cast_nonneg (α := ℝ) N)
  linarith

private def orders : Fin 5 → C → ℕ :=
  ![![0,3,2,1], ![0,3,1,2], ![3,0,2,1], ![3,0,1,2], ![3,2,0,1]]

private theorem orders_valid (i : Fin 5) : Function.Injective (orders i) ∧
    ∀ j, orders i j < Fintype.card C := by
  simp only [Function.Injective, C, Fintype.card_fin]
  fin_cases i <;> decide +kernel

private theorem family_test {D : ℝ} (hd : Attainable D) (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i) (q : Fin 5 → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ j, ∑ l, q l * ∑ i, w i * gap (max D 0) (orders l) i j ≤ 0 := by
  refine real_weights (fun l j => ∑ i, w i * gap (max D 0) (orders l) i j) ?_ q hq
  intro n
  let P (v : Σ i, Fin (n i)) := orders v.1
  obtain ⟨j,hj⟩ := finite_test hd w hw P fun v => orders_valid v.1
  refine ⟨j, ?_⟩
  simpa only [P, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hj

private def freq (a b c : ℝ) : Fin 5 → ℝ :=
  ![a*(1-c), a*(a+b+c-1), b*(1-c), b*(a+b+c-1), (a+b)*(1-a-b)]

private def column (x y z u a b c : ℝ) : C → ℝ :=
  ![(1-a)*(y+z+u), a*x+(1-b)*(z+u), a*x+b*y+(1-c)*u, a*x+b*y+c*z]

private theorem evaluate (x y z u a b c D : ℝ) (j : C) :
    ∑ l, freq a b c l * ∑ i, (![x,y,z,u] : C → ℝ) i * gap D (orders l) i j =
      (a+b) * (2 * column x y z u a b c j +
        (1-D)*((1-a)*x+(1-b)*y+(a+b)*z+u)) := by
  fin_cases j <;> norm_num [freq, column, gap, orders, C, Fin.sum_univ_succ] <;> ring

private theorem equal_columns (x y z u a b c : ℝ)
    (ht : x + y + z + u = 1)
    (ha : 2 * (1 - x) * a = (1 - x)^2 + y^2 + z^2 + u^2)
    (hb : 2 * (1 - x) * (z + u) * b = (z + u)^2 + z^2 + u^2)
    (hc : (z + u) * c = u) (hs : 0 < z + u) (j : C) :
    2 * column x y z u a b c j = 1 - x^2 - y^2 - z^2 - u^2 := by
  have H : 1 - x = y + z + u := by linarith
  rw [H] at ha hb
  have h1 : (1-a)*(y+z+u) = a*x+(1-b)*(z+u) := by
    have H' : (y+z+u)*(a-y-b*(z+u)) = 0 := by
      linear_combination ha/2 - hb/2
    have hne : y+z+u ≠ 0 := by
      intro hzero
      rw [hzero] at ha
      nlinarith [sq_nonneg y, sq_nonneg z, sq_nonneg u, sq_pos_of_pos hs]
    have h0 := (mul_eq_zero.mp H').resolve_left hne
    linear_combination -a * ht - h0
  have h2 : a*x+(1-b)*(z+u) = a*x+b*y+(1-c)*u := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination -hb/2 + u * hc
  have h3 : a*x+b*y+(1-c)*u = a*x+b*y+c*z := by linear_combination -hc
  have hbase : 2*((1-a)*(y+z+u)) = 1-x^2-y^2-z^2-u^2 := by
    linear_combination -ha + (x-y-z-u+1)*ht
  fin_cases j <;> norm_num [column] <;> linarith

theorem necessary {D : ℝ} (hd : Attainable D) : FamilyBound (max D 0) := by
  intro x y z u a b c hu hz hy hx ht hs ha hb hab hc hcu hac e₁ e₂ e₃
  have hpos : 0 < a + b := by
    have hry : 0 < 1 - x := by linarith
    have hpa : 0 < a := by
      by_contra! h
      nlinarith [sq_pos_of_pos hry, sq_nonneg y, sq_nonneg z, sq_nonneg u,
        mul_nonpos_of_nonneg_of_nonpos hry.le h]
    linarith
  have hq : ∀ i, 0 ≤ freq a b c i := by
    have h0 : 0 ≤ 1 - c := by linarith
    have h1 : 0 ≤ a + b + c - 1 := by linarith
    have h2 : 0 ≤ 1 - a - b := by linarith
    intro i
    fin_cases i <;> norm_num [freq] <;> positivity
  have hw : ∀ i : C, 0 ≤ (![x,y,z,u] : C → ℝ) i := by
    intro i
    fin_cases i <;> norm_num <;> linarith
  obtain ⟨j,hj⟩ := family_test hd _ hw _ hq
  rw [evaluate, equal_columns x y z u a b c ht e₁ e₂ e₃ hs] at hj
  have he := nonpos_of_mul_nonpos_right hj hpos
  linear_combination he + (max D 0 - 1) * ht

end TruthMines.MetricVoting.Four

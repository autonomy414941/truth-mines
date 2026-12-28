module

public import TruthMines.Results.MetricVoting.Model
import TruthMines.Results.MetricVoting.Geometry
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singleton tests for lower bounds on randomized distortion

We pass from finite electorates to real frequencies for any finite list of
ballots. Each benchmark uses one singleton cut of the same profile.
We also evaluate the five ballot types of Charikar and Ramakrishnan,
equation (3), treating the last block as a single name.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.SingletonWitness

open Finset

/-- Only strict realizations with equidistant candidates need be tested. -/
def Equilateral (C : Type) [Fintype C] (D : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (P : V → C → ℕ), Valid P →
    ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
      (∃ r : ℝ, 0 < r ∧ ∀ i j : C, i ≠ j → d.dist (.inr i) (.inr j) = r) →
      ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a

section
variable {C I : Type} [Fintype C] [DecidableEq C] [Nonempty C] [Fintype I]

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

/-- Excess over D times the cost of the favored candidate i, before perturbation. -/
def gap (D : ℝ) (r : C → ℕ) (i j : C) : ℝ :=
  (if r i < r j then 2 else 0) + (1 - D) * (if 0 < r i then 1 else 0)

omit [Nonempty C] in
private theorem excess {V : Type} [Fintype V] (P : V → C → ℕ) (h : Valid P)
    (D : ℝ) (i j : C) :
    ∑ v, gap D (P v) i j =
      (favorite P h i).sumCost j - D * (favorite P h i).sumCost i := by
  simp only [Cut.sumCost, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [gap, favorite, Cut.base, decide_eq_true_eq, lt_self_iff_false, ite_false]
  by_cases hx : P v i < P v j <;> by_cases hy : 0 < P v i <;> simp [hx, hy]
  ring

/-- For one profile, a lottery robust to equilateral candidate metrics
gives a column with nonpositive weighted singleton excess. This is the
finite test used by `family_test` before passing to real ballot weights.
Keeping the profile fixed here permits restrictions on its rankings. -/
theorem profile_test {D : ℝ} (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i) {V : Type} [Fintype V] (P : V → C → ℕ) (h : Valid P)
    (hd : Nonempty V → ∃ p : Lottery C, ∀ d : MetricSpace (V ⊕ C), Realizes P d →
      (∃ r : ℝ, 0 < r ∧ ∀ i j : C, i ≠ j → d.dist (.inr i) (.inr j) = r) →
      ∀ a : C, ∑ j, p.prob j * cost d j ≤ D * cost d a) :
    ∃ j, ∑ v, ∑ i, w i * gap (max D 0) (P v) i j ≤ 0 := by
  classical
  cases isEmpty_or_nonempty V with
  | inl he => exact ⟨Classical.arbitrary C, by simp⟩
  | inr hn =>
    obtain ⟨p, hp⟩ := hd hn
    have row (i : C) : ∑ j, p.prob j * (∑ v, gap (max D 0) (P v) i j) ≤ 0 := by
      simp only [excess P h, mul_sub, sum_sub_distrib, ← sum_mul, p.total, one_mul, sub_nonpos]
      by_contra! hlt
      obtain ⟨d,a,hd',_,_,⟨r,hr,he⟩,hh⟩ := (favorite P h i).beats_preserving h p i hlt
      have he' (j k : C) (hjk : j ≠ k) : d.dist (.inr j) (.inr k) = r := by
        apply he j k hjk
        simp only [favorite,decide_eq_true_eq]
        by_cases hj : j = i
        · exact Or.inr (fun hk => hjk (hj.trans hk.symm))
        exact Or.inl hj
      exact hh.not_ge (hp d hd' ⟨r,hr,he'⟩ a)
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

omit [DecidableEq C] in
theorem real_weights (f : I → C → ℝ)
    (h : ∀ n : I → ℕ, ∃ j, ∑ i, (n i : ℝ) * f i j ≤ 0)
    (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) : ∃ j, ∑ i, q i * f i j ≤ 0 := by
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

/-- A fixed weighted collection of singleton benchmarks must admit at least
one column with nonpositive mean excess, even for real ballot weights. -/
theorem family_test {D : ℝ} (hd : Equilateral C D) (orders : I → C → ℕ)
    (orders_valid : Valid orders) (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∃ j, ∑ l, q l * ∑ i, w i * gap (max D 0) (orders l) i j ≤ 0 := by
  refine real_weights (fun l j => ∑ i, w i * gap (max D 0) (orders l) i j) ?_ q hq
  intro n
  let P (v : Σ i, Fin (n i)) := orders v.1
  have valid : Valid P := fun v => orders_valid v.1
  obtain ⟨j,hj⟩ := profile_test w hw P valid (fun _ => hd _ P valid)
  refine ⟨j, ?_⟩
  simpa only [P, Fintype.sum_sigma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using hj

end

def orders : Fin 5 → Fin 4 → ℕ :=
  ![![0,3,2,1], ![0,3,1,2], ![3,0,2,1], ![3,0,1,2], ![3,2,0,1]]

theorem orders_valid : Valid orders := by
  intro i
  simp only [Function.Injective, Fintype.card_fin]
  fin_cases i <;> decide +kernel

def freq (a b c : ℝ) : Fin 5 → ℝ :=
  ![a*(1-c), a*(a+b+c-1), b*(1-c), b*(a+b+c-1), (a+b)*(1-a-b)]

theorem freq_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hc : c ≤ 1) (hac : 1 ≤ a+b+c) (l : Fin 5) : 0 ≤ freq a b c l := by
  have h₀ : 0 ≤ 1-c := by linarith
  have h₁ : 0 ≤ a+b+c-1 := by linarith
  have h₂ : 0 ≤ 1-a-b := by linarith
  fin_cases l <;> norm_num [freq] <;> positivity

def column (x y z u a b c : ℝ) : Fin 4 → ℝ :=
  ![(1-a)*(y+z+u), a*x+(1-b)*(z+u), a*x+b*y+(1-c)*u, a*x+b*y+c*z]

theorem evaluate (x y z u a b c D : ℝ) (j : Fin 4) :
    ∑ l, freq a b c l * ∑ i, (![x,y,z,u] : Fin 4 → ℝ) i * gap D (orders l) i j =
      (a+b) * (2 * column x y z u a b c j +
        (1-D)*((1-a)*x+(1-b)*y+(a+b)*z+u)) := by
  fin_cases j <;> norm_num [freq, column, gap, orders, Fin.sum_univ_succ] <;> ring

/-- With total block mass v, each block candidate sees another
(v-r*v)/2 weight in expectation within the block. The correction
vanishes for a single name. -/
theorem equal_columns {x y z v r a b c : ℝ}
    (ht : x+y+z+v = 1) (he : 0 < 1-x) (hs : 0 < z+v)
    (ha : 2*(1-x)*a = (1-x)^2+y^2+z^2+r*v^2)
    (hb : 2*(1-x)*(z+v)*b = (z+v)^2+z^2+r*v^2)
    (hc : 2*(z+v)*c = v+r*v) (j : Fin 4) :
    2 * column x y z v a b c j + (if j = 3 then v-r*v else 0) =
      1-x^2-y^2-z^2-r*v^2 := by
  have h₁ : (1-a)*(y+z+v) = a*x+(1-b)*(z+v) := by
    apply mul_left_cancel₀ he.ne'
    linear_combination hb/2 - ha/2 + ((1-x-y+z+v)/2 - a*(1-x))*ht
  have h₂ : a*x+(1-b)*(z+v) = a*x+b*y+(1-c)*v := by
    apply mul_left_cancel₀ hs.ne'
    linear_combination -hb/2 + v*hc/2 - b*(z+v)*ht
  have h₃ : 2*(a*x+b*y+(1-c)*v) = 2*(a*x+b*y+c*z)+(v-r*v) := by
    linear_combination -hc
  have hbase : 2*((1-a)*(y+z+v)) = 1-x^2-y^2-z^2-r*v^2 := by
    linear_combination -ha + 2*(1-a)*ht
  fin_cases j <;> norm_num [column] <;> linarith

end TruthMines.MetricVoting.SingletonWitness

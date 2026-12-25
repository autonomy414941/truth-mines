module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# The shifted sign matrix of a book-avoiding colouring

For a gap of four the off-diagonal entries of the square are at most −1.
The difference from −1 measures the number of unused pages on that spine.
-/

@[expose] public section

namespace TruthMines.Results.BookRamsey

open Finset

/-- The diagonal shift encodes the degree deviations. -/
structure System (V : Type*) [Fintype V] where
  M : V → V → ℤ
  y : V → ℤ
  D : V → V → ℤ
  sym : ∀ i j, M i j = M j i
  sign : ∀ i j, i ≠ j → M i j = 1 ∨ M i j = -1
  diag : ∀ i, M i i = 2 + 2 * y i
  row : ∀ i, ∑ j, M i j = 4 * y i
  dsym : ∀ i j, D i j = D j i
  dnn : ∀ i j, 0 ≤ D i j
  dz : ∀ i, D i i = 0
  dot : ∀ i j, i ≠ j → ∑ k, M i k * M j k = -1 - 4 * D i j

namespace System

variable {V : Type*} [Fintype V] (s : System V)

def d (i : V) := ∑ j, s.D i j

def T := ∑ i, |s.y i|
def Y := ∑ i, s.y i
def Q := ∑ i, s.y i ^ 2

theorem dn (i : V) : 0 ≤ s.d i := sum_nonneg fun j _ => s.dnn i j

theorem gram [DecidableEq V] (i j : V) :
    ∑ k, s.M i k * s.M j k =
    (if j = i then (Fintype.card V : ℤ) + 4 * (1 + s.y i)^2 else 0) - 1 - 4 * s.D i j := by
  by_cases h : j = i
  · subst j
    have e (k : V) : s.M i k * s.M i k =
        1 + if k = i then 4 * (1 + s.y i)^2 - 1 else 0 := by
      by_cases hk : k = i
      · subst k; rw [s.diag, ite_eq_left rfl]; ring
      rw [ite_eq_right hk]
      rcases s.sign i k (Ne.symm hk) with a | a <;> rw [a] <;> decide
    simp [e, sum_add_distrib, s.dz]
    ring
  rw [ite_eq_right h, s.dot i j (Ne.symm h)]; ring

theorem times_y (i : V) :
    ∑ j, s.M i j * s.y j = (1 + s.y i)^2 - s.d i := by
  classical
  have eq := sum_congr (s₁ := univ) rfl (fun j _ => s.gram i j)
  rw [sum_comm] at eq
  have col (j : V) : ∑ i, s.M i j = 4 * s.y j := by
    simpa only [s.sym j] using s.row j
  simp_rw [← mul_sum, col] at eq
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum] at eq
  unfold d
  simp_rw [← mul_assoc, mul_comm _ (4 : ℤ), mul_assoc, ← mul_sum] at eq
  linarith

theorem budget : ∑ i, s.d i = Fintype.card V + 2 * s.Y - 3 * s.Q := by
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => s.times_y i)
  rw [sum_comm] at eq
  have col (j : V) : ∑ i, s.M i j = 4 * s.y j := by
    simpa only [s.sym j] using s.row j
  simp_rw [← sum_mul, col, mul_assoc, ← sq, ← mul_sum,
    show ∀ z : ℤ, (1+z)^2 = 1 + 2*z + z^2 from fun z => by ring] at eq
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← mul_sum] at eq
  unfold Y Q
  linarith

theorem row_bound (i : V) : s.d i + s.y i ^ 2 ≤ s.T + 1 - |s.y i| := by
  classical
  have e (j : V) : -(s.M i j * s.y j) ≤ |s.y j| -
      if j = i then |s.y i| + (2 + 2 * s.y i) * s.y i else 0 := by
    by_cases h : j = i
    · subst j; rw [s.diag, ite_eq_left rfl]; linarith
    rw [ite_eq_right h]
    rcases s.sign i j (Ne.symm h) with a | a
    · rw [a]; linarith [neg_le_abs (s.y j)]
    · rw [a]; linarith [le_abs_self (s.y j)]
  have l := sum_le_sum (s := univ) (fun j _ => e j)
  rw [sum_neg_distrib, s.times_y, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ i)] at l
  unfold T
  linarith

/-- The energy lost at a vertex when the signed row sum is bounded by its
absolute sum. The second term accounts for the two possible signs of y. -/
def loss (t x r : ℤ) :=
  (r+x^2-|x|)*(t+1-r-x^2-|x|) +
  4*(x*(x-1)*(x+1)^2) + 4*x*r + 2*(|x|-x)*(t-1)

private theorem loss_bounds (t x r : ℤ) (hr : 0 ≤ r)
    (hb : r+x^2 ≤ t+1-|x|) :
    0 ≤ loss t x r ∧ (loss t x r = 0 →
      (x = 0 → r = 0 ∨ r = t+1) ∧ (x = 1 → r = 0) ∧ (x = -1 → r = t-1)) := by
  have ha : 0 ≤ (r+x^2-|x|)*(t+1-r-x^2-|x|) := by
    apply mul_nonneg _ (by linarith)
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
      by_cases he : x = 0
      · subst x; simpa using hr
      nlinarith [show 1 ≤ x by omega]
    rw [abs_of_neg h]; nlinarith [show x ≤ -1 by omega]
  have hp : 0 ≤ x*(x-1)*(x+1)^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    rcases le_or_gt x 0 with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
    · exact mul_nonneg h.le (by omega)
  have hc : 0 ≤ 4*x*r + 2*(|x|-x)*(t-1) := by
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]; nlinarith
    rw [abs_of_neg h] at hb ⊢
    have le : r ≤ t-1 := by nlinarith [show x ≤ -1 by omega]
    nlinarith
  unfold loss
  refine ⟨by linarith, fun hz => ?_⟩
  have ae : (r+x^2-|x|)*(t+1-r-x^2-|x|) = 0 := by linarith
  have ce : 4*x*r + 2*(|x|-x)*(t-1) = 0 := by linarith
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst x; simp at ae; omega
  · subst x; norm_num at ce; omega
  · subst x; norm_num at ce; omega

def flux (i : V) := ∑ j, s.D i j * (s.y i - s.y j)^2

theorem energy (i : V) :
    ∑ j, s.M i j * ((1+s.y j)^2 - s.d j) =
    (Fintype.card V + 4*(1+s.y i)^2) * s.y i - s.Y - 4*∑ j, s.D i j * s.y j := by
  classical
  simp_rw [← s.times_y]
  have swap (j : V) : s.M i j * ∑ k, s.M j k * s.y k =
      ∑ k, s.M i j * s.M k j * s.y k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc, s.sym j k]
  simp_rw [swap]
  rw [sum_comm]
  simp_rw [← sum_mul, s.gram i, sub_mul, ite_mul, zero_mul, one_mul, mul_assoc]
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, Y]

set_option maxHeartbeats 800000 in
private theorem conservation :
    ∑ i, (loss s.T (s.y i) (s.d i) + 2*s.flux i) =
    -((Fintype.card V : ℤ)+2*s.T-3)*(s.Q-s.T) - (s.T-s.Y)*(s.T+s.Y) := by
  let f (i : V) := (1+s.y i)^2 - s.d i
  have sqsum : ∑ i, f i ^ 2 = ∑ i, ((Fintype.card V + 4*(1+s.y i)^2) * s.y i - s.Y -
      4*∑ j, s.D i j * s.y j) * s.y i := by
    simp_rw [← s.energy]
    change _ = ∑ i, (∑ j, s.M i j * f j) * s.y i
    simp_rw [sum_mul]
    rw [sum_comm (f := fun i j => s.M i j * f j * s.y i)]
    refine sum_congr rfl fun i _ => ?_
    have e (j : V) : s.M j i * f i * s.y j = f i * (s.M i j * s.y j) := by
      rw [s.sym j i]; ring
    simp_rw [e, ← mul_sum, s.times_y]
    simp [f, sq]
  have fluxsum : ∑ i, s.flux i = ∑ i, (2*s.d i*s.y i^2 -
      2*(∑ j, s.D i j * s.y j)*s.y i) := by
    have e (i j : V) : s.D i j * (s.y i - s.y j)^2 =
        s.D i j * s.y i ^ 2 + s.D j i * s.y j ^ 2 -
        2 * (s.D i j * s.y j) * s.y i := by rw [s.dsym j i]; ring
    unfold flux
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum]
    rw [sum_comm (f := fun i j => s.D j i * s.y j ^ 2)]
    simp_rw [← sum_mul, d, mul_assoc, ← mul_sum]
    ring
  have expand (i : V) : loss s.T (s.y i) (s.d i) =
      1 + s.y i^2 - (s.T+1)*|s.y i| + (s.T-1)*(s.d i+s.y i^2) - f i^2 +
      4*(1+s.y i)^2*s.y i^2 - 4*s.d i*s.y i^2 +
      2*(s.T-1)*(|s.y i|-s.y i) := by
    unfold loss f
    rcases le_or_gt 0 (s.y i) with h|h
    · rw [abs_of_nonneg h]; ring
    rw [abs_of_neg h]; ring
  simp_rw [expand, sum_add_distrib, ← mul_sum]
  rw [fluxsum]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at *
  rw [sqsum]
  have eq (i : V) : (Fintype.card V + 4*(1+s.y i)^2) * s.y i * s.y i =
      Fintype.card V * s.y i^2 + 4*(1+s.y i)^2*s.y i^2 := by ring
  simp only [sub_mul, eq, sum_sub_distrib, sum_add_distrib, ← mul_sum, s.budget,
    mul_assoc]
  unfold T Q Y
  ring

theorem rigidity (hn : 3 < Fintype.card V) :
    (s.Y = s.T ∨ s.Y = -s.T) ∧ s.Q = s.T ∧
    ∀ i, (s.y i = 0 ∨ s.y i = 1 ∨ s.y i = -1) ∧
      (s.y i = 0 → s.d i = 0 ∨ s.d i = s.T + 1) ∧
      (s.y i = 1 → s.d i = 0) ∧ (s.y i = -1 → s.d i = s.T - 1) ∧
      ∀ j, s.y i ≠ s.y j → s.D i j = 0 := by
  have t0 : 0 ≤ s.T := sum_nonneg fun _ _ => abs_nonneg _
  have l : 0 ≤ s.T - s.Y := sub_nonneg.mpr (sum_le_sum fun _ _ => le_abs_self _)
  have r : 0 ≤ s.T + s.Y := by
    unfold T Y; rw [← sum_add_distrib]
    exact sum_nonneg fun i _ => by linarith [neg_le_abs (s.y i)]
  have z (i : V) : 0 ≤ s.y i ^ 2 - |s.y i| := by
    rcases le_or_gt 0 (s.y i) with h|h
    · rw [abs_of_nonneg h]
      by_cases a : s.y i = 0
      · simp [a]
      nlinarith [show 1 ≤ s.y i by omega]
    rw [abs_of_neg h]; nlinarith [show s.y i ≤ -1 by omega]
  have qt : 0 ≤ s.Q - s.T := by
    unfold Q T; rw [← sum_sub_distrib]; exact sum_nonneg fun i _ => z i
  have p := mul_nonneg l r
  have u : 0 < (Fintype.card V : ℤ) + 2*s.T - 3 := by omega
  have v := mul_nonneg u.le qt
  have lf (i : V) := loss_bounds _ _ _ (s.dn i) (s.row_bound i)
  have nf (i j : V) := mul_nonneg (s.dnn i j) (sq_nonneg (s.y i - s.y j))
  have fl (i : V) : 0 ≤ s.flux i := sum_nonneg fun j _ => nf i j
  have nn (i : V) : 0 ≤ loss s.T (s.y i) (s.d i) + 2*s.flux i := by
    linarith [(lf i).1, fl i]
  have tot := sum_nonneg (s := univ) (fun i _ => nn i)
  have b := s.conservation
  have prod : (s.T-s.Y)*(s.T+s.Y) = 0 := by linarith
  have eq : s.Q = s.T := by
    by_contra h
    have := mul_pos u (lt_of_le_of_ne qt (by omega))
    linarith
  rw [eq, sub_self, mul_zero, prod, sub_zero] at b
  refine ⟨by rcases mul_eq_zero.mp prod with e|e <;> omega, eq, ?_⟩
  intro i
  have nul := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp b i (mem_univ i)
  have hz := (lf i).2 (by linarith [fl i, (lf i).1])
  have zy : ∑ j, (s.y j^2 - |s.y j|) = 0 := by
    rw [sum_sub_distrib]; exact sub_eq_zero.mpr eq
  have hy := (sum_eq_zero_iff_of_nonneg (fun j _ => z j)).mp zy i (mem_univ i)
  refine ⟨?_, hz.1, hz.2.1, hz.2.2, fun j hij => ?_⟩
  · rcases le_or_gt 0 (s.y i) with h | h
    · rw [abs_of_nonneg h] at hy
      have : s.y i * (s.y i - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with a|a <;> omega
    rw [abs_of_neg h] at hy
    have : s.y i * (s.y i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with a|a <;> omega
  have hf : s.flux i = 0 := by linarith [(lf i).1, fl i]
  have e := (sum_eq_zero_iff_of_nonneg (fun k _ => nf i k)).mp hf j (mem_univ j)
  exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (sub_ne_zero.mpr hij))

end System
end TruthMines.Results.BookRamsey

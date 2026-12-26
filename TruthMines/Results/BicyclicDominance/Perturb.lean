module

public import TruthMines.Results.BicyclicDominance.Orders

/-!
# Two perturbations, each affecting just one equation beyond the forward chain
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicDominance

open Finset TruthMines.Results.BicyclicCoinvariants
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

variable {m d a b n : ℕ}

private theorem proj_delta (i : Fin m) (f : Columns p (m*s) a b n) :
    proj i ((rotate p (m*s) a b n - 1) f) = (rotate p s a b n - 1) (proj i f) := by
  rw [end_sub, map_sub, end_sub]
  rfl

private theorem proj_delta_pow (i : Fin m) (f : Columns p (m*s) a b n) (k : ℕ) :
    proj i (((rotate p (m*s) a b n - 1)^k) f) = ((rotate p s a b n - 1)^k) (proj i f) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ', pow_succ' (rotate p s a b n - 1), end_mul,
      proj_delta, ih, end_mul]

theorem replicated (A H C : Mat p s) (E : Fin d → Mat p s)
    (i : Fin m) (f : Columns p (m*s) a b n) :
    proj i (operator (repeatMat m A) (repeatMat m H) (repeatMat m C)
      (fun j ↦ repeatMat m (E j)) a b n f) = operator A H C E a b n (proj i f) := by
  have hT : Y p (m*s)*repeatMat m H + (p : Mat p (m*s))*repeatMat m C =
      repeatMat m (Y p s*H+(p : Mat p s)*C) := by
    rw [map_add, map_mul, map_mul, repeat_Y, map_natCast]
  simp only [operator, hT, end_sub, end_add, end_sum, end_mul, map_sub, map_add, map_sum,
    proj_repeat, proj_delta_pow]
  rfl

private theorem first_add (A H C Z : Mat p s) (E : Fin d → Mat p s)
    (f : Columns p s a b n) :
    operator (A+Z) H C E a b n f = operator A H C E a b n f +
      blocks a b n Z ((rotate p s a b n - 1) f) := by
  unfold operator
  rw [map_add (blocks a b n) A Z]
  simp only [end_sub, end_mul, end_add]
  abel

private theorem second_add (A H C Z : Mat p s) (E : Fin d → Mat p s)
    (f : Columns p s a b n) :
    operator A (H+Z) C E a b n f = operator A H C E a b n f -
      blocks a b n (Y p s) (blocks a b n Z f) := by
  unfold operator
  rw [mul_add (Y p s) H Z, add_right_comm (Y p s * H), map_add (blocks a b n) _ (Y p s*Z),
    map_mul (blocks a b n) (Y p s) Z]
  simp only [end_sub, end_mul, end_add]
  abel

theorem first_estimate (A H C : Mat p s) (E : Fin d → Mat p s)
    {S : Grid p s (m+1)} (hs : Shift S) (a b n : ℕ) :
    size (repeatMat (m+1) A + flat S) (repeatMat (m+1) H) (repeatMat (m+1) C)
      (fun j ↦ repeatMat (m+1) (E j)) a b n ≤
      Nat.card (Columns p s a b n) * size A H C E a b n ^ (m+1) := by
  let B := operator (repeatMat (m+1) A + flat S) (repeatMat (m+1) H) (repeatMat (m+1) C)
    (fun j ↦ repeatMat (m+1) (E j)) a b n
  have hr (x : B.ker) (i : Fin m) :
      operator A H C E a b n (proj i.castSucc x.val) =
      -((rotate p s a b n - 1) (proj i.succ x.val)) := by
    have hx : B x.val = 0 := x.property
    have he := congrArg (proj (s := s) i.castSucc) hx
    unfold B at he
    rw [first_add, map_add, replicated, proj_shift hs, proj_delta, map_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [size_ker, size_ker]
  apply chain_bound (operator A H C E a b n) B _ proj_bijective.1
  intro x y i h
  exact (hr x i).trans ((congrArg (fun z ↦ -((rotate p s a b n - 1) z)) h).trans
    (hr y i).symm)

theorem second_estimate (A H C : Mat p s) (E : Fin d → Mat p s)
    {S : Grid p s (m+1)} (hs : Shift S) (a b n : ℕ) :
    size (repeatMat (m+1) A) (repeatMat (m+1) H + flat S) (repeatMat (m+1) C)
      (fun j ↦ repeatMat (m+1) (E j)) a b n ≤
      Nat.card (Columns p s a b n) * size A H C E a b n ^ (m+1) := by
  let B := operator (repeatMat (m+1) A) (repeatMat (m+1) H + flat S) (repeatMat (m+1) C)
    (fun j ↦ repeatMat (m+1) (E j)) a b n
  have hr (x : B.ker) (i : Fin m) :
      operator A H C E a b n (proj i.castSucc x.val) =
      blocks a b n (Y p s) (proj i.succ x.val) := by
    have hx : B x.val = 0 := x.property
    have he := congrArg (proj (s := s) i.castSucc) hx
    unfold B at he
    rw [second_add, map_sub, replicated, ← repeat_Y (m := m+1), proj_repeat, proj_shift hs,
      map_zero] at he
    exact sub_eq_zero.mp he
  rw [size_ker, size_ker]
  apply chain_bound (operator A H C E a b n) B _ proj_bijective.1
  intro x y i h
  exact (hr x i).trans ((congrArg (blocks a b n (Y p s)) h).trans (hr y i).symm)

end TruthMines.Results.BicyclicDominance

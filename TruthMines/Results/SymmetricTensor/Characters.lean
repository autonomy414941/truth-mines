module

public import TruthMines.Results.SymmetricTensor.Statement
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! # Identities of the symmetric power characters -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

open Finset

public lemma recurrence (a : ℝ) (i : ℕ) :
    V a (i+2) = a*V a (i+1) - V a i := by rw [V]

private lemma addition (a : ℝ) (i j : ℕ) :
    V a (i+1)*V a (j+1) = V a i * V a j + V a (i+j+2) := by
  induction i generalizing j with
  | zero => simp only [Nat.zero_add,V]; ring
  | succ i ih =>
    rw [show i+1+j+2 = i+(j+1)+2 by omega]
    specialize ih (j+1)
    rw [recurrence a j] at ih
    rw [recurrence a i]
    linarith only [ih]

variable {ι : Type} (a : ι → ℝ)

/-- Telescoping the character multiplication rule by the two endpoints. -/
private lemma telescope (d k : ℕ) :
    (fun j => V (a j) k * V (a j) (k+2*d)) =
      ∑ r ∈ range (k+1), U a (d+r) := by
  induction k with
  | zero =>
    simp only [zero_add,sum_range_one,add_zero,V,one_mul]
    rfl
  | succ k ih =>
    rw [sum_range_succ,← ih]
    funext j
    simp only [Pi.add_apply,U]
    rw [show k+1+2*d=k+2*d+1 by omega,addition,
      show k+(k+2*d)+2 = 2*(d+(k+1)) by omega]

public lemma even_product (i d : ℕ) : U a i * U a (i+d) =
    ∑ j ∈ range (2*i+1), U a (d+j) := by
  rw [← telescope]
  funext j
  simp only [U,Pi.mul_apply,mul_add]

public lemma square_trace (m : ℕ) : P m a = ∑ j ∈ range (m+1), U a j := by
  have h := telescope a 0 m
  simp only [mul_zero, add_zero, zero_add] at h
  rw [← h]
  funext i
  exact sq _

public lemma U_zero : U a 0 = 1 := by
  funext j
  simp [U,V]

public lemma P_step (m : ℕ) : P (m+1) a = P m a + U a (m+1) := by
  rw [square_trace, sum_range_succ, square_trace]

public lemma next (j : ℕ) :
    a^2 * U a (j+1) = U a j + 2*U a (j+1) + U a (j+2) := by
  funext i
  simp only [U, Pi.pow_apply,Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply]
  rw [show 2*(j+2)=2*j+2+2 by omega, show 2*(j+1)=2*j+2 by omega]
  rw [recurrence (a i) (2*j+2),recurrence (a i) (2*j+1),recurrence (a i) (2*j)]
  ring

public lemma times_square (m : ℕ) :
    a^2 * P m a = 4*P m a - 2 - U a m + U a (m+1) := by
  induction m with
  | zero =>
    funext i
    simp [P,U,V]
    ring
  | succ m ih =>
    rw [P_step, mul_add,ih,next]
    ring

/-- The two high endpoint coefficients here are the only ones
needing the additional character square. -/
public lemma weight_expansion {m : ℕ} (hm : 1 ≤ m) :
    a^4 * (P m a-2) = 16*P m a-14-8*U a 1-2*U a 2-U a (m-1)-5*U a m+
      5*U a (m+1)+U a (m+2) := by
  obtain _ | m := m
  · omega
  have h : a^2 = 1 + U a 1 := by
    funext j
    simp [U,V,sq]
  have h' : a^4 = 2 + 3 * U a 1 + U a 2 := by
    funext j
    simp [U,V]
    ring
  rw [mul_sub,show a^4*P (m+1) a = a^2*(a^2*P (m+1) a) by ring,
    times_square,mul_add,mul_sub,mul_sub,mul_left_comm _ 4,
    times_square,next,next,h',h,Nat.add_sub_cancel]
  ring

public lemma fourth_weight : a^4 = 2 + 3 * U a 1 + U a 2 := by
  funext j
  simp [U,V]
  ring

public lemma eighth_weight : a^8 = 14 + 28*U a 1 + 20*U a 2 + 7*U a 3 + U a 4 := by
  funext j
  simp [U,V]
  ring

end TruthMines.Results.SymmetricTensor

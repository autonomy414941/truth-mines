module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonChessboard
import Mathlib.Tactic

/-!
# Cyclic products of matrix factors

A word in the half-factors of a transfer product has twice the
period of the original torus. Reflection reverses and transposes
its letters.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

open Matrix Finset
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable section

def chain (u : ℕ → Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => 1
  | k+1 => chain u k * u k

theorem chain_succ (u : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    chain u (n+1) = chain u n * u n := rfl

theorem first (u : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    chain u (n+1) = u 0 * chain (fun i => u (i+1)) n := by
  induction n with
  | zero => simp [chain]
  | succ n ih => rw [chain, ih, chain_succ _ n, Matrix.mul_assoc]

theorem append (u : ℕ → Matrix ι ι ℝ) (m n : ℕ) :
    chain u (m+n) = chain u m * chain (fun i => u (m+i)) n := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [← Nat.add_assoc, chain, ih, chain_succ _ n, Matrix.mul_assoc]

theorem congr_chain {u v : ℕ → Matrix ι ι ℝ} {n : ℕ}
    (h : ∀ i < n, u i = v i) : chain u n = chain v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain, chain, h n (by omega), ih fun i hi => h i (by omega)]

theorem reverse_chain (u : ℕ → Matrix ι ι ℝ) (n : ℕ) :
    chain (fun i => (u (n-1-i))ᵀ) n = (chain u n)ᵀ := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [first, chain_succ u n, transpose_mul, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    apply congr_chain
    intro i hi
    rw [show n-(i+1)=n-1-i by omega]

omit [DecidableEq ι] in
theorem hs_pos (A : Matrix ι ι ℝ) : 0 ≤ trace (A * Aᵀ) := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

omit [DecidableEq ι] in
theorem hs_dot (A B : Matrix ι ι ℝ) :
    trace (A * B)^2 ≤ trace (A*Aᵀ) * trace (Bᵀ*B) := by
  rw [trace_mul_comm Bᵀ]
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun p => A p.1 p.2) (fun p => B p.2 p.1)
  simp only [Fintype.sum_prod_type, sq] at h
  simp only [trace, diag_apply, mul_apply, transpose_apply, sq]
  convert h using 2
  rw [Finset.sum_comm]

variable {m : ℕ} [NeZero m]

def atNat (u : ZMod (2*m) → Matrix ι ι ℝ) (k : ℕ) := u k

def cycle (u : ZMod (2*m) → Matrix ι ι ℝ) := trace (chain (atNat u) (2*m))

theorem rotate (u : ZMod (2*m) → Matrix ι ι ℝ) :
    cycle (fun t => u (t+1)) = cycle u := by
  have hm := NeZero.pos m
  have h0 : atNat (fun t => u (t+1)) (2*m-1) = atNat u 0 := by
    dsimp only [atNat]
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*m), ZMod.natCast_self, Nat.cast_zero]
  have h1 : atNat (fun t => u (t+1)) = fun i => atNat u (i+1) := by
    ext i
    simp [atNat]
  unfold cycle
  have hk : 2*m-1+1 = 2*m := by omega
  have h2 : trace (chain (atNat (fun t => u (t+1))) (2*m-1+1)) =
      trace (chain (atNat u) (2*m-1+1)) := by
    rw [chain_succ, first (atNat u), h0, h1, trace_mul_comm]
  rwa [hk] at h2

end

end TruthMines.Core.MeasureTheory.GaugeTheory.HalfTrace

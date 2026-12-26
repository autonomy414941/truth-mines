module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! A factorial pairing and its adjoint differential operators. -/

@[expose] public section


open Finset Module MvPolynomial

namespace TruthMines.Core.Combinatorics.UniformIntegerCoupling
noncomputable section

variable {I : Type} [Fintype I]

abbrev Poly (I : Type) := MvPolynomial I ℝ

def factor (b a : ℕ) : ℝ :=
  if a ≤ b then (a.factorial : ℝ) * (b-a).factorial else 0

def weight (h : I → ℕ) (e : I →₀ ℕ) : ℝ := ∏ i, factor (h i) (e i)

theorem weight_pos {h : I → ℕ} {e : I →₀ ℕ} (he : ∀ i, e i ≤ h i) :
    0 < weight h e := by
  refine prod_pos fun i _ => ?_
  rw [factor,ite_eq_left (he i)]
  exact mul_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _)

def Inside (h : I → ℕ) (P : Poly I) : Prop := ∀ e ∈ P.support, ∀ i, e i ≤ h i

private theorem factor_step (b a : ℕ) (hl : a < b) :
    ((a : ℝ) + 1) * factor b a = ((b : ℝ) - a) * factor b (a+1) := by
  have he : b-a = (b-(a+1))+1 := by omega
  rw [factor,ite_eq_left hl.le,factor,ite_eq_left (show a+1 ≤ b from hl),he,
    Nat.factorial_succ,Nat.factorial_succ,← he,Nat.cast_mul,Nat.cast_sub hl.le]
  push_cast
  ring

private theorem weight_step (h : I → ℕ) (e : I →₀ ℕ) (i : I) (hl : e i < h i) :
    (↑(e i) + 1) * weight h e =
      ((h i : ℝ) - e i) * weight h (e + Finsupp.single i 1) := by
  classical
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun j => factor (h j) ((e + Finsupp.single i 1 : I →₀ ℕ) j)) (mem_univ i)]
  rw [Finsupp.add_apply,Finsupp.single_eq_same,← mul_assoc,factor_step _ _ hl,mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]

def pairing (h : I → ℕ) (P Q : Poly I) : ℝ :=
  ∑ e ∈ P.support, P.coeff e * Q.coeff e * weight h e

private theorem pair_on (h : I → ℕ) (P Q : Poly I) (s : Finset (I →₀ ℕ))
    (hs : P.support ⊆ s) :
    pairing h P Q = ∑ e ∈ s, P.coeff e * Q.coeff e * weight h e := by
  apply sum_subset hs
  intro e _ he
  simp [not_ne_iff.mp (mt mem_support_iff.mpr he)]

theorem pair_comm (h : I → ℕ) (P Q : Poly I) : pairing h P Q = pairing h Q P := by
  classical
  rw [pair_on h P Q (P.support ∪ Q.support) subset_union_left,
    pair_on h Q P (P.support ∪ Q.support) subset_union_right]
  exact sum_congr rfl fun e _ => by rw [mul_comm (P.coeff e)]

theorem pair_add (h : I → ℕ) (P Q R : Poly I) :
    pairing h P (Q + R) = pairing h P Q + pairing h P R := by
  simp [pairing,mul_add,add_mul,sum_add_distrib]

theorem pair_sum {J : Type} (h : I → ℕ) (P : Poly I) (s : Finset J) (Q : J → Poly I) :
    pairing h P (∑ j ∈ s, Q j) = ∑ j ∈ s, pairing h P (Q j) := by
  simp only [pairing,coeff_sum,mul_sum,sum_mul]
  rw [sum_comm]

private theorem pair_monomial (h : I → ℕ) (P : Poly I) (e : I →₀ ℕ) (a : ℝ) :
    pairing h P (monomial e a) = P.coeff e * a * weight h e := by
  classical
  rw [pair_comm,pair_on _ _ _ {e} support_monomial_subset,sum_singleton,coeff_monomial]
  simp [mul_comm]

def raiseOp (h : I → ℕ) (i : I) (Q : Poly I) : Poly I :=
  X i * (C (h i : ℝ) * Q - X i * pderiv i Q)

omit [Fintype I] in
private theorem raise_monomial (h : I → ℕ) (i : I) (e : I →₀ ℕ) (a : ℝ) :
    raiseOp h i (monomial e a) =
      monomial (e + Finsupp.single i 1) (((h i : ℝ) - e i) * a) := by
  rw [raiseOp,X_mul_pderiv_monomial,C_mul',smul_monomial,smul_monomial,smul_eq_mul,nsmul_eq_mul,← map_sub,
    X,monomial_mul_monomial,one_mul,sub_mul,add_comm]

theorem adjoint (h : I → ℕ) (P Q : Poly I) (i : I) (hin : Inside h P) :
    pairing h (pderiv i P) Q = pairing h P (raiseOp h i Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [raise_monomial,pair_monomial,pair_monomial,coeff_pderiv]
    by_cases hz : P.coeff (e + Finsupp.single i 1) = 0
    · simp [hz]
    have hl := hin _ (mem_support_iff.mpr hz) i
    rw [Finsupp.add_apply,Finsupp.single_eq_same] at hl
    linear_combination P.coeff (e + Finsupp.single i 1) * a * weight_step h e i hl
  | add Q R hq hr =>
    have he : raiseOp h i (Q+R) = raiseOp h i Q + raiseOp h i R := by
      simp only [raiseOp,map_add,mul_add]
      ring
    rw [he,pair_add,pair_add,hq,hr]

end
end TruthMines.Core.Combinatorics.UniformIntegerCoupling

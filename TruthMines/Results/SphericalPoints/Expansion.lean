module

public import TruthMines.Results.SphericalPoints.Flow
public import Mathlib.Tactic.LinearCombination

/-!
# A finite expansion in a moving basis

We use the variable `1 + L t` alongside `t`. The quadratic differential
equation for `L` gives two consecutive terms which telescope in the sum.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace SphericalPoints

variable {R : Type*} [CommRing R]

namespace Expansion

def s (L : R) := 1 + C L * X

def block (L : R) (n : ℕ) (q : ℕ → R) (d : ℕ) :=
  C (q d) * X^d * s L^(n-d)

def form (L : R) (n : ℕ) (q : ℕ → R) :=
  ∑ d ∈ range (n+1), block L n q d

lemma degree [Nontrivial R] (L : R) (n : ℕ) (q : ℕ → R) :
    (form L n q).natDegree ≤ n := by
  have hs : (s L).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp)
      ((natDegree_C_mul_le _ _).trans (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun d hd =>
    natDegree_mul_le.trans ((Nat.add_le_add (natDegree_C_mul_le _ _)
      natDegree_pow_le).trans ?_)
  rw [natDegree_X_pow]
  have h := Nat.mul_le_mul_left (n-d) hs
  have := mem_range.mp hd
  omega

lemma initial (L : R) (n : ℕ) (q : ℕ → R) : eval 0 (form L n q) = q 0 := by
  rw [form, eval_finsetSum, sum_range_succ']
  simp [block, s, pow_succ]

variable [Differential R]

private lemma shift_pow (L S : R) (h : Differential.deriv L = -L^2-S) (e : ℕ) :
    flowDeriv (s L^e) =
      (e : R[X])*C L*s L^e + (e : R[X])*C S*X*s L^(e-1) := by
  have hs : flowDeriv (s L) = C L * s L + C S * X := by
    rw [s, map_add, Derivation.map_one_eq_zero, Derivation.leibniz, flow_X, flow_C, h]
    simp only [map_sub, map_neg, map_pow, smul_eq_mul]
    ring
  cases e with
  | zero => simp
  | succ e =>
    rw [Derivation.leibniz_pow, hs, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel, pow_succ]
    ring

private lemma shift_X (L : R) (d : ℕ) : flowDeriv (X^d) =
    (d : R[X])*X^(d-1)*s L - (d : R[X])*C L*X^d := by
  cases d with
  | zero => simp
  | succ d =>
    rw [Derivation.leibniz_pow, flow_X, nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel,
      pow_succ, s]
    ring

def edge (L S : R) (n : ℕ) (q : ℕ → R) (d : ℕ) :=
  (d : R[X])*C (q d)*X^(d-1)*s L^(n+1-d) -
  (↑(n+1-d) : R[X])*C S*C (if d = 0 then 0 else q (d-1))*X^d*s L^(n-d)

def Rec (L S : R) (n : ℕ) (q : ℕ → R) : Prop :=
  ∀ d ≤ n, Differential.deriv (q d) =
    (d+1 : R)*q (d+1) - 2*d*L*q d + (↑(n-d+1) : R)*S*(if d = 0 then 0 else q (d-1))

omit [Differential R] in
private lemma edge_succ (L S : R) (n : ℕ) (q : ℕ → R) (d : ℕ) :
    edge L S n q (d+1) = (d+1 : R[X])*C (q (d+1))*X^d*s L^(n-d) -
      (↑(n-d) : R[X])*C S*C (q d)*X^(d+1)*s L^(n-d-1) := by
  simp [edge, Nat.sub_sub]

private lemma difference (L S : R) (n : ℕ) (q : ℕ → R)
    (h : Differential.deriv L = -L^2-S) (hr : Rec L S n q) (d : ℕ) (hd : d ≤ n) :
    flowDeriv (block L n q d) - C (n*L)*block L n q d =
      edge L S n q d - edge L S n q (d+1) := by
  rw [block, edge_succ L S n q d, edge, show n+1-d=n-d+1 by omega, Derivation.leibniz, Derivation.leibniz,
    shift_pow L S h, shift_X, flow_C, hr d hd, pow_succ (s L) (n-d), pow_succ X d]
  simp only [smul_eq_mul, map_add, map_sub, map_mul, map_natCast, map_ofNat, map_one,
    Nat.cast_add, Nat.cast_one, Nat.cast_sub hd]
  ring

lemma weight (L S : R) (n : ℕ) (q : ℕ → R)
    (h : Differential.deriv L = -L^2-S) (hr : Rec L S n q) (hq : q (n+1) = 0) :
    Weight (n*L) (form L n q) := by
  have h₀ : edge L S n q 0 = 0 := by simp [edge]
  have hn : edge L S n q (n+1) = 0 := by simp [edge_succ L S n q n, hq]
  rw [Weight, ← sub_eq_zero, form, map_sum, mul_sum, ← sum_sub_distrib]
  calc
    _ = ∑ d ∈ range (n+1), (edge L S n q d - edge L S n q (d+1)) :=
      sum_congr rfl fun d hd => difference L S n q h hr d (Nat.le_of_lt_succ (mem_range.mp hd))
    _ = 0 := by rw [sum_range_sub', h₀, hn, sub_zero]

end Expansion

end SphericalPoints

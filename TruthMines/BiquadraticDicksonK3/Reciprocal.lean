module

public import TruthMines.BiquadraticDicksonK3.Independent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The discriminant gives a quadratic extension

The polynomial `s²⁰ + A s¹⁰ + 1` has a simple zero after extending
constants whenever `A² ≠ 4`. Apply the same Eisenstein argument as for
the two cyclic covers and descend irreducibility.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

def reciprocal (a x : K) : K := (x ^ 10) ^ 2 + a * x ^ 10 + 1

theorem reciprocal_irreducible (a : K) (ha : a ^ 2 ≠ 4) :
    Irreducible (X ^ 2 - C (reciprocal (RatFunc.C a) (RatFunc.X : RatFunc K))) := by
  let L := AlgebraicClosure K
  let i := algebraMap K L
  let f : L[X] := (X ^ 10) ^ 2 + C (i a) * X ^ 10 + 1
  have hn : f.degree = 20 := by unfold f; compute_degree!
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root f (by
    rw [hn]
    norm_num)
  have e : (x ^ 10) ^ 2 + i a * x ^ 10 + 1 = 0 := by simpa [IsRoot, f] using hx
  have hne : x ≠ 0 := by
    intro h
    simp [h] at e
  have h₂ : 2 * x ^ 10 + i a ≠ 0 := by
    intro h
    apply ha
    apply i.injective
    rw [map_pow, map_ofNat]
    linear_combination (2 * x ^ 10 + i a) * h - 4 * e
  have hd : (derivative f).eval x ≠ 0 := by
    have he : (derivative f).eval x = 10 * x ^ 9 * (2 * x ^ 10 + i a) := by
      simp [f, derivative_mul, derivative_pow]
      ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hne)) h₂
  have hirr := simple_branch_irreducible (show 0 < 2 by decide) f x hx hd
  obtain ⟨D, hc, hX⟩ := ratfunc_deriv (0 : Tangent L) 1
  let j : VariableMap (RatFunc.C.comp i) RatFunc.X :=
    .ofDerivation (D := D) (fun k => by simp [hc]) (by simp [hX])
  apply Monic.irreducible_of_irreducible_map j.hom _ (monic_X_pow_sub_C _ (by decide))
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simpa [f, reciprocal, j.constants, j.variable_eq, RatFunc.algebraMap_X] using hirr


end TruthMines.BiquadraticDicksonK3

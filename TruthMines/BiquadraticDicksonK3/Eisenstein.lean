module

public import TruthMines.BiquadraticDicksonK3.Quotient
public import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Geometric integrality on the rational charts

The cyclic cover has a simple branch point at one, even after any
extension of its constant field. Clearing denominators with the coordinate
`x v` keeps this root simple. The calculation also applies at zero to
the second coordinate of the double plane.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3


open Polynomial

variable {K : Type*} [Field K]

theorem simple_branch_irreducible {n : ℕ} (hn : 0 < n) (f : K[X]) (a : K)
    (ha : f.eval a = 0) (hd : (derivative f).eval a ≠ 0) :
    Irreducible (X ^ n - C (algebraMap K[X] (RatFunc K) f)) := by
  let P : Ideal K[X] := Ideal.span {X - C a}
  have hp : P.IsPrime := (Ideal.span_singleton_prime (prime_X_sub_C a).ne_zero).mpr
    (prime_X_sub_C a)
  have hm := monic_X_pow_sub_C f hn.ne'
  have hdg := degree_X_pow_sub_C hn f
  have h : Irreducible ((X : K[X][X]) ^ n - C f) := by
    apply irreducible_of_eisenstein_criterion hp _ _ _ _ hm.isPrimitive
    · rw [hm.leadingCoeff]
      unfold P
      rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
      simp [IsRoot]
    · intro i hi
      rw [hdg] at hi
      have hlt : i < n := by exact_mod_cast hi
      rw [coeff_sub, coeff_X_pow, ite_eq_right hlt.ne, zero_sub, coeff_C]
      split
      · exact P.neg_mem (Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr ha))
      · simp
    · rw [hdg]
      exact_mod_cast hn
    · rw [coeff_sub, coeff_X_pow, ite_eq_right hn.ne, zero_sub, coeff_C_zero]
      intro hz
      have hv : f ∈ P ^ 2 := by simpa using (P ^ 2 : Ideal K[X]).neg_mem hz
      unfold P at hv
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv
      obtain ⟨g, rfl⟩ := hv
      apply hd
      rw [sq, derivative_mul, derivative_mul]
      simp
  simpa using (hm.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp h

def coverPolynomial (t : K) : (RatFunc K)[X] :=
  X ^ 10 - C ((RatFunc.X : RatFunc K) ^ 2 * (RatFunc.X ^ 8 - 1) *
    (RatFunc.X ^ 8 - RatFunc.C t))

theorem cover_irreducible [CharZero K] (t : K) (ht : 1 - t ≠ 0) :
    Irreducible (coverPolynomial t) := by
  have h := simple_branch_irreducible (show 0 < 10 by decide)
    (X ^ 2 * (X ^ 8 - 1) * (X ^ 8 - C t)) 1 (by simp) (by
      simp [derivative_mul, ht]
      norm_num)
  simpa [coverPolynomial, RatFunc.algebraMap_X] using h

theorem cover_eq (t : K) :
    coverPolynomial t =
      X ^ 10 - C ((RatFunc.X : RatFunc K) ^ 10 * branch (RatFunc.C t) RatFunc.X) := by
  unfold coverPolynomial branch
  congr 2
  field_simp [RatFunc.X_ne_zero]
  ring

end TruthMines.BiquadraticDicksonK3

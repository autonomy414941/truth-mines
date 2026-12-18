import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Algebra.Field.ZMod

/-! Independent parameters for the quadratic factors. The parity projectors
are the Euler derivations on a polynomial ring of characteristic two. -/

namespace TruthMines.InseparableSlice

noncomputable section

open MvPolynomial Finset
open scoped nonZeroDivisors

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Poly := MvPolynomial ℕ (ZMod 2)
abbrev Ground := FractionRing Poly

variable {n : ℕ}

def factor {R : Type} [One R] (t : R) (a : Bool) : R := if a then t else 1

def weight {R : Type} [CommMonoid R] (t : Fin n → R) (a : Word n) : R :=
  ∏ i, factor (t i) (a i)

def variableAt (i : Fin n) : Poly := X i.val

def param (i : Fin n) : Ground := algebraMap Poly Ground (variableAt i)

theorem euler (i : Fin n) (x : Poly) (a : Word n) :
    variableAt i * pderiv i.val (x ^ 2 * weight variableAt a) =
      if a i then x ^ 2 * weight variableAt a else 0 := by
  let f (j : Fin n) := factor (variableAt j) (a j)
  have he (s : Finset (Fin n)) (hs : i ∉ s) : pderiv i.val (∏ j ∈ s, f j) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [mem_insert, not_or] at hs
      have hn : j.val ≠ i.val := fun e => hs.1 (Fin.ext e.symm)
      have hd : pderiv i.val (f j) = 0 := by
        unfold f factor variableAt
        split
        · exact pderiv_X_of_ne hn
        · exact pderiv_one
      rw [prod_insert hj, pderiv_mul, hd, ih hs.2, zero_mul, mul_zero, add_zero]
  have hw : weight variableAt a = f i * ∏ j ∈ univ.erase i, f j :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have hx : pderiv i.val (x ^ 2) = 0 := by
    rw [pderiv_pow, CharP.cast_eq_zero Poly 2, zero_mul, zero_mul]
  rw [hw, pderiv_mul, hx, zero_mul, zero_add, pderiv_mul, he _ (notMem_erase i _),
      mul_zero, add_zero]
  unfold f factor variableAt
  split <;> simp [mul_left_comm]

theorem split_sum (i : Fin n) (s : Finset (Word n)) (x : Word n → Poly)
    (h : ∑ a ∈ s, (x a) ^ 2 * weight variableAt a = 0) (b : Bool) :
    ∑ a ∈ s.filter (fun a => a i = b), (x a) ^ 2 * weight variableAt a = 0 := by
  have hs := congrArg (fun p => variableAt i * pderiv i.val p) h
  simp only [map_sum, map_zero, mul_zero, mul_sum, euler] at hs
  cases b with
  | true => simpa only [sum_filter] using hs
  | false =>
    rw [sum_filter]
    exact (show _ from by
      have hh := sum_filter_add_sum_filter_not s (fun a => a i = true)
        (fun a => (x a) ^ 2 * weight variableAt a)
      rw [sum_filter, hs, zero_add, h] at hh
      simpa only [Bool.not_eq_true, sum_filter] using hh)

theorem polynomial_anisotropic (x : Word n → Poly)
    (h : ∑ a, (x a) ^ 2 * weight variableAt a = 0) : x = 0 := by
  funext b
  have hs (s : Finset (Fin n)) :
      ∑ a ∈ univ.filter (fun a : Word n => ∀ i ∈ s, a i = b i),
        (x a) ^ 2 * weight variableAt a = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using h
    | @insert i s _ ih =>
      simpa only [filter_filter, forall_mem_insert, and_comm] using split_sum i _ x ih (b i)
  have hb : (x b) ^ 2 * weight variableAt b = 0 := by
    simpa [funext_iff.symm, sum_filter] using hs univ
  have hw : weight variableAt b ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    unfold factor variableAt
    split
    · exact X_ne_zero _
    · exact one_ne_zero
  exact eq_zero_of_pow_eq_zero (mul_eq_zero.mp hb |>.resolve_right hw)

end

end TruthMines.InseparableSlice

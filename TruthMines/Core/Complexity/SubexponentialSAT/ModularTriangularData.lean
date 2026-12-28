module

public import TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomialMul
public import TruthMines.Core.Complexity.SubexponentialSAT.TriangularInterpolation
public import Mathlib.FieldTheory.Finite.Basic

/-! At each stage of finite triangular division, the already-computed
coefficients followed by explicit zero cells form an exact truncated
polynomial. Thus the existing full Cauchy dot loop computes only the
previous rows without any new special multiplication operation. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Triangular

open scoped BigOperators Polynomial
open Finset Polynomial Convolution

variable {p : ℕ} [Fact p.Prime]

noncomputable def partialPoly (P D : Polynomial (ZMod p)) (J n : ℕ) : Polynomial (ZMod p) :=
  jetPolynomial J (fun i => (triangularSolve P.coeff D.coeff n).getD i.val 0)

theorem partialPoly_coeff (P D : Polynomial (ZMod p)) {J n i : ℕ} (hi : i < J) :
    (partialPoly P D J n).coeff i=(triangularSolve P.coeff D.coeff n).getD i 0 := by
  exact jetPolynomial_coeff _ ⟨i,hi⟩

theorem partialPoly_coeff_zero (P D : Polynomial (ZMod p)) {J n i : ℕ}
    (hi : i < J) (hn : n ≤ i) : (partialPoly P D J n).coeff i=0 := by
  rw [partialPoly_coeff P D hi]
  exact List.getD_eq_default _ _ (by simpa using hn)

theorem partialPoly_zero (P D : Polynomial (ZMod p)) (J : ℕ) : partialPoly P D J 0=0 := by
  unfold partialPoly
  simp [triangularSolve,jetPolynomial]

theorem partialPoly_old (P D : Polynomial (ZMod p)) {J n i : ℕ} (hi : i < J) (hn : i < n) :
    (partialPoly P D J (n+1)).coeff i=(partialPoly P D J n).coeff i := by
  rw [partialPoly_coeff P D hi,partialPoly_coeff P D hi,triangularSolve_succ]
  exact List.getD_append _ _ _ _ (by simpa using hn)

theorem partialPoly_dot (P D : Polynomial (ZMod p)) {J n : ℕ} (hn : n < J) :
    dotPrefix (partialPoly P D J n) P n (n+1)=
      ∑ i∈range n,P.coeff (n-i)*(triangularSolve P.coeff D.coeff n).getD i 0 := by
  rw [dotPrefix,sum_range_succ,partialPoly_coeff_zero P D hn le_rfl,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [partialPoly_coeff P D (by have := mem_range.mp hi; omega),mul_comm]

theorem partialPoly_next (P D : Polynomial (ZMod p)) {J n : ℕ} (hn : n < J) :
    (partialPoly P D J (n+1)).coeff n=
      (D.coeff n-dotPrefix (partialPoly P D J n) P n (n+1))*(P.coeff 0)⁻¹ := by
  rw [partialPoly_coeff P D hn,partialPoly_dot P D hn,triangularSolve_succ]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp [mul_comm]

theorem partialPoly_stable (P D : Polynomial (ZMod p)) {J n i : ℕ} (hi : i < J) (hne : i≠n) :
    (partialPoly P D J (n+1)).coeff i=(partialPoly P D J n).coeff i := by
  by_cases h : i < n
  · exact partialPoly_old P D hi h
  · rw [partialPoly_coeff_zero P D hi (by omega),partialPoly_coeff_zero P D hi (by omega)]

theorem coeffs_update (P D : Polynomial (ZMod p)) {J n : ℕ} {xs : List ℕ}
    (_hn : n < J) (h : Coeffs J (partialPoly P D J n) xs) :
    Coeffs J (partialPoly P D J (n+1))
      (xs.set n ((partialPoly P D J (n+1)).coeff n).val) := by
  constructor
  · simp [h.length]
  · intro x hx
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_set] at he
    split at he
    · rw [← he]; exact ZMod.val_lt _
    · rw [← he]; exact h.residue _ (List.getElem_mem _)
  · intro i hi _
    have hil : i < xs.length := by rwa [h.length]
    have his : i < (xs.set n ((partialPoly P D J (n+1)).coeff n).val).length := by simpa using hil
    rw [List.getElem?_eq_getElem his,Option.getD_some,List.getElem_set]
    by_cases he : i=n
    · subst i; simp
    · have hn : n≠i := Ne.symm he
      simp only [hn,ite_false,partialPoly_stable P D hi he]
      simpa [List.getElem?_eq_getElem hil] using h.coeff i hi hi

end TruthMines.Core.Complexity.SubexponentialSAT.ModularPolynomial.Triangular

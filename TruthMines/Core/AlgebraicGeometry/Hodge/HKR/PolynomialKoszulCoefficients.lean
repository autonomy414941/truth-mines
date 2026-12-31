module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Scalar operations in the polynomial Koszul homotopy

The quotient on division by a single variable is an additive coefficient
shift (not a ring derivation). It is the identity after multiplication by
that variable, commutes with multiplication by all other variables, and
has remainder the evaluation that kills the given variable.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

open MvPolynomial

universe u v

variable {A : Type u} [CommRing A] {I : Type v}

/-- The coefficient shift that divides by a variable and discards the remainder. -/
def divideVariable (i : I) : MvPolynomial I A →ₗ[A] MvPolynomial I A where
  toFun p := p.divMonomial (Finsupp.single i 1)
  map_add' p q := add_divMonomial p q _
  map_smul' c p := by
    apply MvPolynomial.ext
    intro a
    simp

@[simp] theorem divideVariable_apply (i : I) (p : MvPolynomial I A) :
    divideVariable i p = p.divMonomial (Finsupp.single i 1) := rfl

@[simp] theorem divideVariable_mul_self (i : I) (p : MvPolynomial I A) :
    divideVariable i (p * X i) = p := mul_X_divMonomial p i

variable [DecidableEq I]

theorem divideVariable_mul_other {i j : I} (h : j ≠ i) (p : MvPolynomial I A) :
    divideVariable i (p * X j) = divideVariable i p * X j := by
  apply MvPolynomial.ext
  intro a
  rw [divideVariable_apply, coeff_divMonomial, coeff_mul_X', coeff_mul_X']
  have hs : j ∈ (Finsupp.single i 1 + a).support ↔ j ∈ a.support := by
    simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne h]
  by_cases ha : j ∈ a.support
  · simp only [ite_eq_left (hs.mpr ha), ite_eq_left ha, divideVariable_apply, coeff_divMonomial]
    congr 1
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hk : k = j
    · subst k
      simp [Finsupp.single_eq_of_ne h]
    · simp [Finsupp.single_eq_of_ne hk]
  · simp [ha, hs]

@[simp] theorem divideVariable_C (i : I) (c : A) :
    divideVariable i (C c) = 0 := by
  apply MvPolynomial.ext
  intro a
  have h : Finsupp.single i 1 + a ≠ 0 := by
    intro h
    have hi := congrArg (fun d : I →₀ ℕ => d i) h
    simp at hi
  simp [coeff_C, Ne.symm h]

/-- Evaluate the selected variables at zero and preserve the other variables. -/
def killVariables (s : Finset I) : MvPolynomial I A →ₐ[A] MvPolynomial I A :=
  aeval fun i => if i ∈ s then 0 else X i

@[simp] theorem killVariables_X (s : Finset I) (i : I) :
    (killVariables (A := A) s) (X i) = if i ∈ s then 0 else X i := by
  simp [killVariables]

@[simp] theorem killVariables_empty :
    killVariables (A := A) (∅ : Finset I) = AlgHom.id A _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp

theorem killVariables_insert (s : Finset I) (i : I) :
    killVariables (A := A) (insert i s) = (killVariables {i}).comp (killVariables s) := by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases hi : j = i
  · subst j
    by_cases hs : i ∈ s <;> simp [hs]
  · by_cases hs : j ∈ s <;> simp [hi, hs]

theorem killVariables_univ [Fintype I] (p : MvPolynomial I A) :
    killVariables Finset.univ p = C (aeval (fun _ : I => (0 : A)) p) := by
  let c : A →ₐ[A] MvPolynomial I A := Algebra.ofId A _
  have h : killVariables (A := A) (Finset.univ : Finset I) =
      c.comp (aeval (fun _ : I => (0 : A))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  rw [h]
  rfl

theorem killVariable_eq_sub (i : I) (p : MvPolynomial I A) :
    killVariables {i} p = p - X i * divideVariable i p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : killVariables {i} (C c) = C c := (killVariables {i}).commutes c
    rw [hc, divideVariable_C, mul_zero, sub_zero]
  | add p q hp hq =>
    rw [map_add, map_add, mul_add, hp, hq]
    abel
  | mul_X p j hp =>
    by_cases h : j = i
    · subst j
      simp [mul_comm]
    · rw [map_mul, killVariables_X, ite_eq_right (by simpa using h)]
      rw [divideVariable_mul_other h, hp, sub_mul, mul_assoc]

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

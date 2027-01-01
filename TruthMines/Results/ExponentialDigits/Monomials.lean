module

public import TruthMines.Results.ExponentialDigits.ExponentialValues
public import TruthMines.Core.FieldTheory.LinearDisjointOver
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Monomials in independent exponentials

Lindemann–Weierstrass separates all monomials at once, since different
vectors of multiplicities give different algebraic frequencies.
-/

public section
noncomputable section

namespace TruthMines.ExponentialDigits

open Core.NumberTheory.Transcendence

variable {I : Type} {a : I → qbar}

private theorem frequency_injective (ha : LinearIndependent ℚ a) :
    Function.Injective (fun n : I →₀ ℕ => n.sum fun i m => (m : ℚ) • a i) := by
  classical
  intro u v he
  let S := u.support ∪ v.support
  have he' : ∑ i ∈ S, ((u i : ℚ) - v i) • a i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← Finsupp.sum_of_support_subset u (show u.support ⊆ S from Finset.subset_union_left)
      (fun i m => (m : ℚ) • a i) (by simp),
      ← Finsupp.sum_of_support_subset v (show v.support ⊆ S from Finset.subset_union_right)
      (fun i m => (m : ℚ) • a i) (by simp)]
    exact he
  ext i
  by_cases hi : i ∈ S
  · have := sub_eq_zero.mp (linearIndependent_iff'.mp ha _ _ he' i hi)
    exact_mod_cast this
  · simp [S, Finset.mem_union, Finsupp.mem_support_iff] at hi
    exact hi.1.trans hi.2.symm

/-- The algebraic-independence form of Lindemann–Weierstrass,
including infinite families. -/
theorem independent_exp (ha : LinearIndependent ℚ a) :
    AlgebraicIndependent qbar (fun i => Complex.exp (a i)) := by
  rw [TruthMines.Core.FieldTheory.algebraicIndependent_iff_monomials, linearIndependent_iff_finset_linearIndependent]
  intro s
  have h := Exponential.Hermite.independent
    ((frequency_injective ha).comp (fun _ _ h => (Subtype.val_injective h :
      (_ : s) = (_ : s))))
  convert h using 1
  funext n
  simp [Finsupp.prod, Finsupp.sum, Complex.exp_sum,
    Algebra.smul_def, Complex.exp_nat_mul]

theorem transcendental_e : Transcendental qbar (Complex.exp 1) := by
  have h : LinearIndependent ℚ (fun _ : Unit => (1 : qbar)) := by
    exact linearIndependent_unique_iff.mpr one_ne_zero
  simpa using (independent_exp h).transcendental ()

end TruthMines.ExponentialDigits

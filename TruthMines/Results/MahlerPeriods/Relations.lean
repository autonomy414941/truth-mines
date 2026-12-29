module

public import TruthMines.Results.MahlerPeriods.Disjoint
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Algebraic independence over periods

The monomials in an algebraically independent family are linearly
independent. They belong to the same field as the family, so we can
apply the transfer theorem to the whole collection of monomials.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence MvPolynomial

variable {I : Type} {y : I → ℂ}

theorem monomials_iff (K : Type) [Field K] [Algebra K ℂ] :
    AlgebraicIndependent K y ↔
      LinearIndependent K (fun a : I →₀ ℕ => a.prod fun i n => y i ^ n) := by
  let f := (aeval (R := K) y).toLinearMap
  let b := basisMonomials I K
  have he : f ∘ b = (fun a : I →₀ ℕ => a.prod fun i n => y i ^ n) := by
    funext a
    simp [f, b, coe_basisMonomials, aeval_monomial]
  rw [← he, algebraicIndependent_iff_injective_aeval]
  exact ⟨fun h => b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h),
    fun h => LinearMap.injective_of_linearIndependent b.span_eq h⟩

private theorem baseChange {A B : IntermediateField qbar ℂ} (hd : A.LinearDisjoint B)
    (h : ∀ i, y i ∈ A) (hy : LinearIndependent qbar y) : LinearIndependent B y := by
  let b (i : I) : A := ⟨y i, h i⟩
  have hb : LinearIndependent qbar b := by
    apply LinearIndependent.of_comp A.val.toLinearMap
    exact hy
  exact hd.linearIndependent_left hb

/-- A linearly disjoint field extension preserves independent families
of monomials, hence algebraic independence. -/
theorem algebraicIndependent_of_disjoint {A B : IntermediateField qbar ℂ} (hd : A.LinearDisjoint B)
    (h : ∀ i, y i ∈ A) (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent B y := by
  rw [monomials_iff] at hy ⊢
  apply baseChange hd _ hy
  intro a
  exact A.prod_mem (fun i _ => A.pow_mem (h i) (a i))

variable [Sampling]

theorem period_algebraicIndependent (h : ∀ i, y i ∈ approximationField)
    (hy : AlgebraicIndependent qbar y) : AlgebraicIndependent Curves.periodField y :=
  algebraicIndependent_of_disjoint approximationField_linearDisjoint h hy

theorem period_transcendental {z : ℂ} (h : z ∈ approximationField)
    (hz : Transcendental qbar z) : Transcendental Curves.periodField z := by
  rw [← algebraicIndependent_unique_type_iff (x := fun _ : Unit => z)] at hz ⊢
  exact period_algebraicIndependent (fun _ => h) hz

end TruthMines.MahlerPeriods

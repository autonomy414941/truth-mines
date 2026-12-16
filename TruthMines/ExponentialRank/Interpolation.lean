import TruthMines.ExponentialRank.Multiplicity
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Interpolating a sum of products. At a given center, a term in the
translated polynomial keeps a subset of slots active and evaluates the rest
at the center. Only small active sets need to be tested. -/

namespace TruthMines.ExponentialRank
open Finset MvPolynomial
noncomputable section

variable {F S J : Type} [Field F] {n : ℕ}

abbrev Vec (F : Type) (n : ℕ) := Fin n → F

def scalar (x c : Vec F n) : F := ∑ i, x i * c i

def linear (x : Vec F n) : MvPolynomial (Fin n) F := ∑ i, C (x i) * X i

@[simp] theorem shift_linear (x c : Vec F n) :
    shift c (linear x) = linear x + C (scalar x c) := by
  simp [linear, scalar, mul_add, sum_add_distrib]

variable [Fintype J] (s : Finset S) (t : J → F) (x : J → S → Vec F n)

def expression : MvPolynomial (Fin n) F :=
  ∑ j, C (t j) * ∏ i ∈ s, linear (x j i)

theorem expression_degree : IsHomogeneous (expression s t x) #s := by
  apply IsHomogeneous.sum
  intro j _
  apply IsHomogeneous.C_mul
  have hh : ∀ i, IsHomogeneous (linear (x j i)) 1 :=
    fun i => IsHomogeneous.sum _ _ _ (fun k _ => (isHomogeneous_X _ _).C_mul _)
  simpa using IsHomogeneous.prod s _ (fun _ => 1) (fun i _ => hh i)

variable [DecidableEq S]

def freeze (u : Finset S) (c : Vec F n) (j : J) : F :=
  t j * ∏ i ∈ s \ u, scalar (x j i) c

theorem shift_expression (c : Vec F n) :
    shift c (expression s t x) =
      ∑ u ∈ s.powerset, expression u (freeze s t x u c) x := by
  simp only [expression, map_sum, map_mul, shift_C, map_prod, shift_linear, prod_add, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro j _
  simp only [freeze, map_mul, map_prod]
  ring

theorem interpolate_expression [Fintype F]
    (h : ∀ u ⊆ s, Fintype.card F * #u ≤ #s → ∀ c, expression u (freeze s t x u c) x = 0) :
    expression s t x = 0 := by
  by_contra hp
  obtain ⟨c,m,hdeg,hm⟩ := low_shift hp
  apply hm
  rw [shift_expression, coeff_sum]
  apply sum_eq_zero
  intro u hu
  by_cases hd : Finsupp.degree m = #u
  · have he := hdeg.trans (expression_degree s t x).totalDegree_le
    rw [hd] at he
    rw [h u (mem_powerset.mp hu) he c]
    simp
  · exact (expression_degree _ _ _).coeff_eq_zero hd

end
end TruthMines.ExponentialRank

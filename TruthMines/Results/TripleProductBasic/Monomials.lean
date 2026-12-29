/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Alternation

/-!
# The forty-five geometric progressions

Collect tensor exponents by one-dimensional margins and exterior
exponents by the omitted coordinate. Keep the argument part of the
monomial separate from the polynomial in Satake variables.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)
open scoped Classical

open Finset

@[expose] public def rates {R : Type} (x : R) (y z : B → R) : Letter → R
  | .inl _ => x
  | .inr (.inl p) => y p.1
  | .inr (.inr p) => z p.1

@[expose] public def frequency {R : Type} [CommMonoid R]
    (x : R) (y z : B → R) (t : Table) : R :=
  x ^ t.n * ∏ i, (y i ^ t.k i * z i ^ t.l i)

public lemma prod_rates {R : Type} [CommMonoid R] (x : R) (y z : B → R) (t : Table) :
    ∏ a, rates x y z a ^ t a = frequency x y z t := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [rates,frequency,Table.n,Table.k,Table.l,Table.tri,Table.single,Table.pair,
    prod_pow_eq_pow_sum,prod_mul_distrib]

namespace Parameters

variable (P : Parameters) (S : ℂ) (A : Weights)

@[expose] public def variablePart : Letter → ℂ
  | .inl c => ∏ i, P.D i (c i)
  | .inr (.inl p) => P.D p.1 p.2
  | .inr (.inr p) => P.exterior p.1 p.2

@[expose] public def arguments := rates P.X (P.Y * A.standard) (P.Z S * A.rankin)

@[expose] public def letter (a : Letter) := P.arguments S A a * P.variablePart a

@[expose] public def scalar (t : Table) :=
  frequency P.X (P.Y * A.standard) (P.Z S * A.rankin) t

public lemma prod_letter : (∏ a, (1 - P.letter S A a)⁻¹) = P.euler S A := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  rw [euler,mul_assoc]
  rfl

private lemma triple_margin (t : Table) (i : B) :
    ∏ a, P.D i a ^ t.margin i a = ∏ c, P.D i (c i) ^ t.tri c := by
  simp only [Table.margin,← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro c _
  rw [← Fintype.prod_ite_eq (c i) (fun a => P.D i a ^ t.tri c)]
  apply prod_congr rfl
  intro a _
  split <;> simp_all

private lemma pair_wedge (t : Table) (i : B) :
    ∏ a, P.D i a ^ t.wedge i a = ∏ b, P.exterior i b ^ t.pair i b := by
  simp only [Table.wedge,← prod_pow_eq_pow_sum]
  rw [prod_comm]
  apply prod_congr rfl
  intro b _
  rw [exterior,← prod_pow,← filter_ne',prod_filter]
  apply prod_congr rfl
  intro a _
  by_cases h : b = a
  · subst b
    simp
  · simp [h,Ne.symm h]

public lemma prod_variables (t : Table) :
    ∏ a, P.variablePart a ^ t a = powers P.D t.count := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type]
  simp only [variablePart,← prod_pow,powers,Table.count,pow_add,prod_mul_distrib]
  simp_rw [triple_margin,pair_wedge]
  rw [prod_comm (f := fun c : Cell => fun i => P.D i (c i) ^ t (.inl c)),mul_assoc]
  rfl

public lemma table_term (t : Table) :
    ∏ a, P.letter S A a ^ t a = P.scalar S A t * powers P.D t.count := by
  simp only [letter,mul_pow,prod_mul_distrib,prod_variables,arguments,prod_rates,scalar]

end Parameters

end TruthMines.Results.TripleProductBasic

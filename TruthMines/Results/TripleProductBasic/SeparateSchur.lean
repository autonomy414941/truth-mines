/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.SeparateMonomials

/-!
# Recovering ordered rows by multiplying by the three alternants

Multiplication, with no division by an alternant, keeps the identity
valid at all repeated inputs.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

namespace Canonical

open Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

@[expose] public def shifted (m : Rows) : Rows := fun i a => m i a + descentExponents a

public lemma multiply_alt (D : Roots) {m : Rows} (hm : ∀ i, Antitone (m i)) :
    vand D * schursAt D m = alt D (shifted m) := by
  rw [vand_eval,schursAt,dite_eq_left hm,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← map_mul,← schurPolynomial_bialternant,eval_polynomialAlternant_eq_det]
  rfl

public lemma shifted_strict {m : Rows} (hm : ∀ i, Antitone (m i)) (i : B) :
    StrictAnti (shifted m i) := by
  have hd : StrictAnti (descentExponents (n := 3)) := by
    apply Fin.strictAnti_iff_succ_lt.mpr
    intro j
    fin_cases j <;> decide
  exact fun _ _ h => add_lt_add_of_le_of_lt (hm i h.le) (hd h)

public lemma shuffle_shifted {m r : Rows} (hm : ∀ i, Antitone (m i))
    (hr : ∀ i, Antitone (r i)) (τ : Weyl) :
    shuffle (shifted m) τ = shifted r ↔ τ = 1 ∧ m = r := by
  constructor
  · intro he
    have ht : τ = 1 := by
      funext i
      have hu : StrictMono (τ i) := by
        intro j k hjk
        by_contra! h
        have hh := (shifted_strict hm i).antitone h
        change shuffle (shifted m) τ i j ≤ shuffle (shifted m) τ i k at hh
        rw [he] at hh
        exact (shifted_strict hr i hjk).not_ge hh
      exact Equiv.ext fun j => le_antisymm (hu.le_id j) (hu.id_le j)
    subst τ
    refine ⟨rfl,?_⟩
    funext i j
    exact Nat.add_right_cancel (congrFun (congrFun he i) j)
  · rintro ⟨rfl,rfl⟩
    rfl

public lemma isolate_schur {ι : Type} (S : Finset ι) (m : ι → Rows) (a : ι → ℂ)
    (hm : ∀ j ∈ S, ∀ i, Antitone (m j i))
    (h : ∀ D, fullRoots D → (∑ j ∈ S, schursAt D (m j) * a j) = 0)
    {r : Rows} (hr : ∀ i, Antitone (r i)) :
    (∑ j ∈ S, if m j = r then a j else 0) = 0 := by
  let M (t : ι × Weyl) := shuffle (shifted (m t.1)) t.2
  let A (t : ι × Weyl) := parity t.2 * a t.1
  have ht (D : Roots) (hD : fullRoots D) :
      (∑ t ∈ S ×ˢ univ, powers D (M t) * A t) = 0 := by
    calc
      _ = vand D * ∑ j ∈ S, schursAt D (m j) * a j := by
        rw [sum_product,mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [← mul_assoc,multiply_alt D (hm j hj),alt_sum,sum_mul]
        refine sum_congr rfl fun τ _ => ?_
        dsimp only [M,A]
        ring
      _ = _ := by rw [h D hD,mul_zero]
  refine Eq.trans ?_ (isolate _ M A (shifted r) ht)
  rw [sum_product]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single (1 : Weyl)]
  · simp only [M,A,shuffle_shifted (hm j hj) hr,true_and]
    simp [parity]
  · intro τ _ hτ
    simp only [M,shuffle_shifted (hm j hj) hr,hτ,false_and,ite_false]
  · simp

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic

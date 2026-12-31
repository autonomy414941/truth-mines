module

public import TruthMines.Results.RationalTwists.Shared
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
# Algebraic dependence in two variables

A pair is algebraically independent if the first entry is transcendental
and the second remains transcendental after adjoining the first. We
will use this criterion in an ultrapower of the rationals.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

open IntermediateField

variable {K : Type} [Field K] [CharZero K] {x y z : K}

abbrev IndependentPair (x y : K) := AlgebraicIndependent ℚ (duo x y)

lemma pair_iff : IndependentPair x y ↔
    Transcendental ℚ x ∧ Transcendental ℚ⟮x⟯ y := by
  let _ : Unique {j : Bool // j ≠ false} :=
    { default := ⟨true,by decide⟩
      uniq := by rintro ⟨(_|_),h⟩; contradiction; rfl }
  have he : duo x y '' {false}ᶜ = {x} := by
    ext z
    constructor
    · rintro ⟨(_|_),h,rfl⟩
      · simp at h
      · rfl
    · rintro rfl
      exact ⟨true,by simp,rfl⟩
  rw [IndependentPair,AlgebraicIndependent.iff_transcendental_adjoin_image false,
    algebraicIndependent_unique_type_iff,he,← IntermediateField.transcendental_adjoin_iff]
  rfl

lemma pair_swap : IndependentPair x y ↔ IndependentPair y x := by
  have he : duo x y ∘ Equiv.boolNot = duo y x := by funext i; cases i <;> rfl
  exact ((algebraicIndependent_equiv Equiv.boolNot (f := duo x y) (R := ℚ)).symm.trans
    (by rw [he]))

lemma over_first (hx : Transcendental ℚ x) (h : ¬IndependentPair x y) :
    IsAlgebraic ℚ⟮x⟯ y := by
  by_contra ht
  exact h (pair_iff.mpr ⟨hx,ht⟩)

lemma not_pair {P : MvPolynomial Bool ℚ} (hP : P ≠ 0)
    (h : MvPolynomial.aeval (duo x y) P = 0) : ¬IndependentPair x y :=
  fun hi => hP (algebraicIndependent_iff.mp hi _ h)

variable {E : Type} [Field E] [CharZero E] [Algebra E K]

lemma alg_rat (r : ℚ) : IsAlgebraic E (r : K) :=
  (show IsAlgebraic ℚ (r : K) from isAlgebraic_algebraMap r).tower_top E

lemma alg_self (x : K) : IsAlgebraic ℚ⟮x⟯ x :=
  isAlgebraic_algebraMap (⟨x,mem_adjoin_simple_self ℚ x⟩ : ℚ⟮x⟯)

lemma alg_step (hx : IsAlgebraic E x) (hy : IsAlgebraic ℚ⟮x⟯ y) : IsAlgebraic E y := by
  let B := (algebraicClosure E K).restrictScalars ℚ
  have hs : ℚ⟮x⟯ ≤ B := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
    (show x ∈ algebraicClosure E K from mem_algebraicClosure_iff.mpr hx))
  let _ : Algebra ℚ⟮x⟯ B := (IntermediateField.inclusion hs).toAlgebra
  let _ : IsScalarTower ℚ⟮x⟯ B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have ha : IsAlgebraic (algebraicClosure E K) y := hy.tower_top B
  exact ha.restrictScalars E

omit [CharZero K] [CharZero E] in
lemma alg_div (hx : IsAlgebraic E x) (hy : IsAlgebraic E y) : IsAlgebraic E (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

end RationalTwists

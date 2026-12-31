module

public import TruthMines.Core.Combinatorics.FractionalHaemers.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Matrix.Composition

/-! A finite representation over the algebraic closure costs no more
over the original field. Its entries lie in a finite extension and
restriction of scalars multiplies demand and ambient size equally. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Core.Combinatorics.FractionalHaemers

open Matrix

variable {V A B : Type} {G : SimpleGraph V} {K L : Type*} [Field K] [Field L]
  [Fintype A] [Fintype B] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
private theorem comp_product {E : Type} [Fintype E] {C : Type}
    (P : Matrix A B (Matrix E E K)) (Q : Matrix B C (Matrix E E K)) :
    comp _ _ _ _ _ P * comp _ _ _ _ _ Q = comp _ _ _ _ _ (P * Q) := by
  ext i j
  exact (Fintype.sum_prod_type ..).trans (Matrix.sum_apply i.2 j.2 univ
    (fun b => P i.1 b * Q b j.1)).symm

def restrictRep (K : Type*) [Field K] [Algebra K L] [FiniteDimensional K L]
    (R : Rep G L A B) :
    Rep G K (A × Fin (Module.finrank K L)) (B × Fin (Module.finrank K L)) := by
  let f := Algebra.leftMulMatrix (Module.finBasis K L)
  exact {
    X := fun v => comp _ _ _ _ _ ((R.X v).map f)
    Y := fun v => comp _ _ _ _ _ ((R.Y v).map f)
    self := fun v => by rw [comp_product, ← Matrix.map_mul, R.self]; simp [comp_one]
    edge := fun h => by
      rw [comp_product, ← Matrix.map_mul, R.edge h]
      simp
      rfl }

theorem descend [Fintype V] (K : Type*) [Field K] [Algebra K L] [Algebra.IsIntegral K L]
    (R : Rep G L A B) :
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧ Nonempty (Rep G E A B) := by
  let S := Set.range (fun p : V × B × A => R.X p.1 p.2.1 p.2.2) ∪
    Set.range (fun p : V × A × B => R.Y p.1 p.2.1 p.2.2)
  have fs : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let : Finite S := fs.fintype.finite
  let E := IntermediateField.adjoin K S
  have he := IntermediateField.subset_adjoin K S
  let X (v : V) : Matrix B A E :=
    Matrix.of fun b a => ⟨R.X v b a, he (.inl ⟨(v,b,a), rfl⟩)⟩
  let Y (v : V) : Matrix A B E :=
    Matrix.of fun a b => ⟨R.Y v a b, he (.inr ⟨(v,a,b), rfl⟩)⟩
  have mx (v : V) : (X v).map E.val.toRingHom = R.X v := rfl
  have my (v : V) : (Y v).map E.val.toRingHom = R.Y v := rfl
  refine ⟨E, IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x), ⟨⟨X, Y, ?_, ?_⟩⟩⟩
  · intro v
    apply Matrix.map_injective E.val.injective
    dsimp only
    rw [Matrix.map_mul, mx, my, R.self]
    simp
  · intro v w h
    apply Matrix.map_injective E.val.injective
    dsimp only
    rw [Matrix.map_mul, mx, my, R.edge h]
    simp

theorem bound_le_closure [Fintype V] (R : Rep G (AlgebraicClosure K) A B)
    (h : 0 < Fintype.card A) : bound G K ≤ (Fintype.card B : ℝ) / Fintype.card A := by
  obtain ⟨E, hE, ⟨P⟩⟩ := descend K R
  have hpos : 0 < Module.finrank K E := Module.finrank_pos
  have b := (restrictRep K P).bound_le (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_pos h hpos)
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast hpos.ne')] at b
  exact b

theorem closure_lower [Fintype V] : bound G K ≤ bound G (AlgebraicClosure K) := by
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨A, B, _, _, _, ha, ⟨R⟩, rfl⟩
  exact bound_le_closure R ha

end TruthMines.Core.Combinatorics.FractionalHaemers

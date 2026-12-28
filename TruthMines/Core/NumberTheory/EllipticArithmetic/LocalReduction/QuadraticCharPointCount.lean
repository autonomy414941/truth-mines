module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # The finite-field quadratic-character count for odd-characteristic Weierstrass curves. -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators

/-- Over any finite field `F` of characteristic `≠ 2`, any elliptic Weierstrass curve `W_F` with
`W_F.a₁ = 0` and `W_F.a₃ = 0` (`y² = x³ + a₂ x² + a₄ x + a₆`) satisfies
`(|F| : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
  - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆)`. -/
theorem trace_frobenius_eq_neg_sum_quadraticChar {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) (W_F : WeierstrassCurve F) [W_F.IsElliptic]
    (ha₁ : W_F.a₁ = 0) (ha₃ : W_F.a₃ = 0) :
    (Fintype.card F : ℤ) + 1 - (Nat.card W_F.toAffine.Point : ℤ) =
      - ∑ x : F, quadraticChar F (x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆) := by
  let g : F → F := fun x ↦ x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆
  let S : Finset (F × F) := Finset.univ.filter (fun p : F × F ↦ p.2 ^ 2 = g p.1)
  have heq_iff : ∀ x y : F, W_F.toAffine.Nonsingular x y ↔ y ^ 2 = g x := by
    intro x y
    rw [← W_F.toAffine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
    change y ^ 2 + W_F.a₁ * x * y + W_F.a₃ * y =
      x ^ 3 + W_F.a₂ * x ^ 2 + W_F.a₄ * x + W_F.a₆ ↔ y ^ 2 = g x
    rw [ha₁, ha₃]
    dsimp [g]
    constructor <;> intro h <;> linear_combination h
  let ePt : Option {p : F × F // p ∈ S} ≃ W_F.toAffine.Point :=
    { toFun := fun o ↦ match o with
        | none => 0
        | some ⟨⟨x, y⟩, hp⟩ =>
            Point.some x y ((heq_iff x y).mpr (Finset.mem_filter.mp hp).2)
      invFun := fun P ↦ match P with
        | 0 => none
        | Point.some x y h =>
            some ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heq_iff x y).mp h⟩⟩
      left_inv := fun o ↦ by
        rcases o with _ | ⟨⟨x, y⟩, hp⟩ <;> rfl
      right_inv := fun P ↦ by
        rcases P with _ | ⟨x, y, h⟩ <;> rfl }
  have hcard_pt : Nat.card W_F.toAffine.Point = 1 + S.card := by
    rw [← Nat.card_congr ePt, Nat.card_eq_fintype_card, Fintype.card_option,
      Fintype.card_coe]
    omega
  have hS_fib : (S.card : ℤ) = ∑ x : F, (quadraticChar F (g x) + 1) := by
    let fib : F → Finset (F × F) := fun x ↦
      ({y : F | y ^ 2 = g x}.toFinset).map ⟨fun y ↦ (x, y), fun y₁ y₂ h ↦ (Prod.mk.inj h).2⟩
    have hbij : S = Finset.univ.biUnion fib := by
      ext ⟨x, y⟩
      simp only [S, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨a, b, hb, hmk⟩
        rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
        exact hb
    rw [hbij, Finset.card_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp [fib]
      rw [Finset.card_map]
      exact quadraticChar_card_sqrts hchar (g x)
    · intro x₁ _ x₂ _ hne
      change Disjoint (fib x₁) (fib x₂)
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨y₁, _, heq₁⟩
      rcases Finset.mem_map.mp hp₂ with ⟨y₂, _, heq₂⟩
      have hx₁ : p.1 = x₁ := congrArg Prod.fst heq₁.symm
      have hx₂ : p.1 = x₂ := congrArg Prod.fst heq₂.symm
      exact hne (hx₁.symm.trans hx₂)
  rw [hcard_pt]
  push_cast
  rw [hS_fib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  linarith

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

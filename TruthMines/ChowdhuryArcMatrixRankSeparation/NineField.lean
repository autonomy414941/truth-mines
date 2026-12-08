module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.EquivFin

/-! # The nine-element field with a base-three encoding -/

@[expose] public section

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- The generator satisfies `z² = 1 + z`. -/
abbrev K9 := QuadraticAlgebra (ZMod 3) 1 1

instance : Fact (∀ r : ZMod 3, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- Decode `u + 3v` as `u + v z` in the quadratic extension. -/
def nine (n : ℕ) : K9 := ⟨(n % 3 : ℕ), (n / 3 : ℕ)⟩

/-- Encode the two base-field coefficients by their ternary digits. -/
def nineCode (x : K9) : Fin 9 :=
  ⟨x.re.val + 3 * x.im.val, by have := x.re.val_lt; have := x.im.val_lt; omega⟩

instance : Fintype K9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.re, x.im)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

theorem nineCode_nine : ∀ i : Fin 9, nineCode (nine i.val) = i := by decide

theorem nine_nineCode : ∀ x : K9, nine (nineCode x).val = x := by decide

theorem card_nineField : Fintype.card K9 = 9 := by decide

end TruthMines.ChowdhuryArcMatrixRankSeparation

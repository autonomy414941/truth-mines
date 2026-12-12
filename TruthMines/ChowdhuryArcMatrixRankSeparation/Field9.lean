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
def decodeK9 (n : ℕ) : K9 := ⟨(n % 3 : ℕ), (n / 3 : ℕ)⟩

/-- Encode the two base-field coefficients by their ternary digits. -/
def encodeK9 (x : K9) : Fin 9 :=
  ⟨x.re.val + 3 * x.im.val, by have := x.re.val_lt; have := x.im.val_lt; omega⟩

instance : Fintype K9 :=
  Fintype.ofEquiv (ZMod 3 × ZMod 3)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ (x.re, x.im)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

theorem encodeK9_decodeK9 : ∀ i : Fin 9, encodeK9 (decodeK9 i.val) = i := by decide

theorem decodeK9_encodeK9 : ∀ x : K9, decodeK9 (encodeK9 x).val = x := by decide

theorem card_K9 : Fintype.card K9 = 9 := by decide

end TruthMines.ChowdhuryArcMatrixRankSeparation

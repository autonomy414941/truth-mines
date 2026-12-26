module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.EquivFin

/-! # The nine-element field with a base-three encoding -/

@[expose] public section

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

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

/-- Addition on ternary codes (`0..8`) for `K9`. -/
def addCode9Nat (x y : ℕ) : ℕ :=
  ((x % 3 + y % 3) % 3) + 3 * ((x / 3 + y / 3) % 3)

/-- Negation on ternary codes (`0..8`) for `K9`. -/
def negCode9Nat (x : ℕ) : ℕ :=
  ((3 - x % 3) % 3) + 3 * ((3 - x / 3) % 3)

/-- Subtraction on ternary codes (`0..8`) for `K9`. -/
def subCode9Nat (x y : ℕ) : ℕ :=
  ((x % 3 + 3 - y % 3) % 3) + 3 * ((x / 3 + 3 - y / 3) % 3)

/-- Multiplication on ternary codes (`0..8`) for `K9`. -/
def mulCode9Nat (x y : ℕ) : ℕ :=
  let a := x % 3
  let b := x / 3
  let c := y % 3
  let d := y / 3
  ((a * c + b * d) % 3) + 3 * ((a * d + b * c + b * d) % 3)

theorem addCode9Nat_lt (x y : ℕ) : addCode9Nat x y < 9 := by
  unfold addCode9Nat; omega

theorem negCode9Nat_lt (x : ℕ) : negCode9Nat x < 9 := by
  unfold negCode9Nat; omega

theorem mulCode9Nat_lt (x y : ℕ) : mulCode9Nat x y < 9 := by
  dsimp only [mulCode9Nat]; omega

private theorem decodeK9_addCode9Nat_fin : ∀ x y : Fin 9,
    decodeK9 (addCode9Nat x.val y.val) = decodeK9 x.val + decodeK9 y.val := by decide

private theorem decodeK9_negCode9Nat_fin : ∀ x : Fin 9,
    decodeK9 (negCode9Nat x.val) = -decodeK9 x.val := by decide

private theorem decodeK9_mulCode9Nat_fin : ∀ x y : Fin 9,
    decodeK9 (mulCode9Nat x.val y.val) = decodeK9 x.val * decodeK9 y.val := by decide

theorem decodeK9_addCode9Nat {x y : ℕ} (hx : x < 9) (hy : y < 9) :
    decodeK9 (addCode9Nat x y) = decodeK9 x + decodeK9 y :=
  decodeK9_addCode9Nat_fin ⟨x, hx⟩ ⟨y, hy⟩

theorem decodeK9_negCode9Nat {x : ℕ} (hx : x < 9) :
    decodeK9 (negCode9Nat x) = -decodeK9 x :=
  decodeK9_negCode9Nat_fin ⟨x, hx⟩

theorem decodeK9_mulCode9Nat {x y : ℕ} (hx : x < 9) (hy : y < 9) :
    decodeK9 (mulCode9Nat x y) = decodeK9 x * decodeK9 y :=
  decodeK9_mulCode9Nat_fin ⟨x, hx⟩ ⟨y, hy⟩

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation

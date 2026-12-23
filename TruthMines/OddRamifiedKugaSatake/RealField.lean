module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The nonsquare defining the real quadratic field
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

theorem two_not_square (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hq : IsSquare ((2 : ℕ) : ℚ) := ⟨r, by simpa [sq] using h.symm⟩
  obtain ⟨n, hn⟩ := Rat.isSquare_natCast_iff.mp hq
  rcases le_or_gt n 1 with h₁ | h₁
  · have h₂ := Nat.mul_le_mul h₁ h₁
    omega
  · have h₂ : 2 * 2 ≤ n * n := Nat.mul_le_mul h₁ h₁
    omega

namespace RM

/-- This fact equips the rational quadratic algebra with its field structure. -/
scoped instance two_nonsquare : Fact (¬IsSquare (2 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ => two_not_square r (by rw [sq, ← hr])⟩

end RM

end TruthMines.OddRamifiedKugaSatake

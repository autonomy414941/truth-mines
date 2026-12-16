module

public import TruthMines.StanleyDeficit.Spaces
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Range

/-!
# Partitions of exponent sets

These definitions apply to ordinary monomial ideals and integral
closures alike. Every free space must lie entirely in the given family.
-/

@[expose] public section

namespace TruthMines.AnalyticSpread

open Set StanleyDeficit

variable {W : Type}

/-- Finite Stanley decomposition in the fine multigrading. -/
def Decomposes (D : Set (W → ℕ)) (P : Finset (Space W)) : Prop :=
  (∀ p ∈ P, ∀ x, p.contains x → x ∈ D) ∧
  ∀ x ∈ D, ∃! p, p ∈ P ∧ p.contains x

variable [Fintype W]

theorem finite_box (M : ℕ) : {x : W → ℕ | ∀ i, x i ≤ M}.Finite := by
  classical
  refine (finite_range (fun x : W → Fin (M + 1) => fun i => (x i).val)).subset ?_
  exact fun x hx => ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hx i)⟩, rfl⟩

end TruthMines.AnalyticSpread

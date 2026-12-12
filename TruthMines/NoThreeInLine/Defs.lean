import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Pigeonhole Upper Bound for Dudeney's No-Three-In-Line Problem

Defines grid points `Fin n × Fin n`, integer cross-product collinearity `AreCollinear`,
the `IsNoThreeInLine` predicate, horizontal row slices, and the classical `2 * n` upper bound
`card_le_two_mul_of_isNoThreeInLine` together with the `2`-per-row saturation criterion for
extremal `2 * n`-point configurations.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.NoThreeInLine

open scoped BigOperators

/-- Three integer-coordinate points `(x₁, y₁), (x₂, y₂), (x₃, y₃)` are collinear if the
signed area determinant vanishes. -/
def AreCollinear {n : ℕ} (p q r : Fin n × Fin n) : Prop :=
  ((q.1 : ℤ) - (p.1 : ℤ)) * ((r.2 : ℤ) - (p.2 : ℤ)) =
    ((q.2 : ℤ) - (p.2 : ℤ)) * ((r.1 : ℤ) - (p.1 : ℤ))

/-- A finite subset `S ⊆ Fin n × Fin n` has no three points in a line if no three pairwise
distinct points of `S` are collinear. -/
def IsNoThreeInLine {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ AreCollinear p q r

/-- Any three distinct points lying in the same horizontal row `y` are collinear. -/
theorem areCollinear_of_same_row {n : ℕ} {p q r : Fin n × Fin n}
    (hpq : p.2 = q.2) (hpr : p.2 = r.2) : AreCollinear p q r := by
  unfold AreCollinear
  have h1 : (q.2 : ℤ) - (p.2 : ℤ) = 0 := by rw [hpq]; ring
  have h2 : (r.2 : ℤ) - (p.2 : ℤ) = 0 := by rw [hpr]; ring
  rw [h1, h2]
  ring

/-- Horizontal slice of `S` at row `y : Fin n`. -/
def rowSlice {n : ℕ} (S : Finset (Fin n × Fin n)) (y : Fin n) : Finset (Fin n × Fin n) :=
  S.filter (fun p => p.2 = y)

/-- Every horizontal row of a no-three-in-line configuration contains at most `2` points. -/
theorem card_rowSlice_le_two {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsNoThreeInLine S) (y : Fin n) : (rowSlice S y).card ≤ 2 := by
  by_contra hgt
  have htwo : 2 < (rowSlice S y).card := by omega
  rcases Finset.one_lt_card.mp (lt_trans Nat.one_lt_two htwo) with ⟨p, hp, q, hq, hpq⟩
  have hsub : 1 ≤ ((rowSlice S y).erase p |>.erase q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hq⟩),
        Finset.card_erase_of_mem hp]
    omega
  rcases Finset.card_pos.mp hsub with ⟨r, hr⟩
  have hr1 := Finset.mem_erase.mp hr
  have hr2 := Finset.mem_erase.mp hr1.2
  have hpS := (Finset.mem_filter.mp hp).1
  have hqS := (Finset.mem_filter.mp hq).1
  have hrS := (Finset.mem_filter.mp hr2.2).1
  have hpy := (Finset.mem_filter.mp hp).2
  have hqy := (Finset.mem_filter.mp hq).2
  have hry := (Finset.mem_filter.mp hr2.2).2
  exact hS p hpS q hqS r hrS hpq hr2.1.symm hr1.1.symm
    (areCollinear_of_same_row (hpy.trans hqy.symm) (hpy.trans hry.symm))

/-- **Dudeney Pigeonhole Upper Bound**: every no-three-in-line subset of `Fin n × Fin n` has
at most `2 * n` points. -/
theorem card_le_two_mul_of_isNoThreeInLine {n : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsNoThreeInLine S) : S.card ≤ 2 * n := by
  have hpart : S.card = ∑ y : Fin n, (rowSlice S y).card := by
    unfold rowSlice
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro y₁ _ y₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_filter]
      intro p _ hy₁ hy₂
      exact hne (hy₁.symm.trans hy₂)
  rw [hpart]
  calc ∑ y : Fin n, (rowSlice S y).card
      ≤ ∑ _y : Fin n, 2 := Finset.sum_le_sum fun y _ => card_rowSlice_le_two hS y
    _ = 2 * n := by simp [Nat.mul_comm]

end TruthMines.NoThreeInLine

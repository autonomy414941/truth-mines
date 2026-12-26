module

public import TruthMines.Results.BicyclicCoinvariants.Statement
import TruthMines.Results.BicyclicCoinvariants.Cyclic
import TruthMines.Results.BicyclicCoinvariants.Graph

/-!
# The elementary divisor profile of a bicyclic presentation
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BicyclicCoinvariants

open Finset
open scoped Classical Matrix PowerSeries

variable {p s : ℕ} [Fact p.Prime]

private theorem reduce (H C : Mat p s) {d : ℕ} (E : Fin d → Mat p s) (a b n : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    ∃ U : Mat p s, residue U = 1 ∧ presented T E a b n = orderAt (U*T) a b n := by
  intro T
  obtain ⟨U, hu, he⟩ := root_at H C E b n
  exact ⟨U, hu, root_order T (U*T) E (by simp [T]) he a⟩

private theorem at_origin (H C : Mat p s) {d : ℕ} (E : Fin d → Mat p s) (n : ℕ) :
    let T := Y p s * H + (p : Mat p s)*C
    presented T E 0 0 n = orderAt T 0 0 n := by
  intro T
  obtain ⟨U, hu, he⟩ := reduce H C E 0 0 n
  exact he.trans (base_order U T (unit_one hu) n)

/-- All truncation orders for a square presentation with nonsingular
residual tangent in every nonzero rational direction. -/
theorem bicyclic : Claim.bicyclic := by
  intro p hp h3 s H C hh d E a b n hba
  let T := Y p s * H + (p : Mat p s)*C
  obtain ⟨U, hu, he⟩ := reduce H C E a b n
  have hH : IsUnit ((U*H)^p - U*H) := by
    apply unit_lift
    simpa only [map_sub, map_pow, map_mul, hu, one_mul] using hh.map residue
  have hm : Y p s * (U*H) + (p : Mat p s)*(U*C) = U*T := by
    have hy : Commute (Y p s) U := Algebra.commutes _ _
    unfold T
    rw [mul_add, ← mul_assoc U, ← hy.eq, mul_assoc, ← mul_assoc U _ C,
      ← Nat.cast_comm p U, mul_assoc (p : Mat p s)]
  have hg := graph_order p h3 s (U*H) (U*C) hH a b n hba
  dsimp only at hg ⊢
  rw [hm, base_order U T (unit_one hu)] at hg
  rw [he, at_origin H C E]
  exact hg

end TruthMines.Results.BicyclicCoinvariants

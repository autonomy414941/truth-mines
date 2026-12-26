module

public import TruthMines.Results.StanleyOscillation.Planes

/-!
# Finite partitions of the quotient

The piece selected at a standard monomial is constant on its whole
space when the power is odd. At all powers finiteness also follows
directly by clamping all coordinates.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open Core.Combinatorics V

theorem odd_lower {k : ℕ} (hk : k % 2 = 1) :
    ∃ P, Decomposes (ordinary ideal k)ᶜ P ∧ ∀ s ∈ P, 2 ≤ s.free.card := by
  obtain ⟨P, hP, hmem⟩ := Decomposes.of_fibers (D := (ordinary ideal k)ᶜ) (piece k) (top k)
    (fun x _ => piece_bound k x)
    (fun x _ => piece_self k x)
    (fun _ hx _ hy => piece_same hk hx hy)
  refine ⟨P, hP, fun s hs => ?_⟩
  obtain ⟨x, _, rfl⟩ := hmem s hs
  exact piece_two k x

theorem all_finite (k : ℕ) : ∃ P, Decomposes (ordinary ideal k)ᶜ P := by
  apply Decomposes.of_clamp (M := top k)
  intro x
  have he : stem k (clamp (top k) x) = stem k x := by
    funext i
    cases i <;> simp [stem, clamp, vec]
  have hc : C (clamp (top k) x) = 0 ↔ C x = 0 := by
    simp only [C, clamp, top]
    omega
  rw [standard_iff, standard_iff, ← stem_quota k (clamp _ x), he, stem_quota]
  unfold extra
  rw [← stem_side k (clamp _ x), he, stem_side, hc]

end TruthMines.Results.StanleyOscillation

module

public import TruthMines.Results.StanleyPowers.Powers

/-!
# Existence of finite decompositions on both sides

Membership in the m-th power is preserved by clamping all exponents
at 2m. Each fiber of this operation is a Stanley space.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset Core.Combinatorics

export TruthMines.Core.Combinatorics (clamp)

alias finite_spaces := Core.Combinatorics.Decomposes.of_clamp

variable {W : Type} [Fintype W]

theorem clamp_power {D : Set (Finset W)} (hd : Up D) {m : ℕ} (hm : 0 < m)
    (z : Vars W → ℕ) :
    clamp (2 * m) z ∈ ordinary (stairs D) m ↔ z ∈ ordinary (stairs D) m := by
  rw [← repack z]
  generalize z (.inr false) = a
  generalize z (.inr true) = b
  generalize (fun i => z (.inl i)) = x
  have he : clamp (2 * m) (pack x a b) =
      pack (clamp (2 * m) x) (min a (2 * m)) (min b (2 * m)) := by
    funext j
    rcases j with i | (_ | _) <;> rfl
  have hs : supp (clamp (2 * m) x) = supp x := by
    ext i
    simp [clamp, hm]
  rw [he, power_iff hd, power_iff hd, hs]
  apply or_congr _ (and_congr_left' _)
  · omega
  omega

end TruthMines.Results.StanleyPowers

/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ShortOverlaps.Scale

/-!
# Stanovnik's upper bound for codes without short overlaps

Lidija Stanovnik, "Codes with restricted overlaps: expandability,
constructions, and bounds" (2025), Section 5.1, asks whether every
q-ary length-n code without overlaps of lengths 1 through k has
at most q^n k^k / (k+1)^(k+1) words. This includes the case n < 2k.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ShortOverlaps

open Finset SecondOrder
noncomputable section

variable {q k n m i j : ℕ} {u v w : List (Fin q)}
variable {L R : ℕ → Finset (List (Fin q))} {C : Finset (List (Fin q))}

/-- Stanovnik's conjecture, with the denominator cleared. -/
theorem stanovnik (hq : 2 ≤ q) (hk : 1 ≤ k) (hn : k < n) (hc : Restricted k n C) :
    C.card * (k+1)^(k+1) ≤ q^n * k^k := by
  rcases C.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨F,hF⟩ := profile_bound hk hn.le hc h
  exact (Nat.mul_le_mul_right _ hF).trans (crossing_bound hq hk F)

end

end TruthMines.NonOverlappingCodes.ShortOverlaps

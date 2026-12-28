module

public import TruthMines.Results.ZetaMultiplicity.RefinedDensity
import Mathlib.Tactic.FieldSimp

/-!
# Orders in tetrahedral fixed fields

For q congruent to one modulo twelve, the corrected torus estimate
gives order at least (q−1)/12 on a lower proportion (q−3)/(2q)
of the zero mass.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Odd.Tetrahedral

variable {F M : Type} [Field F] [Fintype F] [Field M] [NumberField M]
    {H : Subgroup PSL(2,F)} (h : Tetrahedral H)
    (hq : Fintype.card F % 12 = 1) (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hq hρ

theorem refined :
    ((Fintype.card F : ℝ) - 3) / (2 * Fintype.card F) ≤
      certifiedDensity (subfield ρ H) (Fintype.card F / 12) := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  let n := Fintype.card F / 12 - 1
  have hn : n + 1 = Fintype.card F / 12 := by dsimp [n]; omega
  have hd : 2 * Nat.card (T F) - Nat.card H * n = 12 := by rw [h.card]; omega
  have hb : 7 * (2 * Nat.card (T F)) - Nat.card H * n = 6 * Fintype.card F + 6 := by
    rw [h.card]; omega
  have hh := h.pieces.refined (by decide) (by omega) (n := n) (by omega) ρ hρ
  dsimp only at hh
  rw [hn, hd, hb] at hh
  refine le_trans (le_of_eq ?_) hh
  push_cast
  have hp' : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp
  ring

end TruthMines.ZetaMultiplicity.Odd.Tetrahedral

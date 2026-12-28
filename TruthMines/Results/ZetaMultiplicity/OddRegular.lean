module

public import TruthMines.Results.ZetaMultiplicity.InvolutionOrders
public import TruthMines.Results.ZetaMultiplicity.RefinedDensity

/-!
# Large orders in the regular action in odd characteristic

If q is one modulo four then, up to 2/q of the total mass, the
nontrivial zeros in the top field have order at least q−1.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {M : Type} [Field M] [NumberField M]

theorem certified_bot {G : Type} [Group G] [Finite G] (ρ : G →* Gal(M/ℚ))
    (hρ : Function.Injective ρ) (n : ℕ) :
    certifiedDensity (subfield ρ ⊥) n = certifiedDensity M n := by
  have he := subfield_degree ρ hρ ⊥
  rw [Subgroup.card_bot, one_mul] at he
  simp only [certifiedDensity, minorants, subfield_bot_multiplicity, he]

namespace Odd

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem trivial_pieces : ToralPieces (⊥ : Subgroup PSL(2,F)) 1 := by
  exact ⟨fun _ => ⊥, fun _ => bot_le, fun x => by simp⟩

theorem regular_certificate (hq : Fintype.card F % 4 = 1)
    (ρ : PSL(2,F) →* Gal(M/ℚ)) (hρ : Function.Injective ρ) :
    1 - 2 / (Fintype.card F : ℝ) ≤
      certifiedDensity M (Fintype.card F - 1) := by
  have ht := card_T (F := F) (by omega)
  have hp := Fintype.one_lt_card (α := F)
  have hh := trivial_pieces.refined le_rfl hq (n := Fintype.card F - 2)
    (by rw [Subgroup.card_bot]; omega) ρ hρ
  have hd : 2 * Nat.card (T F) - (Fintype.card F - 2) = 1 := by omega
  have he : Fintype.card F - 2 + 1 = Fintype.card F - 1 := by omega
  simpa only [certified_bot ρ hρ, Subgroup.card_bot, he, one_mul, hd, Nat.cast_one, one_add_one_eq_two]
    using hh

end Odd
end TruthMines.ZetaMultiplicity

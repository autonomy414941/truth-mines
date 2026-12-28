module

public import TruthMines.Results.ZetaMultiplicity.FixedAction
public import TruthMines.Results.ZetaMultiplicity.Orders
public import TruthMines.Results.ZetaMultiplicity.Frobenius

/-! # The divisibility of the loss for a Frobenius pair -/

@[expose] public noncomputable section

namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G M : Type} [Group G] [Finite G] [Field M] [NumberField M]
    {C U : Subgroup G} (h : FrobeniusPair C U)
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ)

include h hρ

theorem loss (s : ℂ) :
    multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s =
      (Nat.card C : ℤ) * (multiplicity (subfield ρ C) s -
        multiplicity (subfield ρ (C ⊔ U)) s) := by
  by_cases hs : 0 < s.re ∧ s.re < 1
  · have hh := order_identity ρ hρ C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
      (fun x => by simpa only [one_mul] using h.relation x) s
    simp only [Nat.cast_one, one_mul] at hh
    simp only [multiplicity, ite_eq_left hs, mul_sub]
    omega
  · simp [multiplicity, hs]

theorem divides (s : ℂ) :
    (Nat.card C : ℤ) ∣ multiplicity (subfield ρ ⊥) s - multiplicity (subfield ρ U) s := by
  exact ⟨_,h.loss ρ hρ s⟩

end TruthMines.ZetaMultiplicity.FrobeniusPair

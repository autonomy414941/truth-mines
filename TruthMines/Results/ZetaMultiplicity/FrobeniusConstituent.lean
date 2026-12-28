module

public import TruthMines.Results.ZetaMultiplicity.CosetCharacters
public import TruthMines.Results.ZetaMultiplicity.FrobeniusOrders

/-! # Divisibility of constituent multiplicities for a Frobenius pair -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity.FrobeniusPair

variable {G : Type} [Group G] [Finite G] {C U : Subgroup G}
variable [TopologicalSpace G] [DiscreteTopology G] (h : FrobeniusPair C U)

include h

theorem divides_mult (i : Irr ℂ G) :
    (Nat.card C : ℤ) ∣ ((cosetRep (⊥ : Subgroup G)).mult i : ℤ) - (cosetRep U).mult i := by
  have he := mult_identity C U ⊥ (C ⊔ U) (Nat.card C) 1 1 (Nat.card C)
    (fun x => by simpa only [one_mul] using h.relation x) i
  simp only [one_mul] at he
  refine ⟨((cosetRep C).mult i : ℤ) - (cosetRep (C ⊔ U)).mult i, ?_⟩
  zify at he
  rw [mul_sub]
  omega

end TruthMines.ZetaMultiplicity.FrobeniusPair

module

public import Mathlib.GroupTheory.Coset.Card
public import TruthMines.Core.NumberTheory.Arith.Artin.CosetFixedPoints

/-!
# Counting conjugation transporters

The shared fixed-coset count and its surjective transport now live in
Core; the transporter counts below reuse the same integer-valued
permutation character.
-/

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

namespace TruthMines.ZetaMultiplicity

variable {G Γ : Type*} [Group G] [Group Γ]

def transporters (x y : G) : ℕ := Nat.card {g : G // g⁻¹ * x * g = y}

theorem transporters_conj (x : G) {a b : G} (h : IsConj a b) :
    transporters x a = transporters x b := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.mulRight c⁻¹)
  intro g
  change g⁻¹ * x * g = a ↔ (g * c⁻¹)⁻¹ * x * (g * c⁻¹) = c * a * c⁻¹
  simp [mul_assoc]
  rw [← mul_assoc x g, ← mul_assoc g⁻¹ (x*g), mul_left_inj]

theorem sum_transporters (x : G) (H : Subgroup G) [Finite G] [Fintype H] :
    ∑ y : H, transporters x y = Nat.card H * fixed x H := by
  let S := {c : G ⧸ H | x • c = c}
  let U := {g : G // g⁻¹ * x * g ∈ H}
  have e : U ≃ ↥(QuotientGroup.mk ⁻¹' S) := by
    refine Equiv.subtypeEquiv (Equiv.refl G) ?_
    intro g
    change g⁻¹ * x * g ∈ H ↔ x • (g : G ⧸ H) = (g : G ⧸ H)
    rw [eq_comm, MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, mul_assoc]
  have e' : (Σ y : H, {g : G // g⁻¹ * x * g = y.val}) ≃ U :=
    { toFun := fun ⟨y, g, hg⟩ => ⟨g, hg.symm ▸ y.property⟩
      invFun := fun g => ⟨⟨_, g.property⟩, g.val, rfl⟩
      left_inv := by rintro ⟨⟨y, hy⟩, g, hg⟩; dsimp at hg; subst y; rfl
      right_inv := by intro; rfl }
  have card := Nat.card_congr ((e'.trans e).trans
    (QuotientGroup.preimageMkEquivSubgroupProdSet H S))
  rw [Nat.card_sigma, Nat.card_prod] at card
  exact card

theorem transporters_one [Finite G] (x : G) : transporters x 1 = fixed x ⊥ := by
  have h : ((default : (⊥ : Subgroup G)) : G) = 1 :=
    (default : (⊥ : Subgroup G)).property
  simpa [h] using sum_transporters x ⊥

end TruthMines.ZetaMultiplicity

module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Counting fixed cosets

A single class function computes every permutation character at a given
element. The formula is integral so it can also be used before choosing
a coefficient field for the representations.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G Γ : Type*} [Group G] [Group Γ]

def fixed (x : G) (H : Subgroup G) : ℕ := Nat.card {c : G ⧸ H // x • c = c}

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

/-- Descend cosets along a surjection, without a normality condition on H. -/
def descend (π : Γ →* G) (hπ : Function.Surjective π) (H : Subgroup G) :
    Γ ⧸ H.comap π ≃ G ⧸ H :=
  let f : Γ ⧸ H.comap π → G ⧸ H := Quotient.lift (fun g => (π g : G ⧸ H)) (by
    intro g g' h
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact (QuotientGroup.leftRel_apply.mp h : g⁻¹ * g' ∈ H.comap π))
  Equiv.ofBijective f (by
    constructor
    · intro a b
      induction a using QuotientGroup.induction_on with | _ a =>
      induction b using QuotientGroup.induction_on with | _ b =>
      change (π a : G ⧸ H) = (π b : G ⧸ H) → _
      rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
      exact fun h => h
    · intro c
      induction c using QuotientGroup.induction_on with | _ g =>
      obtain ⟨a, rfl⟩ := hπ g
      exact ⟨(a : Γ ⧸ H.comap π), rfl⟩)

theorem fixed_comap (π : Γ →* G) (hπ : Function.Surjective π) (x : Γ) (H : Subgroup G) :
    fixed x (H.comap π) = fixed (π x) H := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv (descend π hπ H) ?_
  intro c
  rw [← (descend π hπ H).injective.eq_iff]
  induction c using QuotientGroup.induction_on with | _ g =>
  change (π (x*g) : G ⧸ H) = (π g : G ⧸ H) ↔ (π x * π g : G ⧸ H) = (π g : G ⧸ H)
  rw [map_mul]

theorem transporters_one [Finite G] (x : G) : transporters x 1 = fixed x ⊥ := by
  have h : ((default : (⊥ : Subgroup G)) : G) = 1 :=
    (default : (⊥ : Subgroup G)).property
  simpa [h] using sum_transporters x ⊥

end TruthMines.ZetaMultiplicity

module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Fixed cosets under surjective group homomorphisms -/

@[expose] public noncomputable section
set_option autoImplicit false

open scoped Classical

namespace TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

variable {G Γ : Type*} [Group G] [Group Γ]

/-- The natural-number permutation character of the actual left coset action. -/
def fixed (x : G) (H : Subgroup G) : ℕ := Nat.card {c : G ⧸ H // x • c = c}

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

end TruthMines.Core.NumberTheory.Arith.CosetFixedPoints

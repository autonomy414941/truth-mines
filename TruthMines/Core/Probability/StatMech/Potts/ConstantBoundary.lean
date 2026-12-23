module

public import TruthMines.Core.Probability.StatMech.Potts.BoundaryInfluence

/-!
# Means of characters for a constant boundary condition

-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Filter Topology

variable {V S : Type*} {G : SimpleGraph V} [G.LocallyFinite] [AddCommGroup S] [Fintype S]
  {Δ Λ Λ' : Finset V} {β : ℝ}

omit [Fintype S] in
/-- The configurations on `Λ'` which vanish off `Λ`. -/
def vanishingOff (Λ Λ' : Finset V) : AddSubgroup (Λ' → S) where
  carrier := {τ | ∀ x : Λ', (x : V) ∉ Λ → τ x = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' x hx := by rw [Pi.add_apply, h x hx, h' x hx, add_zero]
  neg_mem' h x hx := by rw [Pi.neg_apply, h x hx, neg_zero]

open Classical in
/-- Configurations on `Λ'` which vanish off `Λ ⊆ Λ'` are configurations on `Λ`. -/
theorem sum_vanishingOff (h : Λ ⊆ Λ') (F : (V → S) → ℂ) :
    ∑ τ : Λ' → S, (if τ ∈ vanishingOff (S := S) Λ Λ' then F (extendSpin Λ' 0 τ) else 0) =
      ∑ ρ : Λ → S, F (extendSpin Λ 0 ρ) := by
  have h₁ (ρ : Λ → S) : extendSpin Λ' (0 : V → S) (Λ'.restrict (extendSpin Λ 0 ρ)) =
      extendSpin Λ 0 ρ := by
    funext x
    by_cases hx : x ∈ Λ'
    · rw [extendSpin_of_mem hx, Finset.restrict]
    · rw [extendSpin_of_notMem hx, extendSpin_of_notMem fun hx' ↦ hx (h hx')]
  have h₂ (τ : Λ' → S) (hτ : τ ∈ vanishingOff (S := S) Λ Λ') :
      extendSpin Λ (0 : V → S) (Λ.restrict (extendSpin Λ' 0 τ)) = extendSpin Λ' 0 τ := by
    funext x
    by_cases hx : x ∈ Λ
    · rw [extendSpin_of_mem hx, Finset.restrict]
    · rw [extendSpin_of_notMem hx]
      by_cases hx' : x ∈ Λ'
      · rw [extendSpin_of_mem hx']
        exact (hτ ⟨x, hx'⟩ hx).symm
      · rw [extendSpin_of_notMem hx']
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun τ _ ↦ Λ.restrict (extendSpin Λ' 0 τ))
    (fun ρ _ ↦ Λ'.restrict (extendSpin Λ 0 ρ)) (by simp) (fun ρ _ ↦ ?_) (fun τ hτ ↦ ?_)
    (fun ρ _ ↦ ?_) fun τ hτ ↦ ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx ↦ extendSpin_of_notMem hx⟩
  · rw [h₂ τ (Finset.mem_filter.1 hτ).2]
    funext x
    exact extendSpin_of_mem x.2
  · rw [h₁]
    funext x
    exact extendSpin_of_mem x.2
  · rw [h₂ τ (Finset.mem_filter.1 hτ).2]

open Classical in
/-- The sum of a character over the configurations on `Λ'` which vanish off `Λ` is, up to a factor,
the sum for the volume `Λ`. -/
theorem sum_subgroupWeight_vanishingOff (h : Λ ⊆ Λ') (β : ℝ) (ψ : AddChar (Δ → S) ℂ) :
    ((∑ s ∈ (edgesMeeting G Λ').powerset,
      if IsTrivialOn ψ (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') then
        subgroupWeight (Real.exp β - 1)
          (fun s ↦ constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') s else 0 : ℝ) : ℂ) =
      ((pottsWeight G Λ' β (0 : V → S) / pottsWeight G Λ β (0 : V → S) : ℝ) : ℂ) *
        openSum Λ (Real.exp β - 1) 0 (edgesMeeting G Λ).powerset (spinCharacter Δ ψ) := by
  have h₁ (ρ : Λ → S) : (pottsWeight G Λ' β (extendSpin Λ (0 : V → S) ρ) : ℂ) =
      ((pottsWeight G Λ' β (0 : V → S) / pottsWeight G Λ β (0 : V → S) : ℝ) : ℂ) *
        pottsWeight G Λ β (extendSpin Λ (0 : V → S) ρ) := by
    rw [← Complex.ofReal_mul, div_mul_eq_mul_div, ← pottsWeight_mul_comm h,
      mul_div_cancel_right₀ _ (pottsWeight_pos _ _ _).ne']
  rw [openSum_edgesMeeting, Finset.mul_sum]
  simp only [← mul_assoc, ← h₁]
  rw [← sum_vanishingOff h fun σ ↦ (pottsWeight G Λ' β σ : ℂ) * spinCharacter Δ ψ σ,
    Complex.ofReal_sum]
  have h₂ (s : Finset (Sym2 V)) :
      ((if IsTrivialOn ψ (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') then
        subgroupWeight (Real.exp β - 1)
          (fun s ↦ constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') s else 0 : ℝ) : ℂ) =
      ∑ τ : Λ' → S, if τ ∈ vanishingOff (S := S) Λ Λ' then
        (if IsConstantOn (extendSpin Λ' (0 : V → S) τ) s then
          ((Real.exp β - 1) ^ s.card : ℂ) else 0) * spinCharacter Δ ψ (extendSpin Λ' 0 τ) else 0 := by
    have h₃ := sum_spinCharacter ψ (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ')
    have h₄ : ((if IsTrivialOn ψ (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') then
        subgroupWeight (Real.exp β - 1)
          (fun s ↦ constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') s else 0 : ℝ) : ℂ) =
        ((Real.exp β - 1) ^ s.card : ℂ) *
          if IsTrivialOn ψ (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ') then
            (Nat.card (constantSpins (S := S) Λ' s ⊓ vanishingOff Λ Λ' : AddSubgroup _) : ℂ)
          else 0 := by
      split_ifs <;> simp [subgroupWeight]
    rw [h₄, ← h₃, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [AddSubgroup.mem_inf, mem_constantSpins]
    by_cases k₁ : IsConstantOn (extendSpin Λ' (0 : V → S) τ) s <;>
      by_cases k₂ : τ ∈ vanishingOff (S := S) Λ Λ' <;> simp [k₁, k₂]
  simp only [h₂]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  split_ifs
  · rw [pottsWeight_eq_sum, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  · simp

variable (G) in
/-- The mean of the character `ψ` for the boundary condition `0`. -/
noncomputable def constantMean (Λ : Finset V) (β : ℝ) (ψ : AddChar (Δ → S) ℂ) : ℝ :=
  (openSum Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset (spinCharacter Δ ψ) /
    openMass Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset).re

end TruthMines.Core.Probability.StatMech

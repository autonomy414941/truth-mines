module

public import TruthMines.Core.Probability.StatMech.Potts.BoundaryInfluence

/-!
# Means of characters for the boundary condition `0`

Let the spins form a finite abelian group. For the Potts model with the boundary condition `0`, the
means of the characters are nonnegative, and they decrease as the volume increases
(`constantMean_antitone`). So the probabilities of local events converge
(`exists_tendsto_pottsMeasure_zero`). The proof considers the smaller volume `Λ` as the larger
volume `Λ'` with the additional restriction that the spins vanish off `Λ`.

The spin `0` is the identity of the group. For another constant boundary condition the monotonicity
can fail, but every spin can be chosen as the identity of a group structure.

Reference: H.-O. Georgii, O. Häggström and C. Maes, *The random geometry of equilibrium phases*,
[arXiv:math/9905031](https://arxiv.org/abs/math/9905031), Proposition 6.9.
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
          ((Real.exp β - 1) ^ s.card : ℂ) else 0) *
            spinCharacter Δ ψ (extendSpin Λ' 0 τ) else 0 := by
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

open Classical in
variable (G) in
/-- The mean of the character `ψ` for the boundary condition `0`. -/
noncomputable def constantMean (Λ : Finset V) (β : ℝ) (ψ : AddChar (Δ → S) ℂ) : ℝ :=
  (∑ s ∈ (edgesMeeting G Λ).powerset, if IsTrivialOn ψ (constantSpins (S := S) Λ s) then
    subgroupWeight (Real.exp β - 1) (constantSpins (S := S) Λ) s else 0) /
      ∑ s ∈ (edgesMeeting G Λ).powerset,
        subgroupWeight (Real.exp β - 1) (constantSpins (S := S) Λ) s

theorem openSum_div_openMass (Λ : Finset V) (β : ℝ) (ψ : AddChar (Δ → S) ℂ) :
    openSum Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset (spinCharacter Δ ψ) /
      openMass Λ (Real.exp β - 1) (0 : V → S) (edgesMeeting G Λ).powerset =
        constantMean G Λ β ψ := by
  rw [← openSum_one_eq_openMass, openSum_one, openSum_spinCharacter, constantMean,
    Complex.ofReal_div]

/-- **The means of characters for the boundary condition `0` decrease** as the volume increases. -/
theorem constantMean_antitone (hβ : 0 ≤ β) (ψ : AddChar (Δ → S) ℂ) :
    Antitone fun Λ ↦ constantMean G Λ β ψ := fun Λ Λ' h ↦ by
  classical
  have ht : 0 ≤ Real.exp β - 1 := sub_nonneg.2 (Real.one_le_exp hβ)
  have key := sum_subgroupWeight_mul_le (H := constantSpins (S := S) Λ') ht constantSpins_union
    (vanishingOff Λ Λ') (subset_refl (edgesMeeting G Λ')) (P := IsTrivialOn ψ)
    fun K K' hK hP τ hτ ↦ hP τ (hK hτ)
  have h₁ := sum_subgroupWeight_vanishingOff (G := G) h β ψ
  have h₂ := sum_subgroupWeight_vanishingOff (G := G) h β (1 : AddChar ((∅ : Finset V) → S) ℂ)
  simp only [isTrivialOn_one, ite_true, spinCharacter_one] at h₂
  rw [openSum_spinCharacter] at h₁
  rw [openSum_one] at h₂
  norm_cast at h₁ h₂
  have hK : 0 < pottsWeight G Λ' β (0 : V → S) / pottsWeight G Λ β (0 : V → S) :=
    div_pos (pottsWeight_pos _ _ _) (pottsWeight_pos _ _ _)
  rw [h₁, h₂, mul_left_comm, mul_left_comm (∑ s ∈ _, subgroupWeight _ _ s)] at key
  simp only [constantMean]
  rw [div_le_div_iff₀ (sum_subgroupWeight_pos ht _) (sum_subgroupWeight_pos ht _)]
  linarith [le_of_mul_le_mul_left key hK]

theorem constantMean_nonneg (hβ : 0 ≤ β) (ψ : AddChar (Δ → S) ℂ) : 0 ≤ constantMean G Λ β ψ := by
  classical
  have ht : 0 ≤ Real.exp β - 1 := sub_nonneg.2 (Real.one_le_exp hβ)
  refine div_nonneg (Finset.sum_nonneg fun s _ ↦ ?_) (sum_subgroupWeight_pos ht _).le
  split_ifs
  exacts [subgroupWeight_nonneg ht s, le_rfl]

open MeasureTheory in
/-- The probabilities of local events for the boundary condition `0` converge as the volume
increases. -/
theorem exists_tendsto_pottsMeasure_zero [MeasurableSpace S] [MeasurableSingletonClass S]
    (hβ : 0 ≤ β) {F : Finset V} {A : Set (V → S)} (hA : DependsOn (· ∈ A) (F : Set V)) :
    ∃ c, Tendsto (fun Λ ↦ (pottsMeasure G Λ β (0 : V → S)).real A) atTop (𝓝 c) := by
  obtain ⟨b, hb⟩ := exists_pottsMeasure_real_eq_sum (G := G) (S := S) hA
  have h (ψ : AddChar (F → S) ℂ) := tendsto_atTop_ciInf (constantMean_antitone (G := G) hβ ψ)
    ⟨0, by rintro _ ⟨Λ, rfl⟩; exact constantMean_nonneg hβ ψ⟩
  have h₁ := tendsto_finsetSum Finset.univ fun ψ _ ↦
    ((Complex.continuous_ofReal.tendsto _).comp (h ψ)).const_mul (b ψ)
  refine ⟨_, ((Complex.continuous_re.tendsto _).comp h₁).congr fun Λ ↦ ?_⟩
  have h₂ := hb Λ β 0
  simp only [openSum_div_openMass] at h₂
  simp only [Function.comp_apply, ← h₂, Complex.ofReal_re]

end TruthMines.Core.Probability.StatMech

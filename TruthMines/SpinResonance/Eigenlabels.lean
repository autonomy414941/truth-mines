module

public import TruthMines.SpinResonance.Spectral
public import TruthMines.SpinResonance.Commutator

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

variable {w : Sites N → ℝ} {U : Frame N}

/-- Change from the energy-coordinate description back to physical spins. -/
def pull (U : Frame N) (A : Op N) : Op N :=
  (readout U.symm).comp (A.comp (readout U))

theorem pull_apply (A : Op N) (v : Spin N) : pull U A v = U.symm (A (U v)) := rfl

@[simp] theorem apply_pull (A : Op N) (v : Spin N) : U (pull U A v) = A (U v) := by
  rw [pull_apply, U.apply_symm_apply]

def Diagonalizes.charge (hU : Diagonalizes w U) (j : Sites N) : Bit (xxz w) where
  P := pull U (occupancy j)
  self u v := by
    rw [← readout_inner U, ← readout_inner U u, apply_pull, apply_pull]
    exact diagonal_symm _ _ _
  twice u := by
    apply U.injective
    simp only [apply_pull, occupancy_idem]
  conserved u := by
    obtain ⟨E,h⟩ := hU
    apply U.injective
    rw [apply_pull, h, h, apply_pull]
    apply PiLp.ext
    intro s
    by_cases hj : j ∈ s <;> simp [hj]

private theorem common_string (u v : Spin N) (hu : u ≠ 0)
    (h : ∀ i, (occupancy i u = 0 ∧ occupancy i v = 0) ∨
      (occupancy i u = u ∧ occupancy i v = v)) :
    ∃ a : ℂ, v = a • u := by
  have he : ∃ s, u s ≠ 0 := by
    by_contra! h'
    exact hu (PiLp.ext fun s => h' s)
  obtain ⟨s,hs⟩ := he
  have h₀ (t : Config N) (ht : t ≠ s) : u t = 0 ∧ v t = 0 := by
    have hh : ∃ j, ¬ (j ∈ t ↔ j ∈ s) := by
      by_contra! hf
      exact ht (Finset.ext hf)
    obtain ⟨j,hj⟩ := hh
    rcases h j with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · have hjs : j ∉ s := by
        intro hjs
        have := congrArg (fun y : Spin N => y s) h₁
        simp [hjs,hs] at this
      have hjt : j ∈ t := by tauto
      constructor
      · simpa [hjt] using congrArg (fun y : Spin N => y t) h₁
      · simpa [hjt] using congrArg (fun y : Spin N => y t) h₂
    · have hjs : j ∈ s := by
        by_contra hjs
        have := congrArg (fun y : Spin N => y s) h₁.symm
        simp [hjs,hs] at this
      have hjt : j ∉ t := by tauto
      constructor
      · simpa [hjt] using congrArg (fun y : Spin N => y t) h₁.symm
      · simpa [hjt] using congrArg (fun y : Spin N => y t) h₂.symm
  refine ⟨v s / u s, PiLp.ext ?_⟩
  intro t
  by_cases ht : t = s
  · subst t
    simp [hs]
  · simp [(h₀ t ht).1, (h₀ t ht).2]

/-- Every diagonalizer provides a simultaneous complete system. -/
def Diagonalizes.labels (hU : Diagonalizes w U) : Labels w (Sites N) where
  bit := hU.charge
  linear j a u := by
    change pull U (occupancy j) _ = a • pull U (occupancy j) u
    apply U.injective
    rw [apply_pull, map_smul U, map_smul U, apply_pull]
    apply PiLp.ext
    intro s
    by_cases h : j ∈ s <;> simp [h]
  compatible i j u := by
    apply U.injective
    simp only [Diagonalizes.charge, apply_pull]
    apply PiLp.ext
    intro s
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [hi,hj]
  complete u v hu h := by
    have hh : ∀ i, (occupancy i (U u) = 0 ∧ occupancy i (U v) = 0) ∨
        (occupancy i (U u) = U u ∧ occupancy i (U v) = U v) := by
      intro i
      rcases h i with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · left
        simpa only [Diagonalizes.charge, apply_pull, map_zero] using
          And.intro (congrArg U h₁) (congrArg U h₂)
      · right
        simpa only [Diagonalizes.charge, apply_pull] using
          And.intro (congrArg U h₁) (congrArg U h₂)
    obtain ⟨a,ha⟩ := common_string (U u) (U v) ((map_ne_zero_iff U U.injective).mpr hu) hh
    exact ⟨a, U.injective (by rw [map_smul,ha])⟩

end TruthMines.SpinResonance

module

public import TruthMines.Results.LatticeSpectralCondition.Planes

/-!
# The Euclidean norm from successive changes of time direction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {K : Set SpectralBox} {p : SpectralBox}

private theorem step_sum {D X W u f : ℝ} (hu : 0 ≤ u)
    (hu' : u ≤ D) (hf : 1 ≤ f)
    (hx : X ≤ (D-u)*(1+(D-u)/8)) (hw : W ≤ f*X) :
    u + W ≤ f*(1+D/8)*D := by
  have hx' : u + X ≤ (1+D/8)*D := by
    nlinarith [mul_le_mul_of_nonneg_left hu' hu]
  linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ f by linarith),
    mul_le_mul_of_nonneg_right hf hu]

/-- Global lattice mass-shell inequality on the full joint support. For
r = exp(-E) we have latticeEnergySq r = 4 sinh²(E/2). The mass parameter
m may be any lower bound on 2 sinh(E/2), for instance zero. Only finite
energies (positive transfer parameters) enter the statement. -/
theorem lattice_mass_shell (A : Finset (Fin 3)) (hA : ∀ i ∈ A, ∃ D, SlicePair i K D)
    {m : ℝ} (hK : ∀ x ∈ K, 0 < x.1.val → m^2 ≤ latticeEnergySq x.1.val)
    (hp : p ∈ K) (h0 : 0 < p.1.val) :
    m^2 + ∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
      (1 + latticeEnergySq p.1.val / 8)^A.card * latticeEnergySq p.1.val := by
  induction A using Finset.induction_on generalizing p with
  | empty => simpa using hK p hp h0
  | @insert i A hi ih =>
    obtain ⟨D, hD⟩ := hA i (Finset.mem_insert_self i A)
    obtain ⟨x, hx, he, hl, hs⟩ := hD.drop hp h0
    have hx0 := h0.trans_le hl
    have ind := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) hx hx0
    have hsum : ∑ j ∈ A, ‖1 - (x.2 j : ℂ)‖ ^ 2 = ∑ j ∈ A, ‖1 - (p.2 j : ℂ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [← halfChord_eq, ← halfChord_eq, halfChord_eq_of_mask (fun h : j = i => hi (h ▸ hj)) he]
    rw [hsum] at ind
    have hu : ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ latticeEnergySq p.1.val := by
      rw [latticeEnergySq, le_div_iff₀ h0, mul_comm]
      exact hD.component hp
    have hd := energy_nonneg h0
    have hx' := energy_nonneg hx0
    have hi' := ind.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl
        (div_le_div_of_nonneg_right (energy_antitone h0 hl x.1.property.2)
          (by norm_num : (0:ℝ) ≤ 8))) _) hx')
    rw [halfChord_eq] at hs
    rw [Finset.sum_insert hi, add_left_comm, Finset.card_insert_of_notMem hi, pow_succ]
    exact step_sum (sq_nonneg _) hu (one_le_pow₀ (by linarith)) hs hi'

end TruthMines.LatticeSpectralCondition

module

public import TruthMines.LatticeSpectralCondition.Planes

/-!
# The Euclidean norm from successive changes of time direction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {K : Set SpectralBox} {p : SpectralBox}

/-- The damping factor in the iteration is evaluated only once at the
starting energy; all later energies are smaller. The floor m can be zero. -/
theorem iterate_planes (A : Finset (Fin 3)) (hA : ∀ i ∈ A, ∃ D, SlicePair i K D)
    {m : ℝ} (hm : 0 ≤ m) (hK : ∀ x ∈ K, m ≤ halfEnergy x.1.val) (hp : p ∈ K)
    (hb : halfEnergy p.1.val ≤ 1/8) :
    (1 - 5 * halfEnergy p.1.val ^ 2)^A.card * (m^2 + ∑ i ∈ A, halfChord i p)
      ≤ halfEnergy p.1.val ^ 2 := by
  induction A using Finset.induction_on generalizing p with
  | empty => simpa using pow_le_pow_left₀ hm (hK p hp) 2
  | @insert i A hi ih =>
    obtain ⟨D, hD⟩ := hA i (Finset.mem_insert_self i A)
    obtain ⟨x, hx, he, hl, hs⟩ := hD.drop hp hb
    have ind := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) hx (hl.trans hb)
    have hsum : ∑ j ∈ A, halfChord j x = ∑ j ∈ A, halfChord j p := by
      apply Finset.sum_congr rfl
      intro j hj
      exact halfChord_eq_of_mask (fun h : j = i => hi (h ▸ hj)) he
    rw [hsum] at ind
    let d := 1 - 5 * halfEnergy p.1.val ^ 2
    have hd : 0 ≤ d := by
      dsimp [d]
      nlinarith [halfEnergy_nonneg p.1.property.1 p.1.property.2]
    have hd1 : d ≤ 1 := sub_le_self _ (by positivity)
    have hdx : d ≤ 1 - 5 * halfEnergy x.1.val ^ 2 := by
      dsimp [d]
      linarith [pow_le_pow_left₀ (hm.trans (hK x hx)) hl 2]
    have hlow := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hdx A.card)
      (add_nonneg (sq_nonneg m) (Finset.sum_nonneg (fun j _ => halfChord_nonneg j p)))).trans ind
    have hc := mul_le_of_le_one_left (halfChord_nonneg i p) (pow_le_one₀ hd hd1 (n := A.card))
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    calc
      _ = d * (d^A.card * halfChord i p + d^A.card * (m^2 + ∑ j ∈ A, halfChord j p)) := by
        unfold d
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hc hlow) hd).trans hs

/-- Finite-spacing mass-shell inequality on the full joint support.
Here m is the infimum of tanh(E/2) on the sector, or any smaller nonnegative
lower bound. Taking zero requires no positive gap hypothesis. -/
theorem lattice_mass_shell (A : Finset (Fin 3)) (hA : ∀ i ∈ A, ∃ D, SlicePair i K D)
    {m : ℝ} (hm : 0 ≤ m) (hK : ∀ x ∈ K, m ≤ halfEnergy x.1.val) (hp : p ∈ K)
    (hb : halfEnergy p.1.val ≤ 1/8) :
    (1 - 5 * halfEnergy p.1.val ^ 2)^A.card *
      (4*m^2 + ∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤ 4 * halfEnergy p.1.val ^ 2 := by
  simp_rw [← halfChord_eq, ← Finset.mul_sum]
  linarith [iterate_planes A hA hm hK hp hb]

end TruthMines.LatticeSpectralCondition

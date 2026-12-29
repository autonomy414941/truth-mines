module

public import TruthMines.Results.SpherePackingArc.Spectrum
public import TruthMines.Results.SpherePackingArc.Window

/-!
# From a cancellation failure to an enlarged positive-measure gap

All the measures below are constructed in the proof. The external
one-sided gap theorem is only used in the accompanying application.
-/

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace SpherePackingArc

/-- Existence of a pair admissible in Peng–Wu Proposition 1. We use
`IsLUB` for the real normalization and integer powers in even dimension. -/
def attainable (m : ℕ) (q : ℝ) : Prop :=
  ∃ μ ν : Measure ℝ,
    μ ≠ 0 ∧ μ (Iio q) = 0 ∧ ν (Iio 0) = 0 ∧
    (∀ t : ℝ, 0 < t → Integrable (lap m t) μ ∧ Integrable (lap m t) ν) ∧
    (∀ t : ℝ, 0 < t → (∫ x, lap m t x ∂ν) = t⁻¹ ^ m * (1 + ∫ x, lap m t⁻¹ x ∂μ)) ∧
    IsLUB ((fun t : ℝ => t^m * ∫ x, lap m t x ∂μ) '' Ioi 0) 1

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A large finite control factor forces an admissible pair with enlarged
gap. The weights and both positive measures are outputs of the construction. -/
theorem large_control_gap (X : ι → E) {m : ℕ} (hm : 0 < m)
    (hd : Module.finrank ℝ E = 2*m) {q D : ℝ} (hq : 0 < q) (hD : 1 ≤ D)
    (hsep : ∀ i j, i ≠ j → m * q ≤ π * ‖X i - X j‖ ^ 2)
    (h : D^m < control X m) : attainable m (D*q) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨Y,u,hu,hu1,hsep',hlub⟩ := normalized_family X hm hq hD hsep h
  obtain ⟨μ,hμ,iμ,eμ⟩ := primal_measure hm Y hu hsep'
  obtain ⟨ν,hν,iν,eν⟩ := dual_measure hm hd Y u
  have norm : IsLUB ((fun t : ℝ => t^m * ∫ x, lap m t x ∂μ) '' Ioi 0) 1 := by
    simp_rw [eμ]
    exact hlub
  refine ⟨μ,ν,?_,hμ,hν,fun t ht => ⟨iμ t,iν t ht⟩,?_,norm⟩
  · intro hz
    have h10 : (1:ℝ) ≤ 0 := by
      apply norm.2
      rintro _ ⟨t,_,rfl⟩
      simp [hz]
    exact one_ne_zero (le_antisymm h10 zero_le_one)
  · intro t ht
    rw [eν t ht, eμ, split_energy, hu1]

/-- On an arbitrary separated configuration, either the off-diagonal
cancellation is exponential throughout the fixed window, or the one-sided
gap increases by a fixed factor greater than one. -/
theorem arc_or_larger_gap (X : ι → E) {m : ℕ} (hm : 0 < m)
    (hd : Module.finrank ℝ E = 2*m) {q : ℝ} (hq : 0 < q)
    (hsep : ∀ i j, i ≠ j → m * q ≤ π * ‖X i - X j‖ ^ 2) :
    (∀ z ∈ window, z.re ^ m * ‖theta X z - (Fintype.card ι : ℂ)‖ ≤
        3 * Fintype.card ι * Real.exp (-(m : ℝ) * (saving/2))) ∨
      attainable m (Real.exp (saving/2) * q) := by
  rcases le_or_gt (control X m) (Real.exp (saving/2) ^ m) with h|h
  · left
    intro z hz
    refine (off_diagonal_window X hd hz).trans ?_
    calc
      _ ≤ 3 * Real.exp (saving/2) ^ m * Fintype.card ι * Real.exp (-(m : ℝ) * saving) := by
        gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul, mul_right_comm (3:ℝ) _ (Fintype.card ι : ℝ), mul_assoc,
          ← Real.exp_add]
        ring_nf
  · right
    exact large_control_gap X hm hd hq (Real.one_le_exp (half_pos saving_pos).le) hsep h

end SpherePackingArc

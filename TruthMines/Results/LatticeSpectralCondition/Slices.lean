module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TruthMines.Results.LatticeSpectralCondition.Sublattice
public import TruthMines.Results.LatticeSpectralCondition.Statement.Defs
public import TruthMines.Results.LatticeSpectralCondition.Iteration

/-!
# The support bound from two Fourier–Hausdorff representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

/-- Positive measure representing the given nonnegative-time correlations for
all (signed) spatial displacements. -/
def Represents (G : ℕ → (Fin 3 → ℤ) → ℂ) (ν : Measure SpectralBox)
    [IsFiniteMeasure ν] : Prop := ∀ n a, (∫ p, kernel n a p ∂ν) = G n a


variable {G : ℤ × (Fin 3 → ℤ) → ℂ}
variable {ν δ : Measure SpectralBox} [IsFiniteMeasure ν] [IsFiniteMeasure δ]
variable {i : Fin 3}

/-- For a point insertion, the positive measure on the second slice itself
represents the mixed functional on that slice. -/
theorem pair_of_measures
    (ht : Represents (fun n a => G (n,a)) ν)
    (hd : Represents (fun n a => G (tilt i n a)) δ) :
    SlicePair i ν.support δ.support := by
  have hn := (Measure.isClosed_support (μ := ν)).isCompact
  have he := (Measure.isClosed_support (μ := δ)).isCompact
  refine ⟨hn, he, ?_, ?_⟩
  · have h : SameMoments ν (integralFunctional δ) (mask i) (step i) lambda (phase i) := by
      suffices SameMoments ν (integralFunctional δ) (mask i) (step i)
          (lambda^1) (phase i^1) by simpa using this
      apply sameMoments_of_steps
      intro n j a
      rw [integralFunctional_apply, integralFunctional_apply, ht, hd,
        one_mul, one_mul]
      exact (congrArg G (tilt_forward i n j a)).symm
    exact fun _ hp _ => h.compare he (integral_controlled δ) hp
  · have h : SameMoments δ (integralFunctional ν) (mask i) (step i)
        (lambda^2) (phase i^2) := by
      apply sameMoments_of_steps
      intro n j a
      rw [integralFunctional_apply, integralFunctional_apply, hd, ht]
      exact congrArg G (tilt_backward i n j a)
    exact fun _ hp _ => h.compare hn (integral_controlled ν) hp

/-- The ordinary joint measure is fixed by the original kernel. -/
theorem Represents.unique {F : ℕ → (Fin 3 → ℤ) → ℂ}
    (h : Represents F ν) (h' : Represents F δ) : ν = δ :=
  measure_eq_of_joint_moments (fun n a => (h n a).trans (h' n a).symm)

/-- Simultaneous, quantitative support control in any set of the three
spatial directions for which the two-point function admits diagonal time.
An unused direction needs no diagonal hypothesis. -/
theorem support_of_measures (A : Finset (Fin 3))
    (ht : Represents (fun n a => G (n,a)) ν)
    (hd : ∀ i ∈ A, ∃ δ : FiniteMeasure SpectralBox,
      Represents (fun n a => G (tilt i n a)) (δ : Measure _))
    {p : SpectralBox} (hp : p ∈ ν.support) (h0 : 0 < p.1.val) :
    (∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤
      (1 + latticeEnergySq p.1.val / 8)^A.card * latticeEnergySq p.1.val := by
  have ha (i : Fin 3) (hi : i ∈ A) : ∃ D, SlicePair i ν.support D := by
    obtain ⟨δ, hδ⟩ := hd i hi
    exact ⟨_, pair_of_measures ht hδ⟩
  simpa using lattice_mass_shell A ha (m := 0)
    (fun x _ hx => by simpa using energy_nonneg hx) hp h0

end TruthMines.LatticeSpectralCondition

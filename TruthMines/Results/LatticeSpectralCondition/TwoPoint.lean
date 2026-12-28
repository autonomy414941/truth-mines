module

public import TruthMines.Results.LatticeSpectralCondition.Reconstruction
public import TruthMines.Results.LatticeSpectralCondition.Statement.Defs

/-!
# The fixed-spacing spectral condition for two-point functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open MeasureTheory Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open scoped ComplexOrder

theorem Reflected.measure {f : ℕ → (Fin 3 → ℤ) → ℂ} (h : Reflected f) :
    ∃! μ : FiniteMeasure SpectralBox, Represents f (μ : Measure _) := by
  have hK : Kernel.Positive (fun (_ _ : Unit) => f) :=
    ⟨h.site.submatrix Prod.snd, h.shifted.submatrix Prod.snd, fun _ => h.bounded⟩
  refine ⟨hK.spectrumOf (), hK.represents (), fun ν hν => ?_⟩
  exact Subtype.ext ((hK.represents ()).unique hν).symm

/-- Fixed-spacing form of the lattice energy question in Sokal (1982), §5(2).
There is no pointwise sign, discrete rotation symmetry, or scaling-limit
hypothesis on the correlations. The momentum norm is Euclidean to leading
order. This is not a positive mass assertion at zero momentum. -/
theorem two_point_spectral_condition (G : ℤ × (Fin 3 → ℤ) → ℂ) (A : Finset (Fin 3))
    (ht : Reflected (fun n a => G (n,a)))
    (hd : ∀ i ∈ A, Reflected (fun n a => G (tilt i n a))) :
    ∃ ν : FiniteMeasure SpectralBox,
      Represents (fun n a => G (n,a)) (ν : Measure _) ∧
      (∀ μ : FiniteMeasure SpectralBox,
        Represents (fun n a => G (n,a)) (μ : Measure _) → μ = ν) ∧
      ∀ p ∈ (ν : Measure SpectralBox).support,
        (∀ i ∈ A, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
        (0 < p.1.val → (∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤
          (1 + latticeEnergySq p.1.val / 8)^A.card * latticeEnergySq p.1.val) := by
  obtain ⟨ν, hν, hu⟩ := ht.measure
  refine ⟨ν, hν, hu, fun p hp => ⟨fun i hi => ?_, ?_⟩⟩
  · obtain ⟨δ, hδ, _⟩ := (hd i hi).measure
    exact (pair_of_measures (G := G) hν hδ).component hp
  · exact support_of_measures (G := G) A hν (fun i hi => (hd i hi).measure.exists) hp

end TruthMines.LatticeSpectralCondition

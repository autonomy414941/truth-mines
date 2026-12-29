module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeMeasure
public import TruthMines.Results.LatticeSpectralCondition.Statement.Defs
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Periodic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical

/-!
# Statements for Fixed-Spacing Lattice Spectral Condition

Declares the 6 headline claims extracted verbatim from `Dimensions`, `Observables`, `Scaling`,
and `Wilson.Dispersion`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LatticeSpectralCondition

open MeasureTheory Set Filter
open scoped Topology ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open TruthMines.LatticeSpectralCondition
open TruthMines.LatticeSpectralCondition.Wilson

/-- In particular, this gives the two-spatial-dimensional case of the
lattice energy question in the three-dimensional setting of Sokal (1982).
The representing measure and every reflection test use the original
dimension. No reflection condition in a padded direction is needed. -/
def Claim.spectral_condition_le_three : Prop :=
  ∀ {d : ℕ}, d ≤ 3 → ∀ (G : ℤ × (Fin d → ℤ) → ℂ),
    Reflected (fun n a => G (n,a)) →
    (∀ i : Fin d, Reflected (fun n a => G (tilt i n a))) →
    ∃ ν : FiniteMeasure (Box d),
      (∀ n a, (∫ p, mode n a p ∂(ν : Measure (Box d))) = G (n,a)) ∧
      ∀ p ∈ (ν : Measure (Box d)).support,
        (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
        (0 < p.1.val → (∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2) ≤
          (1 + latticeEnergySq p.1.val / 8)^d * latticeEnergySq p.1.val)

/-- Fixed-lattice energy-momentum constraint, simultaneous for a family of
local observables. The sector may have any nonnegative lower energy m in
the variable 2 sinh(E/2), in particular zero. -/
def Claim.spectral_condition : Prop :=
  ∀ {α : Type*} {G : TruthMines.LatticeSpectralCondition.Field α} (R : Reflection G ordinary) (A : Finset (Fin 3)),
    (∀ i ∈ A, Nonempty (Reflection G (diagonal i))) →
    ∀ {m : ℝ}, (∀ p ∈ R.rp.jointSupport, 0 < p.1.val → m^2 ≤ latticeEnergySq p.1.val) →
    ∀ {p : SpectralBox}, p ∈ R.rp.jointSupport →
    (∀ i ∈ A, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → m^2 + ∑ i ∈ A, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^A.card * latticeEnergySq p.1.val)

/-- Along any sequence of lattice spacings shrinking to zero, convergent
physical energy, mass and momentum parameters satisfy the continuum
dispersion inequality m² + |k|² ≤ E². -/
def Claim.scaling_bound : Prop :=
  ∀ {a : ℕ → ℝ} {d : ℕ} {E m : ℕ → ℝ} {k : Fin d → ℕ → ℝ}
    {energy mass : ℝ} {momentum : Fin d → ℝ},
    Tendsto a atTop (𝓝 0) → (∀ j, 0 < a j) →
    Tendsto E atTop (𝓝 energy) → Tendsto m atTop (𝓝 mass) →
    (∀ i, Tendsto (k i) atTop (𝓝 (momentum i))) →
    (∀ j, (a j * m j)^2 + ∑ i, ‖1 - Complex.exp ((a j * k i j : ℝ) * Complex.I)‖ ^ 2 ≤
      (1 + latticeEnergySq (Real.exp (-(a j * E j))) / 8)^d *
        latticeEnergySq (Real.exp (-(a j * E j)))) →
    mass^2 + ∑ i, momentum i ^ 2 ≤ energy^2

/-- From any sequence of reflected lattice two-point kernels in at most
three spatial dimensions, there exist representing measures such that
every convergent scaling of support points satisfies |k| ≤ E. -/
def Claim.scaled_two_point_spectral_condition : Prop :=
  ∀ {d : ℕ}, d ≤ 3 → ∀ (G : ℕ → ℤ × (Fin d → ℤ) → ℂ),
    (∀ j, Reflected (fun n a => G j (n,a))) →
    (∀ j (i : Fin d), Reflected (fun n a => G j (tilt i n a))) →
    ∃ ν : ℕ → FiniteMeasure (Box d),
      (∀ j n a, (∫ p, mode n a p ∂(ν j : Measure (Box d))) = G j (n,a)) ∧
      ∀ (a E : ℕ → ℝ) (k : Fin d → ℕ → ℝ) (p : ℕ → Box d)
        (energy : ℝ) (momentum : Fin d → ℝ),
        Tendsto a atTop (𝓝 0) → (∀ j, 0 < a j) →
        Tendsto E atTop (𝓝 energy) → (∀ i, Tendsto (k i) atTop (𝓝 (momentum i))) →
        (∀ j, p j ∈ (ν j : Measure (Box d)).support) →
        (∀ j, (p j).1.val = Real.exp (-(a j * E j))) →
        (∀ j i, ((p j).2 i : ℂ) = Complex.exp ((a j * k i j : ℝ) * Complex.I)) →
        Real.sqrt (∑ i, momentum i ^ 2) ≤ energy

/-- At any coupling with diagonal RP, an upper bound on the temporal
transfer spectrum off vacuum gives a dispersion bound on the full
physical space off vacuum. Spatial momenta are unrestricted in the input. -/
def Claim.wilson_physical_dispersion : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ) (_ : 0 ≤ β)
    (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
      ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert)),
    Φ lambda = (measureStep hμ).forward.transfer →
    (∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap) →
    (∀ i, DiagonalRP i (μ : Measure (InfiniteGaugeConfig N))) →
    ∀ {r : ℝ}, 0 < r → r ≤ 1 → TransferBound hμ r →
    ∀ {v : (measureData hμ).space.PhysicalHilbert},
    inner ℂ (localQ hμ (vacuumObservable (SUN N))) v = 0 →
    ∀ {p : SpectralBox}, p ∈ (vectorMeasure Φ v).support →
    (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → latticeEnergySq r + ∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^3 * latticeEnergySq p.1.val)

/-- The actual infinite-volume Wilson law at positive strong coupling.
This uses the joint calculus of the original transfer and spatial
translations. The conclusion holds for every vector orthogonal to the
vacuum and at every point of its joint spectral support. -/
def Claim.wilson_strong_coupling_dispersion : Prop :=
  ∀ {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
    (hμ : IsEvenTimePeriodicLimit N β μ)
    (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
      ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert)),
    Φ lambda = (measureStep hμ).forward.transfer →
    (∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap) →
    0 < β → 18 * Real.tanh β < 1 →
    ∀ {v : (measureData hμ).space.PhysicalHilbert},
    inner ℂ (localQ hμ (vacuumObservable (SUN N))) v = 0 →
    ∀ {p : SpectralBox}, p ∈ (vectorMeasure Φ v).support →
    (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → latticeEnergySq (18 * Real.tanh β) + ∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^3 * latticeEnergySq p.1.val)

end TruthMines.Results.LatticeSpectralCondition

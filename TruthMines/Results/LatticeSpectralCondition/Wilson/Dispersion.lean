module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Floor
public import TruthMines.Results.LatticeSpectralCondition.Wilson.Carrier

/-!
# An interacting four-dimensional instance of the lattice spectral condition
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology ComplexOrder
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpacetimeSpectrum

variable {N : ℕ} {β : ℝ} {μ : ProbabilityMeasure (InfiniteGaugeConfig N)}
variable (hμ : IsEvenTimePeriodicLimit N β μ) (hβ : 0 ≤ β)

variable (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
    ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert))
    (ht : Φ lambda = (measureStep hμ).forward.transfer)
    (hs : ∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap)

include ht hs hβ in
/-- At any coupling with diagonal RP, an upper bound on the temporal
transfer spectrum off vacuum gives a dispersion bound on the full
physical space off vacuum. Spatial momenta are unrestricted in the input. -/
theorem physical_dispersion (hd : ∀ i, DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hb : TransferBound hμ r)
    {v : (measureData hμ).space.PhysicalHilbert}
    (hv : inner ℂ (localQ hμ (vacuumObservable (SUN N))) v = 0)
    {p : SpectralBox} (hp : p ∈ (vectorMeasure Φ v).support) :
    (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → latticeEnergySq r + ∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^3 * latticeEnergySq p.1.val) :=
  axial_dispersion hμ hβ hd hr hr1 hb (physical_support hμ hβ Φ ht hs hv hp)

include ht hs in
/-- The actual infinite-volume Wilson law at positive strong coupling.
This uses the joint calculus of the original transfer and spatial
translations. The conclusion holds for every vector orthogonal to the
vacuum and at every point of its joint spectral support. -/
theorem strong_coupling_dispersion (hpos : 0 < β) (hsmall : 18 * Real.tanh β < 1)
    {v : (measureData hμ).space.PhysicalHilbert}
    (hv : inner ℂ (localQ hμ (vacuumObservable (SUN N))) v = 0)
    {p : SpectralBox} (hp : p ∈ (vectorMeasure Φ v).support) :
    (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → latticeEnergySq (18 * Real.tanh β) + ∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^3 * latticeEnergySq p.1.val) := by
  have hr : 0 < 18 * Real.tanh β := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_pos (by norm_num) (div_pos (Real.sinh_pos_iff.mpr hpos) (Real.cosh_pos β))
  exact physical_dispersion hμ hpos.le Φ ht hs (strong_diagonal hμ hpos.le hsmall) hr
    hsmall.le (wilson_strong_coupling_vacuum_spectrum hpos.le hsmall hμ) hv hp

end TruthMines.LatticeSpectralCondition.Wilson

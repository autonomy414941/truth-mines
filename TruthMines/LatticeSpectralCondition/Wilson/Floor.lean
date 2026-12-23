module

public import TruthMines.LatticeSpectralCondition.Wilson.Axial
public import TruthMines.LatticeSpectralCondition.Wilson.Diagonal
public import TruthMines.LatticeSpectralCondition.Observables

/-!
# A vacuum-complement spectral bound supplies the common intercept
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

theorem axial_moment (x : Axial N) (n : ℕ) :
    ((∫ p, p.1.val ^ n ∂((axialReflection hμ hβ).rp.spectrumOf x : Measure SpectralBox) : ℝ) :
      ℂ) = connectedCorrelation μ n (centeredObservable μ x) (centeredObservable μ x) := by
  have he := (axialReflection hμ hβ).rp.represents x n 0
  rw [axial_correlation, kernel, character_zero, mul_one] at he
  simp only [ContinuousMap.pow_apply, lambda, ContinuousMap.coe_mk, ← Complex.ofReal_pow,
    spatialOffset_zero, latticeTranslate_zero] at he
  simp only [connectedCorrelation, centeredObservable, center_zero, mul_zero, sub_zero]
  exact Eq.trans (Eq.symm (integral_ofReal (f := fun p : SpectralBox => p.1.val ^ n))) he

variable {r : ℝ}

/-- A purely temporal hypothesis. It places no a priori constraint on the
spatial translation generators or their joint spectrum. -/
def TransferBound (r : ℝ) : Prop :=
  spectrum ℝ (vacuumRestriction (measureStep hμ).forward.transfer
    (localQ hμ (vacuumObservable (SUN N)))) ⊆ Set.Icc 0 r

theorem axial_bound (hr : 0 < r) (hb : TransferBound hμ r) :
    (axialReflection hμ hβ).rp.jointSupport ⊆ {p | p.1.val ≤ r} := by
  refine closure_minimal (Set.iUnion_subset fun x p hp => ?_)
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
  obtain ⟨C,hC⟩ := (wilson_spectral_gap_iff_connected_decay_of_denseRange hμ hβ
    id (denseRange_localQ hμ) hr).mp hb (centeredObservable μ x)
  refine support_of_moments (f := fun y : SpectralBox => y.1.val) (C := C) hp
    (continuous_subtype_val.comp continuous_fst) (fun y => y.1.property.1) hr (fun n => ?_)
  have he := Complex.re_le_norm (connectedCorrelation μ n
    (centeredObservable μ x) (centeredObservable μ x))
  have ha := congrArg Complex.re (axial_moment hμ hβ x n)
  rw [Complex.ofReal_re] at ha
  exact ha.le.trans (he.trans (hC n))

theorem axial_dispersion (hd : ∀ i, DiagonalRP i (μ : Measure (InfiniteGaugeConfig N)))
    (hr : 0 < r) (hr1 : r ≤ 1) (hb : TransferBound hμ r)
    {p : SpectralBox} (hp : p ∈ (axialReflection hμ hβ).rp.jointSupport) :
    (∀ i, p.1.val * ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤ (1 - p.1.val)^2) ∧
    (0 < p.1.val → latticeEnergySq r + ∑ i, ‖1 - (p.2 i : ℂ)‖ ^ 2 ≤
        (1 + latticeEnergySq p.1.val / 8)^3 * latticeEnergySq p.1.val) := by
  have h := (axialReflection hμ hβ).spectral_condition Finset.univ
    (fun i _ => ⟨diagonalReflection hμ (hd i)⟩)
    (m := Real.sqrt (latticeEnergySq r)) (fun x hx h0 => by
      rw [Real.sq_sqrt (energy_nonneg hr)]
      exact energy_antitone h0 (axial_bound hμ hβ hr hb hx) hr1) hp
  simpa [Real.sq_sqrt (energy_nonneg hr)] using h

end TruthMines.LatticeSpectralCondition.Wilson

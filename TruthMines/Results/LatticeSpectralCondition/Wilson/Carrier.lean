module

public import TruthMines.Results.LatticeSpectralCondition.Wilson.Axial
public import TruthMines.Results.LatticeSpectralCondition.PhysicalSupport
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.SpacetimeCoefficients

/-!
# The connected joint support contains every vacuum-orthogonal physical vector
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

abbrev FiniteFuture (N : ℕ) := {F : futureObservables (SUN N) // IsFiniteRange F}

def asAxial (F : FiniteFuture N) : Axial N :=
  ⟨⟨F.val.val, F.val.property.1, by
    obtain ⟨S, _, h⟩ := F.property
    exact ⟨S, h⟩⟩, by
    obtain ⟨S, hS, h⟩ := F.property
    intro u v huv
    exact h fun e he => huv e (hS e (Finset.mem_coe.mp he))⟩

private theorem projected_aux {E H : Type*} [AddCommGroup E] [Module ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (Q : E →ₗ[ℂ] H)
    (F Ω G : E) (m : ℂ) (hm : inner ℂ (Q Ω) (Q F) = m) (he : G = F - m • Ω) :
    Q F - inner ℂ (Q Ω) (Q F) • Q Ω = Q G := by
  rw [he, map_sub, map_smul, hm]

theorem projected (F : FiniteFuture N) :
    localQ hμ F.val - inner ℂ (localQ hμ (vacuumObservable (SUN N))) (localQ hμ F.val) •
        localQ hμ (vacuumObservable (SUN N)) = localQ hμ (centeredObservable μ (asAxial F)) := by
  have hh : inner ℂ (localQ hμ (vacuumObservable (SUN N))) (localQ hμ F.val) =
      mean μ (asAxial F).val := by
    rw [localQ_inner]
    change (∫ u, star (1 : ℂ) * F.val.val u ∂(μ : Measure _)) = ∫ u, F.val.val u ∂(μ : Measure _)
    simp
  have he : centeredObservable μ (asAxial F) =
      F.val - mean μ (asAxial F).val • vacuumObservable (SUN N) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro u
    change F.val.val u - mean μ (asAxial F).val = F.val.val u - mean μ (asAxial F).val * 1
    rw [mul_one]
  exact projected_aux (localQ hμ) F.val (vacuumObservable (SUN N))
    (centeredObservable μ (asAxial F)) _ hh he

variable (Φ : C(SpectralBox, ℂ) →⋆ₐ[ℂ]
    ((measureData hμ).space.PhysicalHilbert →L[ℂ] (measureData hμ).space.PhysicalHilbert))
    (ht : Φ lambda = (measureStep hμ).forward.transfer)
    (hs : ∀ a, Φ (character a) = (spatialUnitary hμ a).toContinuousLinearEquiv.toContinuousLinearMap)

include ht hs in
theorem same_law (x : Axial N) :
    vectorMeasure Φ (localQ hμ (centeredObservable μ x)) =
      ((axialReflection hμ hβ).rp.spectrumOf x : Measure SpectralBox) := by
  refine measure_eq_of_joint_moments fun n a => ?_
  have h1 := vectorMeasure_wilson_moments hμ Φ ht hs (centeredObservable μ x) n a
  have h2 := (axialReflection hμ hβ).rp.represents x n a
  exact h1.trans (h2.trans (axial_correlation hμ hβ x x n a)).symm

include ht hs in
theorem physical_support {v : (measureData hμ).space.PhysicalHilbert}
    (hv : inner ℂ (localQ hμ (vacuumObservable (SUN N))) v = 0) :
    (vectorMeasure Φ v).support ⊆ (axialReflection hμ hβ).rp.jointSupport := by
  refine support_of_projected_dense Φ _ (denseRange_localQ_isFiniteRange hμ)
    (axialReflection hμ hβ).rp.compact_joint.isClosed ?_ hv
  intro F
  rw [projected hμ F, same_law hμ hβ Φ ht hs (asAxial F)]
  exact (axialReflection hμ hβ).rp.support_subset (asAxial F)

end TruthMines.LatticeSpectralCondition.Wilson

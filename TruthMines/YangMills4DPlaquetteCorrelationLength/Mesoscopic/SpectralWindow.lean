module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.GammaLaw
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TimeWindow
public import TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic.TransferMeasure

/-!
# A scaling limit of the Wilson plaquette spectrum

The weak limit is for finite measures with their absolute normalization.
The weight at one unit of rescaled Euclidean time suppresses large
energies. The interval counts below use the original spectral measure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ} {β : ℕ → ℝ} {r : ℕ → ℕ}
    {μ : ℕ → ProbabilityMeasure (InfiniteGaugeConfig N)}

/-- The family uses the same fixed-spacing infinite-volume measure
at every time argument for a given k. -/
def timeLaw (r : ℕ → ℕ) (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hβ : ∀ k, 0 ≤ β k)
    (k : ℕ) : FiniteMeasure unitInterval :=
  rescaled (r k) (plaquetteMeasure (hμ k) (hβ k))

theorem timeLaw_moment (hN : 2 ≤ N) (h : Scale β r)
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hβ : ∀ k, 0 ≤ β k) (n : ℕ) :
    Tendsto (fun k => moment n (timeLaw r hμ hβ k)) atTop (𝓝 (moment n (profile N))) := by
  rw [profile_moment]
  have ht := axial_limit hN (h.mul (n + 1) (Nat.succ_pos n))
    (fun k => of_evenTimePeriodicLimit (hμ k))
  refine (ht.mul_const ((1 / ((n : ℝ) + 1)) ^ 8)).congr fun k => ?_
  rw [timeLaw, rescaled_moment, plaquette_moment]
  push_cast
  field_simp

/-- Weak convergence of the delayed transfer spectra of the pure Wilson
plaquette to the pushforward of A_N Gamma(8,1). -/
theorem transfer_limit (hN : 2 ≤ N) (h : Scale β r)
    (hμ : ∀ k, IsEvenTimePeriodicLimit N (β k) (μ k)) (hβ : ∀ k, 0 ≤ β k) :
    Tendsto (timeLaw r hμ hβ) atTop (𝓝 (profile N)) :=
  weak_of_moments (timeLaw_moment hN h hμ hβ)

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

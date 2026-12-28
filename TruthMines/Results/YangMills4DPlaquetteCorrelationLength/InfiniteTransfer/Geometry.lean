module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical

/-!
# Geometric time reflection and translations on the actual infinite Wilson lattice

The old finite-periodic symmetries commute exactly with periodic lifting. Temporal
links are based one unit earlier after site reflection and are inverted.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

variable {N : ℕ}

theorem gauge_lift {L : Fin 4 → ℕ} (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    gaugeTransformZ4 (g ∘ periodicLiftSite L) (periodicLiftConfig U) = periodicLiftConfig (gaugeTransform g U) := by
  funext e
  simp [gaugeTransformZ4, periodicLiftConfig, gaugeTransform, periodicLiftSite_shiftSiteZ4]

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

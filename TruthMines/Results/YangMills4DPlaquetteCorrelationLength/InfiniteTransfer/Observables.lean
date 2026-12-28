module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionGeometry
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Geometry
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Physical
public import TruthMines.Core.MeasureTheory.GaugeTheory.FutureObservables

/-!
# Gauge-invariant positive-time Wilson observables

Every finite temporal window is allowed, without fixing a family of channels or a spatial
box. Forward time translation preserves this space on ℤ⁴. It need not do so on a torus.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory
variable {N : ℕ}

/-- If the positive window starts at time one, its restriction satisfies the actual
finite link-reflection support hypothesis (including the temporal boundary convention). -/
theorem link_support_lift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M b : ℕ}
    (heven : L 0 = 2*M) (hbM : b < M) {F : InfiniteGaugeConfig N → ℂ}
    (hF : DependsOnWindow 1 b F) (u v : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsLinkPosHalf M e → u e = v e) :
    F (periodicLiftConfig u) = F (periodicLiftConfig v) := by
  apply hF
  intro e h0 hb
  apply h
  have hval := period_time_val (l := L 0) (by omega : 0 ≤ e.1 0) (by omega : e.1 0 < (L 0 : ℤ))
  let v := (e.1 0 : ZMod (L 0)).val
  change (if e.2 = 0 then (1 ≤ v ∧ v < M) else (1 ≤ v ∧ v ≤ M))
  change (v : ℤ) = e.1 0 at hval
  split <;> constructor <;> omega

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

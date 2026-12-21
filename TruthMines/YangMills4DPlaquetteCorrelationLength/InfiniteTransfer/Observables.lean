module

public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionGeometry
public import TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.Geometry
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

/-- Integer representatives in a positive time window do not wrap around a larger torus. -/
theorem period_time_val {l : ℕ} [NeZero l] {t : ℤ} (ht : 0 ≤ t) (hl : t < l) :
    ((t : ZMod l).val : ℤ) = t := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt ht hl]

/-- Pullback of an infinite-time-window observable to a sufficiently large even torus
has exactly the existing site-reflection support hypothesis. -/
theorem site_support_lift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] {M b : ℕ}
    (heven : L 0 = 2*M) (hbM : b < M) {F : InfiniteGaugeConfig N → ℂ}
    (hF : DependsOnWindow 0 b F) (u v : GaugeConfig N L)
    (h : ∀ e : Link4D L, IsClosedPosHalfLink M e → u e = v e) :
    F (periodicLiftConfig u) = F (periodicLiftConfig v) := by
  apply hF
  intro e h0 hb
  apply h
  have hval := period_time_val (l := L 0) h0 (by omega : e.1 0 < (L 0 : ℤ))
  change (if e.2 = 0 then ((e.1 0 : ZMod (L 0)).val < M)
    else ((e.1 0 : ZMod (L 0)).val ≤ M))
  split <;> omega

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

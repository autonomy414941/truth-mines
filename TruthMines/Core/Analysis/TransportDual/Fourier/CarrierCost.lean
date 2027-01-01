module

public import TruthMines.Core.Analysis.TransportDual.Fourier.Obstruction
public import TruthMines.Core.Analysis.TransportDual.BoundedSupport
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Coupling costs of laws with separated carriers

The actual almost-everywhere distance lower bound and positive moment
cost for any coupling of a placed pair.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport
open scoped ENNReal RealInnerProductSpace

namespace TruthMines.Core.Analysis.FourierTransport

namespace Sharp

variable {d : ℕ} {h : ℝ} {U : Pair d}
  {η : Measure (Space d × Space d)}

lemma Placed.ae (hu : Placed U h) (hl : η.fst = U.l.μ) (hr : η.snd = U.r.μ) :
    ∀ᵐ z ∂η, h ≤ dist z.1 z.2 ∧ dist z.1 z.2 ≤ 2 := by
  have ha : ∀ᵐ x ∂η.fst, x ∈ U.l.region := hl.symm ▸ U.l.full
  have hb : ∀ᵐ y ∂η.snd, y ∈ U.r.region := hr.symm ▸ U.r.full
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable ha,
    ae_of_ae_map measurable_snd.aemeasurable hb] with z hx hy
  exact ⟨hu.apart _ hx _ hy, (dist_le_norm_add_norm ..).trans
    ((add_le_add (hu.left _ hx) (hu.right _ hy)).trans_eq (by norm_num))⟩

lemma Placed.inside (hu : Placed U h) :
    Inside U.l.μ 1 ∧ Inside U.r.μ 1 :=
  ⟨U.l.full.mono hu.left,U.r.full.mono hu.right⟩

lemma Placed.cost [IsProbabilityMeasure η] {t : ℝ} (hu : Placed U h) (hh : 0 ≤ h)
    (hl : η.fst = U.l.μ) (hr : η.snd = U.r.μ) (ht : 0 < t) :
    Integrable (fun z => dist z.1 z.2 ^ t) η ∧ h^t ≤ ∫ z, dist z.1 z.2 ^ t ∂η := by
  have hi := hu.inside.1.cost_integrable hu.inside.2 ht.le hl hr
  refine ⟨hi,le_trans (le_of_eq ?_) (integral_mono_ae (integrable_const (h^t)) hi ?_)⟩
  · simp
  filter_upwards [hu.ae hl hr] with z hz using Real.rpow_le_rpow hh hz.1 ht.le

end Sharp

end TruthMines.Core.Analysis.FourierTransport

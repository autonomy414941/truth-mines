module

public import TruthMines.Results.WeakNullPatchEnergy.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Compact integrations on the angular cuts and in the null variables -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

section products
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  {X : Set E} {Y : Set F} {f : E → F → ℝ}

lemma fixed_left (hf : ContinuousOn (uncurry f) (X ×ˢ Y)) {x : E} (hx : x ∈ X) :
    ContinuousOn (f x) Y :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx, hy⟩)

lemma fixed_right (hf : ContinuousOn (uncurry f) (X ×ˢ Y)) {y : F} (hy : y ∈ Y) :
    ContinuousOn (fun x => f x y) X :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, hy⟩)

lemma compact_mean [FirstCountableTopology E] [T2Space F]
    [MeasureSpace F] [OpensMeasurableSpace F] [IsFiniteMeasureOnCompacts (volume : Measure F)]
    (hX : IsCompact X) (hY : IsCompact Y) (hf : ContinuousOn (uncurry f) (X ×ˢ Y)) :
    ContinuousOn (fun x => ∫ y in Y, f x y) X := by
  obtain ⟨M,hM⟩ := (hX.prod hY).exists_bound_of_continuousOn hf
  refine continuousOn_of_dominated (bound := fun _ => M)
    (fun _ hx => (fixed_left hf hx).aestronglyMeasurable hY.measurableSet)
    ?_ (integrableOn_const hY.measure_lt_top.ne) ?_
  · intro x hx
    filter_upwards [ae_restrict_mem hY.measurableSet] with y hy using hM (x,y) ⟨hx,hy⟩
  filter_upwards [ae_restrict_mem hY.measurableSet] with y hy using fixed_right hf hy

lemma compact_fubini [T2Space E] [T2Space F] [MeasureSpace E] [MeasureSpace F]
    [OpensMeasurableSpace E] [OpensMeasurableSpace F] [SecondCountableTopology E]
    [SecondCountableTopology F] [IsLocallyFiniteMeasure (volume : Measure E)]
    [IsLocallyFiniteMeasure (volume : Measure F)]
    (hX : IsCompact X) (hY : IsCompact Y) (hf : ContinuousOn (uncurry f) (X ×ˢ Y)) :
    (∫ z in X ×ˢ Y, f z.1 z.2) = ∫ x in X, ∫ y in Y, f x y :=
  setIntegral_prod (uncurry f) (hf.integrableOn_compact (hX.prod hY))

lemma compact_swap [T2Space E] [T2Space F] [MeasureSpace E] [MeasureSpace F]
    [OpensMeasurableSpace E] [OpensMeasurableSpace F] [SecondCountableTopology E]
    [SecondCountableTopology F] [IsLocallyFiniteMeasure (volume : Measure E)]
    [IsLocallyFiniteMeasure (volume : Measure F)]
    (hX : IsCompact X) (hY : IsCompact Y) (hf : ContinuousOn (uncurry f) (X ×ˢ Y)) :
    (∫ x in X, ∫ y in Y, f x y) = ∫ y in Y, ∫ x in X, f x y := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.integrableOn_compact (hX.prod hY)
end products

def cut (r : ℝ) : Set (ℝ × Plane) := Ico (-r) 0 ×ˢ disc r
def tile (r : ℝ) := disc r ×ˢ seg r
def band (r a b : ℝ) := Icc a b ×ˢ disc r

lemma tile_compact (r : ℝ) : IsCompact (tile r) :=
  (disc_compact _).prod (seg_compact _)
lemma band_compact (r a b : ℝ) : IsCompact (band r a b) :=
  isCompact_Icc.prod (disc_compact r)
lemma cut_meas (r : ℝ) : MeasurableSet (cut r) :=
  measurableSet_Ico.prod (disc_compact r).measurableSet
lemma cut_finite (r : ℝ) : volume (cut r) < ⊤ :=
  (measure_mono (Set.prod_mono Ico_subset_Icc_self Subset.rfl)).trans_lt
    (band_compact r (-r) 0).measure_lt_top
lemma cut_mono {r s : ℝ} (h : r ≤ s) : cut r ⊆ cut s :=
  Set.prod_mono (Ico_subset_Ico (neg_le_neg h) le_rfl) (disc_mono h)
lemma band_cut {r a b : ℝ} (ha : -r ≤ a) (hb : b < 0) :
    band r a b ⊆ cut r :=
  fun _ h => ⟨⟨ha.trans h.1.1, h.1.2.trans_lt hb⟩, h.2⟩

lemma cut_slab {r u : ℝ} (hr : r ≤ 1) {z : ℝ × Plane} (hz : z ∈ cut r) (hu : u ∈ seg r) :
    (z.1,z.2,u) ∈ slab := box_slab hr ⟨hz.1,hz.2,hu⟩

lemma central {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {z : ℝ × Plane} (hz : z ∈ cut r) :
    (z.1,z.2,0) ∈ slab := cut_slab hr.2 hz ⟨neg_nonpos.mpr hr.1.le,hr.1.le⟩

lemma along_u (v : ℝ) (x : Plane) (u : ℝ) :
    HasDerivAt (fun s : ℝ => (v,x,s)) U u :=
  (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))

lemma along_v (x : Plane) (u v : ℝ) :
    HasDerivAt (fun s : ℝ => (s,x,u)) (1,0,0) v :=
  (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)

lemma FTC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} {f g : ℝ → E} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (g s) s) (hg : ContinuousOn g (Icc a b)) :
    (∫ s in Icc a b, g s) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [uIcc_of_le hab]
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

lemma IBP {a b : ℝ} {f f' g g' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Icc a b, HasDerivAt g (g' s) s)
    (hfc : ContinuousOn f' (Icc a b)) (hgc : ContinuousOn g' (Icc a b)) :
    (∫ s in Icc a b, f s * g' s) =
      f b * g b - f a * g a - ∫ s in Icc a b, f' s * g s := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
  · rwa [uIcc_of_le hab]
  · rwa [uIcc_of_le hab]
  · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])
  exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hab])

end TruthMines.Results.WeakNullPatchEnergy

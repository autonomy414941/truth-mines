module

public import TruthMines.Results.WeightedFourier.Band

/-!
# Lengths determined by the gap between the dual envelopes
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier
open Finset

variable {d m N i : ℕ} {P : Gauge} (E : Envelope d m P)

def reach (i : ℕ) := 32 * width i

lemma reach_pos (i : ℕ) : 0 < reach i := mul_pos (by norm_num) (width_pos _)

lemma reach_eq (i : ℕ) : reach i = size (32*256*256) i := by
  rw [reach,width,size,← scale_step i]
  ring

lemma cost_preimage (P : Gauge) (t : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ P.cost r = max 0 t := by
  have hc := P.pos zero_lt_one
  let R := max 1 (max 0 t / P.cost 1)
  have he : 1 ≤ R := le_max_left ..
  have hl := P.lower zero_le_one he
  rw [mul_one] at hl
  obtain ⟨r,hr,h⟩ := intermediate_value_Icc (zero_le_one.trans he) P.continuous.continuousOn
    (show max 0 t ∈ Icc (P.cost 0) (P.cost R) from
      ⟨P.zero.trans_le (le_max_left ..),((div_le_iff₀' hc).mp (le_max_right ..)).trans hl⟩)
  exact ⟨r,hr.1,h⟩

def preimageRadius (P : Gauge) (t : ℝ) := (cost_preimage P t).choose

lemma preimage_nn (P : Gauge) (t : ℝ) : 0 ≤ preimageRadius P t :=
  (cost_preimage P t).choose_spec.1

lemma preimage_eq (P : Gauge) (t : ℝ) : P.cost (preimageRadius P t) = max 0 t :=
  (cost_preimage P t).choose_spec.2

lemma preimage_mono (P : Gauge) : Monotone (preimageRadius P) := by
  intro t u h
  by_contra! h'
  have he := P.strict (preimage_nn _ _) h'
  rw [preimage_eq,preimage_eq] at he
  exact he.not_ge (max_le_max le_rfl h)

def aperture (N : ℕ) (x : Space d) :=
  max (scale (N+1)) (preimageRadius P (E.gap x))

lemma ap_pos (N : ℕ) (x : Space d) : 0 < aperture E N x :=
  (scale_pos _).trans_le (le_max_left ..)

lemma ap_meas (N : ℕ) : Measurable (aperture E N) :=
  measurable_const.max ((preimage_mono P).measurable.comp E.gap_cont.measurable)

lemma ap_gap (N : ℕ) (x : Space d) :
    E.gap x ≤ P.cost (2 * aperture E N x) := by
  have h := ap_pos E N x
  exact (le_max_right (0:ℝ) (E.gap x)).trans ((preimage_eq P _).symm.trans_le
    (P.mono (preimage_nn P _) ((le_max_right ..).trans
      (show aperture E N x ≤ _ by linarith))))

lemma ap_limit {x y : Space d} (hi : i ≤ N+1) (hm : mask E N i y ≠ 0)
    (hxy : dist y x ≤ width i) : aperture E N x ≤ reach i := by
  have hw := width_pos i
  have he := E.gap_transfer hw.le (mask_small E hm) hxy
  rw [show 16*(width i + width i) = reach i by unfold reach; ring] at he
  apply max_le
  · have hs := scale_pos i
    exact (scale_anti hi).trans (by unfold reach width; linarith)
  by_contra! h'
  have ht := P.strict (reach_pos i).le h'
  rw [preimage_eq,max_eq_right (E.gap_nn _)] at ht
  exact ht.not_ge he

end TruthMines.CriticalFourierDisk

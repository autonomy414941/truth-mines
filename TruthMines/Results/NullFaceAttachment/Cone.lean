module

public import TruthMines.Results.NullFaceAttachment.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Orientation and comparison with the null cost -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p y : Event}

def K : ℝ := 8 * d.C ^ 4

include d

lemma K_ge : 8 * d.C ^ 2 ≤ d.K := by
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact pow_le_pow_right₀ d.one (by decide)

lemma K_one : 1 ≤ d.K := by
  exact le_trans (by nlinarith [d.one] : 1 ≤ 8 * d.C ^ 2) d.K_ge

lemma K_pos : 0 < d.K := zero_lt_one.trans_le d.K_one

lemma nonneg (hp : p ∈ interiorBox) (w : Plane) : 0 ≤ g.γ p w w :=
  nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (d.opt.angular p hp w).1) d.pos

lemma timelike (hy : y ∈ Y.target) : d.C * m y (axis 1) (axis 1) ≤ -1 := by
  simpa [axis] using d.tgt.cone y (d.hit.target hy) (axis 1)

lemma vertical_metric (hp : p ∈ Y.source) :
    d.C * g.metric p (vertical Y p) (vertical Y p) ≤ -1 := by
  rw [d.hit.isometry _ hp, d.J_vertical hp]
  exact d.timelike (Y.map_source hp)

lemma vertical_neg (hp : p ∈ Y.source) : g.metric p (vertical Y p) (vertical Y p) < 0 :=
  neg_of_mul_neg_right ((d.vertical_metric hp).trans_lt (by norm_num)) d.pos.le

lemma null_pair {Z : Event} (hy : y ∈ Y.target) (hc : m y Z Z = 0)
    (ht : 0 < Z.1) : m y (axis 1) Z < 0 := by
  have hA : m y (axis 1) (axis 1) < 0 :=
    neg_of_mul_neg_right ((d.timelike hy).trans_lt (by norm_num)) d.pos.le
  let W := Z - Z.1 • axis 1
  have hz : W.1 = 0 := by simp [W,axis]
  have hs := d.tgt.spatial _ (d.hit.target hy) W
  rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hs
  have h0 : 0 ≤ m y W W := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hs) d.pos
  simp only [W,map_sub,map_smul,sub_apply,smul_apply,
    smul_eq_mul,hc,d.tgt.symm y Z (axis 1)] at h0
  by_contra! hn
  nlinarith only [h0, mul_nonneg ht.le hn, mul_neg_of_pos_of_neg (sq_pos_of_pos ht) hA]

lemma vpos (hp : p ∈ Y.source) : 0 < (vertical Y p).1 := by
  have hz : m (Y p) (J Y p U) (J Y p U) = 0 := by
    rw [← d.hit.isometry _ hp, metric_UU]
  have h := d.null_pair (Y.map_source hp) hz (d.hit.future p hp)
  rw [← d.J_vertical hp, ← d.hit.isometry _ hp, metric_U] at h
  exact pos_of_mul_neg_right h (by linarith [d.apos (d.hit.source hp)])

lemma upos (hp : p ∈ Y.source) : 0 < (vertical Y p).2.2 := by
  have hv := d.vpos hp
  have ha := d.apos (d.hit.source hp)
  have h := d.vertical_neg hp
  rw [metric] at h
  have hs := d.nonneg (d.hit.source hp) (g.screen p (vertical Y p))
  by_contra! hu
  have hl := mul_nonpos_of_nonneg_of_nonpos hv.le hu
  have hq : 0 ≤ -2 * g.a p * ((vertical Y p).2.2 * (vertical Y p).1 +
      (vertical Y p).1 * (vertical Y p).2.2) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  exact (add_nonneg hq hs).not_gt h

lemma timelike_cost (hp : p ∈ Y.source) {Z : Event} (hv : Z.1 = 1)
    (h : g.metric p Z Z ≤ 0) : cost g p Z.2.1 ≤ Z.2.2 := by
  have ha := d.apos (d.hit.source hp)
  apply (div_le_iff₀ (by positivity : 0 < 4 * g.a p)).mpr
  simp only [metric,screen,hv,one_smul] at h
  linarith only [h]

lemma level_cost (hp : p ∈ Y.source) {Z : Event} (hv : Z.1 = 1)
    (ht : dt Y p Z = 0) : Z.2.2 ≤ cost g p Z.2.1 := by
  have hs := d.tgt.spatial _ (d.guard hp) (J Y p Z)
  rw [← d.hit.isometry _ hp, show (J Y p Z).1 = 0 from ht, zero_pow (by decide : 2 ≠ 0),
    mul_zero,add_zero] at hs
  have h := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hs) d.pos
  have ha := d.apos (d.hit.source hp)
  apply (le_div_iff₀ (by positivity : 0 < 4 * g.a p)).mpr
  simp only [metric,screen,hv,one_smul] at h
  linarith only [h]

end Crossing

end TruthMines.Results.NullFaceAttachment

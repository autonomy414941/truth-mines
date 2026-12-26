module

public import TruthMines.Results.NullFaceAttachment.Cone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Pointwise action bounds on vertical and mixed lifts -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open Chart Optical

lemma norm_sq_sub (w z : Plane) :
    ‖w - z‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
  have h : ‖w - z‖ ^ 2 ≤ (‖w‖ + ‖z‖) ^ 2 := by gcongr; exact norm_sub_le _ _
  linarith [sq_nonneg (‖w‖ - ‖z‖)]

namespace Crossing

variable {g : Optical} {Y : Chart} {m : Event → Form} (d : Crossing g Y m) {p : Event}
include d

lemma drift_sq (hp : p ∈ interiorBox) (r : ℝ) :
    ‖r • g.b p‖ ^ 2 ≤ r^2 * d.C ^ 2 := by
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  gcongr
  exact d.opt.shift _ hp

lemma vertical_rates (hp : p ∈ Y.source) :
    let V := vertical Y p
    1 ≤ d.K * V.1 * V.2.2 ∧
    ‖V.2.1‖ ^ 2 ≤ d.K * V.1 * (V.1 + V.2.2) := by
  let V := vertical Y p
  let w := g.screen p V
  have h := d.vertical_metric hp
  have ho := d.hit.source hp
  have hv := d.vpos hp
  have hu := d.upos hp
  have hc := d.pos
  have hk := d.K_pos
  have ha := (d.opt.lapse _ ho).2
  have hm : 4 * d.C * g.a p ≤ 4 * d.C ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left ha hc.le]
  have hb : 1 + ‖w‖ ^ 2 ≤ 4 * d.C ^ 2 * V.1 * V.2.2 := by
    calc
      _ ≤ 4 * d.C * g.a p * V.1 * V.2.2 := by
        rw [metric] at h
        change d.C * (-2 * g.a p * (V.2.2 * V.1 + V.1 * V.2.2) + g.γ p w w) ≤ -1 at h
        linarith only [h, (d.opt.angular _ ho w).1]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hv.le) hu.le
  refine ⟨?_,?_⟩
  · have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right d.K_ge hv.le) hu.le
    change 1 ≤ d.K * V.1 * V.2.2
    change 8 * d.C ^ 2 * V.1 * V.2.2 ≤ _ at he
    linarith only [he,hb,sq_nonneg ‖w‖]
  have he : ‖V.2.1‖^2 ≤ 2 * ‖w‖^2 + 2 * ‖V.1 • g.b p‖^2 := by
    have a := norm_sq_sub w (-(V.1 • g.b p))
    rwa [sub_neg_eq_add, show w + V.1 • g.b p = V.2.1 by
      simp [w,screen], norm_neg] at a
  have hz : 8*d.C^2 * V.1 * (V.1+V.2.2) ≤ d.K * V.1 * (V.1+V.2.2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d.K_ge hv.le) (add_pos hv hu).le
  apply le_trans _ hz
  nlinarith only [hb, he, d.drift_sq ho V.1, sq_nonneg (d.C * V.1)]

lemma mixed_rate (hp : p ∈ Y.source) (Z : Event) :
    ‖J Y p Z‖^2 ≤ d.K *
      (d.K * (Z.1 ^ 2 + ‖Z.2.1‖ ^ 2 + (dt Y p Z)^2) - Z.1 * Z.2.2) := by
  have ho := d.hit.source hp
  have hc := d.pos
  have hk := d.K_pos
  have ha := d.apos ho
  let w := g.screen p Z
  let E := Z.1 ^ 2 + ‖Z.2.1‖ ^ 2 + (dt Y p Z)^2
  have hs := d.tgt.spatial _ (d.guard hp) (J Y p Z)
  rw [← d.hit.isometry _ hp, metric] at hs
  have hq : ‖w‖^2 ≤ 2 * ‖Z.2.1‖ ^ 2 + 2 * (Z.1^2 * d.C ^ 2) :=
    (norm_sq_sub Z.2.1 (Z.1 • g.b p)).trans (by gcongr; exact d.drift_sq ho _)
  have hC : d.C^2 ≤ d.C^4 := pow_le_pow_right₀ d.one (by decide)
  have hz : d.C * g.γ p w w + d.C ^ 2 * dt Y p Z ^ 2 ≤ d.K * E := by
    have hh := (d.opt.angular p ho w).2
    unfold K E
    nlinarith only [mul_le_mul_of_nonneg_left hh hc.le,
      mul_le_mul_of_nonneg_left hq (sq_nonneg d.C),
      mul_le_mul_of_nonneg_right hC (sq_nonneg ‖Z.2.1‖),
      mul_le_mul_of_nonneg_right hC (sq_nonneg (dt Y p Z)),
      sq_nonneg (d.C^2 * ‖Z.2.1‖),sq_nonneg (d.C^2 * dt Y p Z),sq_nonneg (d.C^2 * Z.1)]
  have hL : 1 ≤ 4 * d.C * g.a p := by
    linarith only [(div_le_iff₀ hc).mp (d.opt.lapse _ ho).1]
  have hR : 4 * d.C * g.a p ≤ d.K := by
    nlinarith only [d.K_ge, sq_nonneg d.C,
      mul_le_mul_of_nonneg_left (d.opt.lapse _ ho).2 hc.le]
  have hE : 0 ≤ d.K * E := by unfold E; positivity
  have hN : ‖J Y p Z‖ ^ 2 ≤ 4 * d.C * g.a p * (d.K * E - Z.1 * Z.2.2) := by
    change ‖J Y p Z‖ ^ 2 ≤ d.C * (-2 * g.a p *
      (Z.2.2 * Z.1 + Z.1 * Z.2.2) + g.γ p w w) + d.C ^ 2 * dt Y p Z ^ 2 at hs
    linarith only [hs,hz, mul_le_mul_of_nonneg_right hL hE]
  exact hN.trans (mul_le_mul_of_nonneg_right hR
    (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hN) (zero_lt_one.trans_le hL)))

end Crossing

end TruthMines.Results.NullFaceAttachment

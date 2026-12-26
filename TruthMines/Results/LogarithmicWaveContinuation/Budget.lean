/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Decay
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation

/-- Scalar inequalities for the slice mass H with derivatives D,J, radial
energy K, angular energy Y, and a past energy bound B with derivative F. -/
structure Frame (H D J K Y B F : ℝ → ℝ) (C R : ℝ) : Prop where
  large : 1 ≤ C
  short : 8*C*R ≤ 1
  init : H 0 = 0
  rest : D 0 = 0
  base : B 0 = 0
  massDeriv : ∀ r, HasDerivAt H (D r) r
  speedDeriv : ∀ r, HasDerivAt D (J r) r
  budgetDeriv : ∀ r, HasDerivAt B (F r) r
  small : ∀ r ∈ Icc 0 R, H r ≤ exp (-16)
  nonneg : ∀ r, 0 ≤ H r
  radial : ∀ r, 0 ≤ K r
  angular : ∀ r, 0 ≤ Y r
  increase : ∀ r, 0 ≤ F r
  control : ∀ r ∈ Ioo 0 R, Y r ≤ C * allowance (H r)
  cauchy : ∀ r ∈ Ioo 0 R, (D r)^2 ≤ 4 * H r * K r
  cost : ∀ r ∈ Ioo 0 R, F r ≤ C * (K r + H r + Y r + B r)
  gain : ∀ r ∈ Ioo 0 R, ∀ v : ℝ, 1 ≤ v →
    (4*v-1)*K r - 3*v*B r - H r - Y r - C*v^2*H r ≤ v*J r

/-- A single-variable comparison, allowing different signs on the derivative
of the main term. -/
theorem compare {f g p q : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hf : ∀ t, HasDerivAt f (p t) t) (hg : ∀ t, HasDerivAt g (q t) t)
    (hle : ∀ t ∈ Ioo 0 s, p t ≤ q t) : f s - f 0 ≤ g s - g 0 := by
  have hd (t : ℝ) := (hg t).fun_sub (hf t)
  have hc : Continuous (fun t => g t - f t) :=
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ hs hc.continuousOn (fun y _ => hd y)
  rw [sub_zero, eq_div_iff hs.ne'] at he
  linarith [mul_nonneg (sub_nonneg.mpr (hle x hx)) hs.le]

variable {H D J K Y B F : ℝ → ℝ} {C R s : ℝ}

theorem Frame.monotone (h : Frame H D J K Y B F C R) : Monotone B :=
  monotone_of_deriv_nonneg (fun r => (h.budgetDeriv r).differentiableAt)
    (fun r => by rw [(h.budgetDeriv r).deriv]; exact h.increase r)

theorem Frame.accumulated (h : Frame H D J K Y B F C R) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ B r := h.base.ge.trans (h.monotone hr)

private theorem Frame.rate (h : Frame H D J K Y B F C R) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    F r ≤ C * J r + 4*C * B r + C*(C+2)*(H r+Y r) := by
  have hc := h.large
  have hc0 : 0 ≤ C := by linarith
  have h1 := h.gain r hr 1 le_rfl
  have hh : K r + H r + Y r + B r ≤ J r + 4*B r + (C+2)*(H r+Y r) := by
    linarith [h.radial r, mul_nonneg hc0 (h.angular r)]
  linarith [h.cost r hr, mul_le_mul_of_nonneg_left hh hc0]

/-- Integrate the error rate after majorizing H+Y by the derivative of an
exponential of final value W. This includes W=0 for the final transport step. -/
theorem Frame.past (h : Frame H D J K Y B F C R) (hs : s ∈ Ioo 0 R)
    {W k : ℝ} (hw : 0 ≤ W)
    (henv : ∀ t ∈ Ioo 0 s, H t + Y t ≤ W*k*exp (k*(t-s))) :
    B s ≤ 2*C*D s + 2*C*(C+2)*W := by
  have hC := h.large
  have hC0 : 0 < C := by linarith
  have hd (t : ℝ) := (((h.speedDeriv t).const_mul C).add
    ((hasDerivAt_id' t).const_mul (4*C*B s))).add
      ((((hasDerivAt_id' t).sub_const s).const_mul k).exp.const_mul (C*(C+2)*W))
  have hm := compare hs.1 h.budgetDeriv hd
    (fun t ht => by
      have hle := h.monotone ht.2.le
      linarith only [h.rate (show t ∈ Ioo 0 R from ⟨ht.1,ht.2.trans hs.2⟩),
        mul_le_mul_of_nonneg_left hle hC0.le,
        mul_le_mul_of_nonneg_left (henv t ht) (by positivity : 0 ≤ C*(C+2))])
  simp only [Pi.add_apply, h.base, h.rest, sub_zero, sub_self, mul_zero,
    exp_zero, mul_one] at hm
  have hshort : 8*C*s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs.2.le (by positivity : 0 ≤ 8*C)).trans h.short
  linarith only [hm, mul_le_mul_of_nonneg_right hshort (h.accumulated hs.1.le),
    show 0 ≤ C*(C+2)*W*exp (k*(0-s)) by positivity]

end TruthMines.Results.LogarithmicWaveContinuation

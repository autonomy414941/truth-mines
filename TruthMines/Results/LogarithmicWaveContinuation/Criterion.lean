/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Budget
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real
namespace TruthMines.Results.LogarithmicWaveContinuation

private def debt (C : ℝ) := 2*C + 4*C*(C+2)*(1+C)

/-- At a point of upper contact the loss in the normal Cauchy inequality costs
at most a quarter of the curvature of the logarithmic barrier. -/
private theorem incompatible {H K J B Y A C v d : ℝ}
    (hC : 1 ≤ C) (hA : 1 ≤ A) (ha : 12*debt C + 4 + 8*C < 3*A)
    (hh : 0 < H) (hv : 1 ≤ v) (hd : v ≤ d)
    (hb : B ≤ debt C * A * H * d) (hy : Y ≤ C*H*v*d)
    (hk : (A*H*v)^2 ≤ 4*H*K) (hj : J ≤ A^2 * H * (v^2 - d - v))
    (hg : (4*v-1)*K - 3*v*B - H - Y - C*v^2*H ≤ v*J) : False := by
  have hv0 : 0 < v := by linarith
  have hC0 : 0 < C := by linarith
  have hd0 : 0 < d := hv0.trans_le hd
  have hA0 : 0 < A := by linarith
  have hk' : A^2*H*v^2 ≤ 4*K := by
    apply le_of_mul_le_mul_left _ hh
    linarith only [hk]
  have hx : 4*A^2*H*v*d ≤ A^2*H*v^2 + 12*v*B + 4*H + 4*Y + 4*C*v^2*H := by
    linarith only [hg, mul_le_mul_of_nonneg_left hk' (show 0 ≤ 4*v-1 by linarith),
      mul_le_mul_of_nonneg_left hj hv0.le, show 0 ≤ A^2*H*v^2 by positivity]
  have hvd : v^2 ≤ v*d := by nlinarith
  have he : H ≤ H*v*d := by
    exact (le_mul_of_one_le_right hh.le hv).trans
      (le_mul_of_one_le_right (by positivity) (hv.trans hd))
  have hbound : 3*A^2*H*v*d ≤ (12*debt C * A + 4 + 8*C)*H*v*d := by
    linarith only [hx, he, hy, mul_le_mul_of_nonneg_left hb hv0.le,
      mul_le_mul_of_nonneg_left hvd (by positivity : 0 ≤ A^2*H),
      mul_le_mul_of_nonneg_left hvd (by positivity : 0 ≤ C*H)]
  have hbig : 12*debt C * A + 4 + 8*C < 3*A^2 := by
    linarith only [mul_lt_mul_of_pos_right ha hA0,
      le_mul_of_one_le_right (by positivity : 0 ≤ 4+8*C) hA]
  linarith only [hbound, mul_lt_mul_of_pos_right hbig (by positivity : 0 < H*v*d)]

variable {H D J K Y B F : ℝ → ℝ} {C R : ℝ}

private theorem Frame.at_contact (h : Frame H D J K Y B F C R) {A s l : ℝ}
    (hs : s ∈ Ioo 0 R) (hA : 1 ≤ A) (hh : 16 ≤ exp l) (hl : 1 ≤ l)
    (he : H s = exp (-exp l)) (hc : ∀ t ∈ Icc 0 R, H t ≤ cap A s l t)
    (hd : D s = A * H s * (exp l * l)) :
    B s ≤ debt C * A * H s * (exp l * l^2) := by
  have hC := h.large
  have hC0 : 0 < C := by linarith
  have hH : 0 < H s := by rw [he]; positivity
  have hl0 : 0 < l := by linarith
  let W := 2*(1+C) * H s * (exp l * l^2)
  let k := A*(exp l*l)/2
  have hen (t : ℝ) (ht : t ∈ Ioo 0 s) : H t + Y t ≤ W*k*exp (k*(t-s)) := by
    have ht' : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans hs.2⟩
    apply le_trans (tail_bound hA hh hl ht.2.le hC0.le (h.nonneg t)
      (hc t (Ioo_subset_Icc_self ht')) (h.control t ht'))
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    unfold W k
    rw [he]
    convert le_mul_of_one_le_left
      (by positivity : 0 ≤ (1+C)*exp (-exp l)*(exp l*l)*(exp l*l^2)) hA using 1
    ring
  have hp := h.past hs (show 0 ≤ W by unfold W; positivity) hen
  rw [hd] at hp
  unfold W at hp
  have hA0 : 0 < A := by linarith
  unfold debt
  linarith only [hp, mul_le_mul_of_nonneg_left (show l ≤ l^2 by nlinarith)
    (by positivity : 0 ≤ 2*C*A*H s*exp l), le_mul_of_one_le_left
    (by positivity : 0 ≤ 4*C*(C+2)*(1+C)*H s*(exp l*l^2)) hA]

theorem Frame.vanish (h : Frame H D J K Y B F C R) :
    ∀ r ∈ Ioo 0 R, H r = 0 ∧ B r = 0 := by
  have hh (a : ℝ) (ha : a ∈ Ioo 0 R) : H a = 0 := by
    by_contra hn
    have hp := (h.nonneg a).lt_of_ne (Ne.symm hn)
    obtain ⟨A,hA⟩ := exists_gt (max (max 1 ((12*debt C+4+8*C)/3))
      (log (-log (H a))/(R-a)))
    obtain ⟨hu,ht⟩ := max_lt_iff.mp hA
    obtain ⟨hA',hc⟩ := max_lt_iff.mp hu
    have hcon := continuous_iff_continuousAt.mpr fun x => (h.massDeriv x).continuousAt
    obtain ⟨s,hs,l,hl,hl',he,hcap⟩ := contact hcon h.init h.small ha hp hA'.le
      ((div_lt_iff₀ (sub_pos.mpr ha.2)).mp ht)
    obtain ⟨hd,hj⟩ := contact_jet h.massDeriv (h.speedDeriv s) hs he hcap
    have hv : 1 ≤ exp l*l := one_le_mul_of_one_le_of_one_le (by linarith) hl'
    have hle : exp l*l ≤ exp l*l^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (exp_pos _).le
    have hy := h.control s hs
    rw [allowance, he, log_exp, neg_neg, log_exp] at hy
    have hk := h.cauchy s hs
    rw [hd] at hk
    exact incompatible h.large hA'.le (by linarith) (by rw [he]; positivity : 0 < H s)
      hv hle (h.at_contact hs hA'.le hl hl' he hcap hd) (by rw [he]; linarith only [hy])
      hk hj (h.gain s hs _ hv)
  intro r hr
  have hd : D r = 0 := by
    have hm : IsMaxOn H (Ioo 0 R) r := fun t ht => (hh t ht).le.trans (hh r hr).ge
    exact (hm.isLocalMax (Ioo_mem_nhds hr.1 hr.2)).hasDerivAt_eq_zero (h.massDeriv r)
  have hp := h.past hr (W := 0) (k := 0) le_rfl (fun t ht => by
    have ht' : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans hr.2⟩
    have := h.control t ht'
    simpa [hh t ht', allowance] using this)
  exact ⟨hh r hr, le_antisymm (by simpa [hd] using hp) (h.accumulated hr.1.le)⟩

end TruthMines.Results.LogarithmicWaveContinuation

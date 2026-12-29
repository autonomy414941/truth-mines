module

public import TruthMines.Core.Analysis.VanishingOrder
public import TruthMines.Results.ErnstFiberRigidity.Level
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Recovering a derivative bound from the order of a smooth function

One application of the mean value theorem supplies a small derivative
somewhere in a short segment. Iterate this observation and then use the
next derivative bound to move each estimate back to the starting point.
No differentiation of an asymptotic remainder is assumed.
-/

variable {n : ℕ} {v : Plane} {f : Plane → ℝ}

abbrev DiscSmooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Plane → E) :=
  ∀ᶠ w in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ f w

def Seen (v : Plane) (n : ℕ) (f : Plane → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ b C : ℝ, a ≤ b ∧ 0 ≤ C ∧ ∀ᶠ w in 𝓝[≠] (0 : Plane),
    ∃ t ∈ Icc (a * ‖w‖) (b * ‖w‖), ‖f (w + t • v)‖ ≤ C * ‖w‖ ^ n

lemma shift_bound {w v : Plane} {t b : ℝ} (ht : t ∈ Icc 0 (b * ‖w‖)) :
    ‖w + t • v‖ ≤ (1 + b * ‖v‖) * ‖w‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)]

lemma shift_eventually {P : Plane → Prop} (h : ∀ᶠ w in 𝓝 (0 : Plane), P w)
    (v : Plane) {b : ℝ} (hb : 0 ≤ b) :
    ∀ᶠ w in 𝓝 (0 : Plane), ∀ t ∈ Icc 0 (b * ‖w‖), P (w + t • v) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  have hd : 0 < 1 + b * ‖v‖ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) (div_pos hr hd)] with w hw t ht
  apply hs
  rw [Metric.mem_ball, dist_zero_right] at hw ⊢
  exact (shift_bound ht).trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hd).mp hw)

lemma seen_of_order (hf : Order n f) (v : Plane) : Seen v n f := by
  obtain ⟨C,hc,hs⟩ := order_bound_iff.mp hf
  intro a ha
  refine ⟨a, C * (1 + a * ‖v‖)^n, le_rfl, by positivity, ?_⟩
  filter_upwards [(shift_eventually hs v ha.le).filter_mono nhdsWithin_le_nhds] with w hw
  have ht : a * ‖w‖ ∈ Icc 0 (a * ‖w‖) := ⟨by positivity, le_rfl⟩
  refine ⟨_, ⟨le_rfl,le_rfl⟩, (hw _ ht).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (shift_bound ht) n) hc

lemma shift_slope {w : Plane} {a b : ℝ} (hab : a < b)
    (hs : ∀ t ∈ Icc a b, ContDiffAt ℝ ∞ f (w + t • v)) :
    ∃ t ∈ Ioo a b, along v f (w + t • v) * (b - a) =
      f (w + b • v) - f (w + a • v) := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s : ℝ => f (w + s • v)) (along v f (w + t • v)) t := by
    have he : HasDerivAt (fun s : ℝ => w + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add w
    exact ((hs t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t he
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ (fun s => along v f (w + s • v)) hab
    (fun s h => (hd s h).continuousAt.continuousWithinAt)
    (fun s h => hd s (Ioo_subset_Icc_self h))
  exact ⟨t,ht,(eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

lemma Seen.diff (h : Seen v (n+1) f) (hs : DiscSmooth f) :
    Seen v n (along v f) := by
  intro a ha
  obtain ⟨b,B,hab,hB,hb⟩ := h a ha
  obtain ⟨c,C,hbc,hC,hc⟩ := h (b+1) (by linarith)
  have hcp : 0 ≤ c := by linarith
  refine ⟨c, C+B, by linarith, add_nonneg hC hB, ?_⟩
  filter_upwards [hb, hc, self_mem_nhdsWithin,
    (shift_eventually hs v hcp).filter_mono nhdsWithin_le_nhds] with w hw hw' hn hd
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hn
  obtain ⟨t,ht,het⟩ := hw
  obtain ⟨u,hu,heu⟩ := hw'
  have ht0 := (mul_pos ha hp).le.trans ht.1
  have htu : ‖w‖ ≤ u - t := by linarith only [ht.2,hu.1]
  obtain ⟨s,hst,he⟩ := shift_slope (show t < u by linarith)
    (fun z hz => hd z ⟨ht0.trans hz.1, hz.2.trans hu.2⟩)
  refine ⟨s, ⟨ht.1.trans hst.1.le, hst.2.le.trans hu.2⟩, ?_⟩
  apply le_of_mul_le_mul_right _ hp
  apply (mul_le_mul_of_nonneg_left htu (norm_nonneg _)).trans
  rw [← Real.norm_of_nonneg (hp.le.trans htu), ← norm_mul, he, mul_assoc, ← pow_succ, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add heu het)

lemma punctured_bound {E : Type} [NormedAddCommGroup E] {F : Plane → E}
    {C : ℝ} (hf : ContinuousAt F 0) (hC : 0 ≤ C)
    (h : ∀ᶠ w in 𝓝[≠] (0 : Plane), ‖F w‖ ≤ C * ‖w‖ ^ n) : Order n F := by
  have he : ‖F 0‖ ≤ C * ‖(0 : Plane)‖ ^ n := le_of_tendsto_of_tendsto
    hf.norm.continuousWithinAt
    (continuousAt_const.mul (continuousAt_id.norm.pow n)).continuousWithinAt h
  refine order_bound_iff.mpr ⟨C,hC,?_⟩
  filter_upwards [eventually_nhdsWithin_iff.mp h] with w hw
  by_cases hz : w = 0
  · exact hz ▸ he
  exact hw hz

lemma Seen.order (h : Seen v n f) (hs : DiscSmooth f) : Order n f := by
  induction n generalizing f with
  | zero => exact order_zero hs.self_of_nhds.continuousAt
  | succ n ih =>
    obtain ⟨D,hD,hd⟩ := order_bound_iff.mp (ih (h.diff hs) (hs.mono fun _ hx => along_smooth hx v))
    obtain ⟨b,C,hb,hC,hc⟩ := h 1 one_pos
    have hb0 : 0 ≤ b := by linarith
    let B := D * (1 + b * ‖v‖)^n
    have hB : 0 ≤ B := by unfold B; positivity
    refine punctured_bound hs.self_of_nhds.continuousAt (add_nonneg hC (mul_nonneg hB hb0)) ?_
    filter_upwards [hc, self_mem_nhdsWithin,
      (shift_eventually (hs.and hd) v hb0).filter_mono nhdsWithin_le_nhds] with w hw hn ht
    obtain ⟨t,⟨ha,hb'⟩,he⟩ := hw
    have hp := norm_pos_iff.mpr (show w ≠ 0 from hn)
    have ha' := (mul_pos one_pos hp).trans_le ha
    obtain ⟨s,hst,heq⟩ := shift_slope ha' (fun x hx => (ht x ⟨hx.1,hx.2.trans hb'⟩).1)
    rw [zero_smul, add_zero, sub_zero] at heq
    have hh : s ∈ Icc 0 (b * ‖w‖) := ⟨hst.1.le,hst.2.le.trans hb'⟩
    have hi : ‖along v f (w + s • v)‖ ≤ B * ‖w‖ ^ n := by
      unfold B
      rw [mul_assoc, ← mul_pow]
      exact (ht s hh).2.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (shift_bound hh) n) hD)
    have hr := mul_le_mul hi hb' ha'.le (by positivity)
    have hh' : ‖f (w + t • v) - f w‖ ≤ B * b * ‖w‖ ^ (n+1) := by
      rw [← heq, norm_mul, Real.norm_of_nonneg ha'.le, pow_succ]
      linarith only [hr]
    rw [norm_sub_rev] at hh'
    rw [add_mul]
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add he hh')

lemma order_diff (hs : DiscSmooth f) (hf : Order (n+1) f) (v : Plane) :
    Order n (along v f) :=
  ((seen_of_order hf v).diff hs).order (hs.mono fun _ hx => along_smooth hx v)

end TruthMines.Results.OpenErnstMap
end

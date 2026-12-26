module

public import TruthMines.Results.OpenErnstMap.Growth
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # A winding argument requiring continuity only

On a disk missing a value one can take a continuous logarithm of
the difference. On the boundary its imaginary part cannot keep up with
a positive integral number of turns, even to within a half turn.
-/

open Metric

def phase (t : ℝ) := Complex.exp (t * Complex.I)

lemma phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma cycle : phase (2*π) = phase 0 := by
  simp [phase, Complex.exp_two_pi_mul_I]

lemma phase_power (t : ℝ) (n : ℕ) : phase t ^ n = phase (n*t) := by
  rw [phase,phase,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]

lemma phase_obstruction {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} (hf : Continuous f)
    (he : f (2*π) = f 0) (hc : ∀ t : ℝ, 0 < Real.cos (f t - n*t)) : False := by
  let g := fun t => f t - n*t
  have hg : Continuous g := by unfold g; fun_prop
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm : f 0 - π ∈ Icc (g (2*π)) (g 0) := by
    unfold g
    rw [he]
    constructor <;> nlinarith [Real.pi_pos]
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (by positivity : (0:ℝ) ≤ 2*π)
    hg.continuousOn hm
  have h := hc t
  change 0 < Real.cos (g t) at h
  rw [ht, Real.cos_sub_pi] at h
  have h0 := hc 0
  rw [mul_zero, sub_zero] at h0
  linarith

lemma positive_cos {z B : ℂ} {t : ℝ} (hB : B ≠ 0)
    (he : ‖Complex.exp z * B - B * phase t‖ < ‖B‖) :
    0 < Real.cos (z.im - t) := by
  rw [mul_comm B, ← sub_mul,norm_mul] at he
  have hd : ‖Complex.exp z - phase t‖ < 1 :=
    (mul_lt_mul_iff_of_pos_right (norm_pos_iff.mpr hB)).mp (by simpa using he)
  have hp : phase t ≠ 0 := Complex.exp_ne_zero _
  have hh : ‖Complex.exp (z - t * Complex.I) - 1‖ < 1 := by
    rw [Complex.exp_sub, ← phase, div_sub_one hp, norm_div, phase_norm, div_one]
    exact hd
  have hr := (Complex.abs_re_le_norm _).trans_lt hh
  rw [Complex.sub_re,Complex.one_re,Complex.exp_re,Complex.sub_im] at hr
  have ht : ((t:ℂ) * Complex.I).im = t := by simp
  rw [ht] at hr
  exact pos_of_mul_pos_right (by linarith [(abs_lt.mp hr).1] :
    0 < Real.exp (z - t * Complex.I).re * Real.cos (z.im - t)) (Real.exp_pos _).le

lemma winding {f : ℂ → ℂ} {n : ℕ} {r : ℝ} {u B : ℂ} (hn : 0 < n) (hr : 0 < r)
    (hB : B ≠ 0) (hc : ContinuousOn f (ball 0 (2*r)))
    (he : ∀ t : ℝ, ‖f (r • phase t) - u - B * phase (n*t)‖ < ‖B‖) :
    ∃ z ∈ ball (0:ℂ) (2*r), f z = u := by
  let U := ball (0:ℂ) (2*r)
  let g := fun z => (f z - u) / B
  by_contra! h
  have hnz : (0:ℂ) ∉ g '' U := by
    rintro ⟨z,hz,hg⟩
    exact (div_ne_zero (sub_ne_zero.mpr (h z hz)) hB) hg
  have hu : IsSimplyConnected U := by
    have := (convex_ball (0:ℂ) (2*r)).contractibleSpace
      ⟨0, mem_ball_self (by positivity)⟩
    exact inferInstanceAs (SimplyConnectedSpace ↥(ball (0:ℂ) (2*r)))
  have cg : ContinuousOn g U := (hc.sub continuousOn_const).div_const B
  obtain ⟨L,hL,hl⟩ := Complex.exists_continuousOn_eqOn_exp_comp hu isOpen_ball cg hnz
  have hs (t : ℝ) : r • phase t ∈ U := by
    rw [show U = _ from rfl,mem_ball,dist_zero_right,norm_smul,phase_norm,
      Real.norm_of_nonneg hr.le]
    linarith
  have hφ : Continuous (fun t => r • phase t) := by unfold phase; fun_prop
  have hf : Continuous (fun t => (L (r • phase t)).im) :=
    Complex.continuous_im.comp (hL.comp_continuous hφ hs)
  refine phase_obstruction hn hf (by rw [cycle]) ?_
  intro t
  have hq : Complex.exp (L (r • phase t)) = (f (r • phase t) - u) / B := hl (hs t)
  apply positive_cos hB
  rw [hq,div_mul_cancel₀ _ hB]
  exact he t

theorem Growth.fills {f : ℂ → ℂ} (h : Growth f) (hc : ∀ᶠ z in 𝓝 0, ContinuousAt f z) :
    ∃ (N : ℕ) (c R : ℝ), 0 < N ∧ 0 < c ∧ 0 < R ∧
      ∀ r : ℝ, 0 < r → r < R → ∀ u : ℂ, ‖u‖ < c * r ^ N →
      ∃ z ∈ ball (0:ℂ) (2*r), f z = u := by
  obtain ⟨m,n,b,hn,hb,hh⟩ := h
  obtain ⟨R,hR,hS⟩ := Metric.mem_nhds_iff.mp (hc.and hh)
  refine ⟨m+n, ‖b‖ / 2, R/2, by omega, by positivity, by positivity, ?_⟩
  intro r hr hR' u hu
  have hg : ball (0:ℂ) (2*r) ⊆ ball 0 R := ball_subset_ball (by linarith : 2*r ≤ R)
  let B : ℂ := r^m • (b * (r:ℂ)^n)
  have hB : ‖B‖ = ‖b‖ * r^(m+n) := by
    unfold B
    simp only [norm_smul, norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le,pow_add]
    ring
  refine winding hn hr (norm_pos_iff.mp (by rw [hB]; positivity : 0 < ‖B‖))
    (fun z hz => (hS (hg hz)).1.continuousWithinAt) ?_
  intro t
  have ht : ‖r • phase t‖ = r := by
    rw [norm_smul,phase_norm,Real.norm_of_nonneg hr.le,mul_one]
  have hz : r • phase t ∈ ball (0:ℂ) R := by
    rw [mem_ball, dist_zero_right,ht]
    linarith
  have he := (hS hz).2
  rw [ht] at he
  have hi : B * phase (n*t) = r^m • (b * (r • phase t)^n) := by
    unfold B
    rw [← phase_power]
    simp only [Complex.real_smul, mul_pow]
    ring
  rw [hi,sub_right_comm,hB]
  exact (norm_sub_le _ _).trans_lt (by linarith only [hu,he])

end TruthMines.Results.OpenErnstMap
end

module

public import TruthMines.Results.OpenErnstMap.Profile
public import TruthMines.Results.OpenErnstMap.Normal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

open TruthMines.Core.Analysis.VanishingOrder

namespace TruthMines.Results.OpenErnstMap

/-! # Both signs on the horizontal disk at a fixed power scale -/

open Metric

def TwoSigns (F : Plane → ℂ) (n : ℕ) :=
  ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∃ v ∈ ball (0:Plane) (M*r), ∃ w ∈ ball (0:Plane) (M*r),
      (F v).im < -(δ * r^n) ∧ δ * r^n < (F w).im

variable {g : Sym2Field4} {U : Set Vec4} {ψ : Scalar} {p : Vec4} {Z : Height}
  {k : ℕ} {a b e : ℂ} {d : ℝ}

theorem signs_from_profile {F : Plane → ℂ} (hk : 0 < k) (ha : 0 < a.im)
    (hb : b ≠ 0) (hd : d ≠ 0) (hr : Order (k+2+1)
      (fun w => F w - profile b e k d (lin a w))) :
    TwoSigns F (k+2) := by
  obtain ⟨x,hx⟩ := profile_sign hk hb hd e (show (-1:ℝ) ≠ 0 by norm_num)
  obtain ⟨y,hy⟩ := profile_sign hk hb hd e one_ne_zero
  rw [neg_one_mul,neg_pos] at hx
  rw [one_mul] at hy
  let A := profile b e k d
  let δ := min (-(A x).im) (A y).im / 3
  have hδ : 0 < δ := by
    have h1 : 0 < -(A x).im := neg_pos.mpr hx
    have h2 : 0 < (A y).im := hy
    unfold δ
    positivity
  let M := max ‖inverse a x‖ ‖inverse a y‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hi (z : ℂ) :
      ∀ᶠ r in 𝓝[>] (0:ℝ), |(F (inverse a (r • z))).im - r^(k+2) * (A z).im| ≤ δ*r^(k+2) := by
    have hv : Tendsto (fun r : ℝ => r • z) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_smul] using
        ((continuous_id.smul continuous_const).continuousWithinAt
          (s := Ioi 0) (x := (0:ℝ)) (f := fun r : ℝ => r • z)).tendsto
    let C := ‖z‖^(k+2) + 1
    have hc : 0 < C := by unfold C; positivity
    filter_upwards [hv.eventually (scaled_small hr a (div_pos hδ hc)),self_mem_nhdsWithin]
      with r he hg
    have hp : 0 < r := hg
    rw [right_inv ha,profile_scale _ _ _ _ _ hp.le,norm_smul,
      Real.norm_of_nonneg hp.le,mul_pow] at he
    have ht := (Complex.abs_im_le_norm _).trans he
    rw [Complex.sub_im,show r^(k+2) • profile b e k d z = ((r^(k+2):ℝ) : ℂ) * profile b e k d z from Complex.real_smul,
      Complex.mul_im,Complex.ofReal_im,
      Complex.ofReal_re, zero_mul,add_zero] at ht
    apply ht.trans
    have hh : ‖z‖ ^ (k+2) ≤ C := le_add_of_nonneg_right zero_le_one
    rw [mul_left_comm, mul_comm δ]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hh (div_pos hδ hc).le).trans
        (div_mul_cancel₀ δ hc.ne').le) (by positivity)
  have hm (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖inverse a z‖ < M) :
      inverse a (r • z) ∈ ball (0:Plane) (M*r) := by
    rw [mem_ball,dist_zero_right,map_smul,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_lt_mul_of_pos_right hz hr
  refine ⟨M,δ,hM,hδ,?_⟩
  filter_upwards [hi x,hi y,self_mem_nhdsWithin] with r hr hs hp
  have hp' : 0 < r := hp
  refine ⟨_,hm r hp' x (by unfold M; exact lt_add_of_le_of_pos (le_max_left _ _) one_pos),
    _,hm r hp' y (by unfold M; exact lt_add_of_le_of_pos (le_max_right _ _) one_pos),
    ?_,?_⟩
  · have hj : (A x).im < -(2*δ) := by
      unfold δ at *
      linarith [min_le_left (-(A x).im) (A y).im]
    linarith only [(abs_le.mp hr).2,mul_lt_mul_of_pos_left hj (pow_pos hp' (k+2))]
  · have hj : 2*δ < (A y).im := by
      unfold δ at *
      linarith [min_le_right (-(A x).im) (A y).im]
    linarith only [(abs_le.mp hs).1,mul_lt_mul_of_pos_left hj (pow_pos hp' (k+2))]

theorem Late.two_signs (h : Late g U ψ p Z k) (ht : Xd g 3 p ≠ 0) :
    TwoSigns (restriction g ψ p Z) (k+2) := by
  obtain ⟨b,hb,hw⟩ := h.vertical_term
  let a := symb g p
  let F := restriction g ψ p Z
  let l := weight g p * Xd g 3 p
  let d := multiplier a k l
  let Q := correction a b k d
  have hs : ContDiff ℝ ∞ Q := correction_smooth _ _ _ _
  have ha : 0 < a.im := h.base.scale_pos
  have hd : d ≠ 0 := div_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (weight_pos h.toStationary h.base).ne' ht)) (by positivity)
  have hv : Order (k+2) (cr a (fun w => F w - Q w)) := by
    refine (h.source hw).congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [h.slice_smoothness] with w he
    rw [cr_sub (he.differentiableAt (by simp)) (hs.differentiable (by simp) _),
      show cr a Q w = _ from correction_cr ha b k l w]
  obtain ⟨e,he⟩ := leading (h.slice_smoothness.mono fun _ hu =>
    hu.sub hs.contDiffAt) (h.delayed.sub (correction_order a b k d)) hv
  apply signs_from_profile (e := e) h.positive ha hb hd
  refine he.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with w
  rw [← profile_identity,sub_sub]

end TruthMines.Results.OpenErnstMap
end

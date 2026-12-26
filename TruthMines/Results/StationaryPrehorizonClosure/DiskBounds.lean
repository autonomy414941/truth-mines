module

public import TruthMines.Results.StationaryPrehorizonClosure.DiskLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.StationaryPrehorizonClosure

/-! # Uniform bounds in the two disk equations -/

section Estimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem correction_bound {x : E} {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hx : ‖x‖ ≤ a * d)
    (z : ℂ) (b c : E) :
    ‖x + z.re • b + z.im • c‖ ≤ (a + ‖b‖ + ‖c‖) * (d + ‖z‖) := by
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg b)
  have h2 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg c)
  nlinarith only [hx, h1, h2, mul_nonneg ha (norm_nonneg z),
    mul_nonneg hd (norm_nonneg b), mul_nonneg hd (norm_nonneg c)]

theorem perp_bound {v : Plane} {z : ℂ} {a : ℝ} (he : z.re = v.2 * a)
    (hi : z.im = -v.1 * a) : ‖z‖ ≤ ‖v‖ * (2 * ‖a‖) := by
  have h1 : |v.1| ≤ ‖v‖ := norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := norm_snd_le v
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [he, hi, abs_mul, abs_mul, abs_neg, Real.norm_eq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right h1 (abs_nonneg a),
    mul_le_mul_of_nonneg_right h2 (abs_nonneg a)]

end Estimates

variable {g : Sym2Field4} {U : Set Vec4} {Z : Height} {p : Vec4}
    {k : ℝ} {y : Domain}

def firstCost (g : Sym2Field4) (a : ℝ) (b : Base) :=
  a + ‖vertical g b‖ + ‖adjusted g b‖

def secondCost (g : Sym2Field4) (a : ℝ) (p : Vec4) :=
  2 * (a + ‖part 2 (A g 2) p‖ + ‖part 2 (A g 1) p‖)

theorem curl_bound {a : ℝ} (ha : 0 ≤ a)
    (hc : ‖curvature g (center Z y).2‖ ≤ a * ‖(onDisk g Z).u y‖) :
    2 * ‖diskCurl g y.1.2 (heightAt Z y.1.2) y.2‖ ≤
    secondCost g a (center Z y).2 * (‖(onDisk g Z).u y‖ + ‖(onDisk g Z).z y‖) := by
  have hh := correction_bound ha (norm_nonneg _) hc ((onDisk g Z).z y)
    (part 2 (A g 2) (center Z y).2) (-(part 2 (A g 1) (center Z y).2))
  rw [norm_neg, smul_neg, ← sub_eq_add_neg] at hh
  rw [secondCost, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

namespace Stationary
variable (h : Stationary g U)
include h

theorem continuous_cost (hr : Regular g U p) (a b k : ℝ) :
    ContinuousAt (fun u : Base => max (firstCost g a u) (secondCost g b u.2)) (k,p) := by
  have hv := h.continuous_vertical hr k
  have h1 := at_snd (k := k) (h.smoothShift hr).continuousAt
  have h2 := at_snd (k := k) (h.smoothScale hr).continuousAt
  have hw : ContinuousAt (adjusted g) (k,p) :=
    (h1.smul hv).add (h2.smul (rot.continuous.continuousAt.comp hv))
  have hc := at_snd (k := k) (continuousPart (h.smoothA hr 2) 2)
  have hd := at_snd (k := k) (continuousPart (h.smoothA hr 1) 2)
  exact ((continuousAt_const.add hv.norm).add hw.norm).max
    (continuousAt_const.mul ((continuousAt_const.add hc.norm).add hd.norm))

theorem disk_tests (hz : IsLift (A g 1) (A g 2) p Z) (hr : Regular g U p) (k : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 ((k,p),(0 : Plane)), (onDisk g Z).Tests K y := by
  obtain ⟨a, ha, hA⟩ := (h.boundSystem hr k).exists_pos
  obtain ⟨b, hb, hB⟩ := (h.boundCurvature hr k).exists_pos
  let cost := fun u : Base => max (firstCost g a u) (secondCost g b u.2)
  obtain ⟨K, hK⟩ := exists_gt (max 0 (cost (k,p)))
  have hp := (le_max_left _ _).trans_lt hK
  have hc : ∀ᶠ x in 𝓝 (k,p), cost x < K :=
    (h.continuous_cost hr a b k).eventually (gt_mem_nhds ((le_max_right _ _).trans_lt hK))
  have ht := hz.center_tendsto k
  have hv : Tendsto pick (𝓝 ((k,p),(0 : Plane))) (𝓝 (p,(0 : Plane))) :=
    smooth_pick.continuous.tendsto _
  refine ⟨K, hp, ?_⟩
  filter_upwards [hv.eventually hz.smooth, ht.eventually (h.base_nhds hr k),
    h.second_eq hz hr k, ht.eventually hc, ht.eventually hA.bound, ht.eventually hB.bound]
    with y hy hr' hz' hk h1 h2
  have hl := max_le_iff.mp hk.le
  have hnn := add_nonneg (norm_nonneg ((onDisk g Z).u y)) (norm_nonneg ((onDisk g Z).z y))
  constructor
  · rw [h.first_eq hy hr']
    exact (correction_bound ha.le (norm_nonneg _) h1 _ _ _).trans
      (mul_le_mul_of_nonneg_right hl.1 hnn)
  · refine (perp_bound (v := y.2) hz'.1 hz'.2).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((curl_bound (Z := Z) (y := y) hb.le h2).trans (mul_le_mul_of_nonneg_right hl.2 hnn))
      (norm_nonneg _)

end Stationary
end TruthMines.Results.StationaryPrehorizonClosure

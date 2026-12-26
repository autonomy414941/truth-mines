/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpOpticalEscape.Statement
import TruthMines.Results.SharpOpticalEscape.Bound
import TruthMines.Results.SharpOpticalEscape.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Set Real Filter Topology
open scoped ContDiff
namespace TruthMines.Results.SharpOpticalEscape

private theorem examples {t : ℝ} (ht : t ∈ Ioo (π / 2) π) {z : ℝ}
    (hz : z < optimum t) :
    ∃ g : Strip, g.Ray ∧ g.RicPos ∧ g.total < budget t ∧ z < g.acceleration := by
  have hti := Ioo_subset_Ico_self ht
  have ht0 := pos_theta hti
  have hD := pos_D hti
  have hR := pos_R hti
  have hp := pos_scale ht
  have hB : 0 < budget t := mul_pos hp hR
  have ho : 0 < optimum t := add_pos ht0 (mul_pos hp hD)
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt
    (show (0:ℝ) < 1 from zero_lt_one) (show z / optimum t < 1 by
      rw [div_lt_one ho]
      exact hz))
  have hr0 := lt_of_le_of_lt (le_max_left _ _) hr
  have hz' : z < r * optimum t := (div_lt_iff₀ ho).mp
    (lt_of_le_of_lt (le_max_right _ _) hr)
  let d := r*t
  let a := r*scale t * sin t ^ 2
  let b := r*scale t * D t
  have hs : ∀ s ∈ Icc (0:ℝ) 1, sin (t - d*s) ≠ 0 := by
    intro s h
    have hd : 0 < d := mul_pos hr0 ht0
    have hd' : d < t := mul_lt_of_lt_one_left ht0 hr'
    have hs0 := mul_le_of_le_one_right hd.le h.2
    have hs1 := mul_nonneg hd.le h.1
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2])).ne'
  have ha : wave t d 0 = a := by
    have hsin := (pos_sin hti).ne'
    simp only [wave, d, a, scale, mul_zero, sub_zero]
    field_simp
  have hf : a ^ 2 + b ^ 2 = (r*budget t) ^ 2 := by
    have h2 : R t ^ 2 = (sin t ^ 2)^2 + D t ^ 2 := sq_sqrt (by positivity)
    unfold a b budget
    rw [mul_pow r (scale t * R t), mul_pow (scale t), h2]
    ring
  obtain ⟨g,hg,hg',hc,he⟩ := concentrate hs ha (mul_pos hr0 hB) hf
    (mul_lt_of_lt_one_left hB hr')
  refine ⟨g,hg,hg',hc,?_⟩
  rw [he]
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold optimum at hz'
  unfold d b
  linarith

private theorem zero_examples {z : ℝ} (hz : z < π / 2) :
    ∃ g : Strip, g.Ray ∧ g.RicNonneg ∧ g.total = 0 ∧ z < g.acceleration := by
  obtain ⟨d,hd,hd'⟩ := exists_between (max_lt (by linarith [pi_pos] : (0:ℝ) < π/2) hz)
  have hd0 := lt_of_le_of_lt (le_max_left _ _) hd
  have hsin (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : sin (π/2 - d*s) ≠ 0 := by
    have hds := mul_le_of_le_one_right hd0.le h.2
    have hdsp := mul_nonneg hd0.le h.1
    exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])).ne'
  have hs (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      ∀ᶠ x in 𝓝 s, ContDiffAt ℝ ∞ (lapse (π/2) d 0 1) x := by
    have hc := (show ContinuousAt (fun x => sin (π/2-d*x)) s by fun_prop).eventually_ne
      (hsin s h)
    exact hc.mono fun _ hx => (smooth_profiles (a := 0) (b := 0) (F := 0)
      (H := 0) (e := 1) hx).1
  have h0 : deriv (lapse (π/2) d 0 1) 0 = 0 := by
    rw [slope_lapse zero_lt_one (hsin 0 (left_mem_Icc.mpr zero_le_one))]
    simp [wave]
  have hu (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :
      deriv (deriv (lapse (π/2) d 0 1)) s + deriv (lapse (π/2) d 0 1) s ^ 2 + d ^ 2 = 0 := by
    simpa [bend,perturb,side] using
      lapse_hessian (a := 0) (b := 0) zero_lt_one (hsin s h)
  obtain ⟨g,hg,hr,hk,ha⟩ := realize_zero hs h0 hu
  refine ⟨g,hg,hr,hk,?_⟩
  rw [ha,abs_of_pos hd0]
  exact lt_of_le_of_lt (le_max_right _ _) hd

/-- Sharp initial logarithmic lapse-gradient estimate from one level-tangent
optical ray and the integrated curvature of the spatial metric. -/
public theorem sharp_optical_escape : Claim.sharp_optical_escape := by
  refine ⟨covers, fun t ht => ⟨fun g h hr => upper g h hr ht,?_⟩⟩
  intro z hz
  rcases ht.1.eq_or_lt with h|h
  · subst t
    have hl : budget (π/2) = 0 := by simp [budget,scale]
    have ho : optimum (π/2) = π/2 := by simp [optimum,scale]
    obtain ⟨g,hg,hr,hk,ha⟩ := zero_examples (hz.trans_eq ho)
    exact ⟨g,hg,hr,by rw [hl,hk],ha,fun h => (lt_irrefl _ (h.trans_eq hl)).elim⟩
  obtain ⟨g,hg,hr,hk,ha⟩ := examples ⟨h,ht.2⟩ hz
  refine ⟨g,hg,?_,hk.le,ha,fun _ => ⟨hr,hk⟩⟩
  intro s hs
  obtain ⟨h1,h2,h3,h4⟩ := hr s hs
  exact ⟨h1.le,h2.le,h3.le,h4.le⟩

end TruthMines.Results.SharpOpticalEscape

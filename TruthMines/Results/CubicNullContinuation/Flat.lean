/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.CubicNullContinuation.Average
public import TruthMines.Results.CubicNullContinuation.Flux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set Filter Topology
namespace TruthMines.Results.CubicNullContinuation

/-- Vanishing on the known open side. Smoothness is part of the field type. -/
def Flat (u : Profile) : Prop := ∀ p : Point, p.1 < 0 → ev p u = 0

theorem Flat.diff {u : Profile} (h : Flat u) (v : Point) : Flat (diff v u) := by
  intro p hp
  have he : u.val =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := by
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hp)] with q hq
    exact h q hq
  change fderiv ℝ u.val p v = 0
  rw [he.fderiv_eq, fderiv_const_apply]
  rfl

theorem Flat.avg_zero {u : Profile} (h : Flat u) : avg 0 u = 0 := by
  have hc : IsClosed {r : ℝ | avg r u = 0} := isClosed_eq
    (continuous_iff_continuousAt.mpr fun r => (avg_dr u r).continuousAt) continuous_const
  have he : Iio (0:ℝ) ⊆ {r : ℝ | avg r u = 0} := by
    intro r hr
    exact le_antisymm (avg_nonpos (fun x y => (h (r,x,y) hr).le))
      (avg_nonneg (fun x y => (h (r,x,y) hr).ge))
  exact closure_minimal he hc (show (0:ℝ) ∈ closure (Iio 0) by simp)

/-- Control to arbitrary order from vanishing on one side, with a radius
allowed to depend on the order. -/
theorem avg_flat_order (n : ℕ) (u : Profile) (h : Flat u) :
    ∃ b : ℝ, 0 < b ∧ ∀ r ∈ Icc (0:ℝ) b, avg r u ≤ r^n := by
  induction n generalizing u with
  | zero =>
    have hl : 0 < (1:ℝ) := zero_lt_one
    have he := (avg_dr u 0).continuousAt.eventually
      (gt_mem_nhds (show avg 0 u < 1 by rw [h.avg_zero]; exact hl))
    obtain ⟨b, hb, hf⟩ := Metric.eventually_nhds_iff.mp he
    refine ⟨b/2, by positivity, ?_⟩
    intro r hr
    rw [pow_zero]
    have hd : dist r 0 < b := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      linarith [hr.2]
    exact (hf hd).le
  | succ n ih =>
    obtain ⟨b,hb,hb'⟩ := ih (dr u) (h.diff er)
    refine ⟨b,hb,?_⟩
    let f := fun r : ℝ => avg r u - r^(n+1)
    have hD (r : ℝ) : HasDerivAt f (avg r (dr u) - ((n:ℝ)+1)*r^n) r := by
      simpa using! (avg_dr u r).sub ((hasDerivAt_id' r).pow (n+1))
    have ha : AntitoneOn f (Icc 0 b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun r _ => (hD r).continuousAt.continuousWithinAt)
        (fun r _ => (hD r).differentiableAt.differentiableWithinAt)
      intro r hr
      rw [(hD r).deriv, sub_nonpos]
      have hh := interior_subset hr
      exact (hb' r hh).trans (le_mul_of_one_le_left
        (pow_nonneg hh.1 _) (by simp))
    intro r hr
    have hh := ha (left_mem_Icc.mpr hb.le) hr hr.1
    simpa [f, h.avg_zero, sub_nonpos] using hh

/-- The integrated flux can have no positive values if its rescaling is
nonincreasing and all its jets vanish on the initial slice. -/
theorem avg_ode (F : Profile) (n : ℕ) (h : Flat F) {R : ℝ} (hR : 0 < R)
    (hD : ∀ r ∈ Ioc (0:ℝ) R, r * avg r (dr F) ≤ ((n:ℝ)+1) * avg r F) :
    avg R F ≤ 0 := by
  let f := fun r : ℝ => avg r F / r^(n+1)
  have hder (r : ℝ) (hr : 0 < r) :
      HasDerivAt f ((avg r (dr F)*r^(n+1)-avg r F*(((n:ℝ)+1)*r^n))/(r^(n+1))^2) r := by
    simpa using! (avg_dr F r).div ((hasDerivAt_id' r).pow (n+1)) (pow_ne_zero _ hr.ne')
  have ha : AntitoneOn f (Ioc 0 R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun r hr => (hder r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => (hder r (interior_subset hr).1).differentiableAt.differentiableWithinAt)
    intro r hr
    have hh := interior_subset hr
    rw [(hder r hh.1).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hpos := hh.1
    linear_combination r^n * (hD r hh)
  obtain ⟨b,hb,hb'⟩ := avg_flat_order (n+1+1) F h
  by_contra! hp
  have hpos : 0 < f R := div_pos hp (by positivity)
  let r := min (min R b) (f R / 2)
  have hr : 0 < r := by unfold r; positivity
  have h1 : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : r ≤ f R/2 := min_le_right _ _
  have h4 := ha ⟨hr,h1⟩ ⟨hR,le_rfl⟩ h1
  have h5 : f r ≤ r := by
    apply (div_le_iff₀ (by positivity : 0 < r^(n+1))).2
    simpa only [pow_succ _ (n+1), mul_comm _ r] using hb' r ⟨hr.le,h2⟩
  linarith

theorem flux_nonpos (F X Y : Profile) {R : ℝ} (hR : 0 < R)
    (h : Flat F) (n : ℕ) (hD : ∀ p : Point, 0 < p.1 → p.1 ≤ R →
      divAt n p F X Y ≤ 0) : avg R F ≤ 0 := by
  apply avg_ode F (2*n+2) h hR
  intro r hr
  have hp : avg r (radial * dr F - cst (2*(n:ℝ)+3)*F + dx X + dy Y) ≤ 0 := by
    apply avg_nonpos
    intro x y
    simpa only [divAt, map_add, map_sub, map_mul, ev_radial, ev_cst] using
      hD (r,x,y) hr.1 hr.2
  simp only [map_add, map_sub, avg_dx, avg_dy, avg_radial, avg_cst, add_zero] at hp
  push_cast
  linarith

end TruthMines.Results.CubicNullContinuation

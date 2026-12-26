/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.LogarithmicWaveContinuation.Coefficients
public import TruthMines.Results.LogarithmicWaveContinuation.Criterion
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Set Filter Topology Real MeasureTheory
namespace TruthMines.Results.LogarithmicWaveContinuation
open CubicNullContinuation

variable {n l : ℕ} {g : Matrix2} {v w : Profile} {u : Fin n → Profile}
  {z : Fin l → Profile} {C R m r : ℝ}

def rate (m : ℝ) (u : Fin n → Profile) (z : Fin l → Profile) (r : ℝ) :=
  3*m * avg r (total u z)

def pastEnergy (m : ℝ) (u : Fin n → Profile) (z : Fin l → Profile) (r : ℝ) :=
  ∫ t in (0:ℝ)..r, rate m u z t

theorem rate_nonneg (hm : 1 ≤ m) (u : Fin n → Profile) (z : Fin l → Profile) (r : ℝ) :
    0 ≤ rate m u z r := mul_nonneg (by linarith)
  (avg_nonneg fun _ _ => total_nonneg _ _ _)

theorem past_deriv (m : ℝ) (u : Fin n → Profile) (z : Fin l → Profile) (r : ℝ) :
    HasDerivAt (pastEnergy m u z) (rate m u z r) r := by
  have hc : Continuous (rate m u z) := continuous_const.mul
    (continuous_iff_continuousAt.mpr fun t => (avg_dr (total u z) t).continuousAt)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Data on the common positive collar, before shortening it to absorb the
accumulated error. -/
structure Strip (g : Matrix2) (v w : Profile) (u : Fin n → Profile) (z : Fin l → Profile)
    (m R : ℝ) : Prop where
  large : 1 ≤ m
  flatU : ∀ i, Flat (u i)
  flatZ : ∀ j, Flat (z j)
  bound : ∀ p : Point, p.1 ∈ Ioo 0 R →
    |ev p (source g u)| ≤ 3*m * ev p (total u z) ∧
    ev p (carried v w z) ≤ 3*m * ev p (total u z) ∧
    ev p (squares (wave g ∘ u)) ≤ 3*m * ev p (total u z)
  reg : ∀ p : Point, p.1 ∈ Ioo 0 R → Regular g v w p m

theorem Strip.paid (h : Strip g v w u z m R) (hr : r ∈ Ioo 0 R) :
    |avg r (difference g u)| ≤ pastEnergy m u z r ∧
    avg r (squares z) ≤ pastEnergy m u z r := by
  have h0 : pastEnergy m u z 0 = 0 := by simp [pastEnergy]
  have he := (difference_flat g h.flatU).avg_zero
  have hz := (squares_flat h.flatZ).avg_zero
  have hi {t : ℝ} (ht : t ∈ Ioo 0 r) : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans hr.2⟩
  have hd (t : ℝ) := avg_dr (difference g u) t
  have hm (t : ℝ) (ht : t ∈ Ioo 0 r) :
      |avg t (dr (difference g u))| ≤ rate m u z t := by
    rw [change_difference, rate, ← avg_cst, abs_le]
    constructor
    · rw [← map_neg]
      apply avg_mono
      intro x y
      rw [map_neg, map_mul, ev_cst]
      exact (abs_le.mp (h.bound (t,x,y) (hi ht)).1).1
    · apply avg_mono
      intro x y
      rw [map_mul, ev_cst]
      exact (abs_le.mp (h.bound (t,x,y) (hi ht)).1).2
  have h1 := compare hr.1 hd (past_deriv m u z) (fun t ht => (abs_le.mp (hm t ht)).2)
  have h2 := compare hr.1 (fun t => (hd t).neg) (past_deriv m u z)
    (fun t ht => neg_le.mp (abs_le.mp (hm t ht)).1)
  have h3 := compare hr.1 (avg_dr (squares z)) (past_deriv m u z) (fun t ht => by
    rw [change_transport v w, rate, ← avg_cst]
    apply avg_mono
    intro x y
    rw [map_mul, ev_cst]
    exact (h.bound (t,x,y) (hi ht)).2.1)
  simp only [Pi.neg_apply, he, hz, h0, neg_zero, sub_zero] at h1 h2 h3
  exact ⟨abs_le.mpr ⟨neg_le.mp h2, h1⟩, h3⟩

def factor (m : ℝ) : ℝ := 3*m*(1+m+2*m^3)

theorem factor_ge (hm : 1 ≤ m) : m ≤ factor m := by
  have hm0 : 0 < m := by linarith
  unfold factor
  linarith [show 0 ≤ m^2 by positivity, show 0 ≤ m^4 by positivity]

private theorem total_control {K H X Y Z B : ℝ} (hm : 1 ≤ m)
    (hk : 0 ≤ K) (hh : 0 ≤ H) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (he : X ≤ m*(K+B) + 2*m^3*Y) (hb : Z ≤ B) :
    3*m * (H+K+X+Y+Z) ≤ factor m * (K+H+Y+B) := by
  have hm0 : 0 < m := by linarith
  have hp : 0 ≤ B := hz.trans hb
  rw [factor, mul_assoc (3*m)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [he,hb,show 0 ≤ m*(H+Y) by positivity, show 0 ≤ m^3*(H+K+B) by positivity]

theorem Strip.cost (h : Strip g v w u z m R) (hr : r ∈ Ioo 0 R) :
    rate m u z r ≤ factor m * (avg r (squares (dr ∘ u)) + avg r (squares u) +
      avg r (squares (dy ∘ u)) + pastEnergy m u z r) := by
  have hx : avg r (squares (dx ∘ u)) ≤ m*avg r (∑ i, form g (u i)) +
      2*m^3*avg r (squares (dy ∘ u)) := by
    rw [← avg_cst, ← avg_cst, ← map_add]
    apply avg_mono
    intro x y
    simpa only [map_add, map_mul, ev_cst] using good_direction (h.reg (r,x,y) hr) u
  obtain ⟨he,hz⟩ := h.paid hr
  have hd := (abs_le.mp he).1
  rw [difference, map_sub] at hd
  simp only [rate, total, map_add]
  apply total_control h.large (mean_nonneg _ _) (mean_nonneg _ _) (mean_nonneg _ _)
    (mean_nonneg _ _) _ hz
  linarith only [hx, mul_le_mul_of_nonneg_left hd (show 0 ≤ m by linarith [h.large])]

private theorem young_work (g : Matrix2) (u : Fin n → Profile) (t r : ℝ) :
    0 ≤ avg r (squares (wave g ∘ u)) + t * avg r (work g u) + t^2 * avg r (squares u) := by
  rw [← avg_cst, ← avg_cst, ← map_add, ← map_add]
  apply avg_nonneg
  intro x y
  simp only [map_add, map_mul, ev_cst, eval_squares, work, map_sum, Function.comp_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro i _
  linear_combination sq_nonneg
    (ev (r,x,y) (wave g (u i)) + t*ev (r,x,y) (u i))

theorem Strip.gain (h : Strip g v w u z m R) (hr : r ∈ Ioo 0 R) (t : ℝ) (ht : 1 ≤ t) :
    (4*t-1)*avg r (squares (dr ∘ u)) - 3*t*pastEnergy m u z r - avg r (squares u) -
      avg r (squares (dy ∘ u)) - factor m*t^2*avg r (squares u) ≤
        t*avg r (dr (dr (squares u))) := by
  have hw : avg r (squares (wave g ∘ u)) ≤ rate m u z r := by
    rw [rate, ← avg_cst]
    apply avg_mono
    intro x y
    rw [map_mul, ev_cst]
    exact (h.bound (r,x,y) hr).2.2
  have hC : 0 < factor m := lt_of_lt_of_le (by linarith [h.large] : 0 < m) (factor_ge h.large)
  have hy : 0 ≤ avg r (squares (dr ∘ u)) + avg r (squares u) + avg r (squares (dy ∘ u)) +
      pastEnergy m u z r + t * avg r (work g u) + factor m*t^2*avg r (squares u) := by
    apply nonneg_of_mul_nonneg_right _ hC
    linarith only [young_work g u (factor m * t) r, hw.trans (h.cost hr)]
  have he := (h.paid hr).1
  have ht0 : 0 ≤ t := by linarith
  rw [acceleration g]
  linarith only [hy, mul_le_mul_of_nonneg_left (abs_le.mp he).2 ht0,
    le_mul_of_one_le_left ((abs_nonneg _).trans he) ht]

end TruthMines.Results.LogarithmicWaveContinuation

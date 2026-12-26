module

public import TruthMines.Results.WeakStationaryEnd.ODE
public import TruthMines.Results.WeakStationaryEnd.Uniform
public import TruthMines.Results.StationaryPrehorizonClosure.Pullback
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure

namespace TruthMines.Results.WeakStationaryEnd

/-! # A complete horizontal radial graph in the end

The value at the center is taken sufficiently high that every segment
of the lift avoids the region where the coefficients were modified.
-/

namespace Radial

def point (p : Plane × ℝ) := pt 0 p.1 p.2

lemma point_smooth : ContDiff ℝ ∞ point := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [point, pt, mkVec4] <;> fun_prop

lemma radius_eq (w : Plane × ℝ) :
    radius (point w) = max |w.1.1| (max |w.1.2| |w.2|) := by
  simp [radius, point, pt, mkVec4]

def level (L : ℝ) (w : Plane × ℝ) :=
  (w.1.1 ^ 2 + w.1.2 ^ 2 + w.2 ^ 2 - 3*L^2) / L^2

lemma level_smooth (L : ℝ) : ContDiff ℝ ∞ (level L) := by
  unfold level
  fun_prop

variable {L : ℝ} (hl : 0 < L)
include hl

lemma level_neg {w : Plane × ℝ} (hw : radius (point w) < L) : level L w < 0 := by
  simp only [radius_eq, max_lt_iff] at hw
  have hh {x : ℝ} (hx : |x| < L) : x ^ 2 < L ^ 2 := by
    simpa using pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  exact div_neg_of_neg_of_pos (by linarith [hh hw.1, hh hw.2.1, hh hw.2.2]) (by positivity)

lemma level_pos {w : Plane × ℝ} (hw : 2*L ≤ radius (point w)) : 1 ≤ level L w := by
  simp only [radius_eq, le_max_iff] at hw
  have hh {x : ℝ} (hx : 2*L ≤ |x|) : (2*L) ^ 2 ≤ x ^ 2 := by
    simpa using pow_le_pow_left₀ (by positivity) hx 2
  unfold level
  rw [le_div_iff₀ (by positivity)]
  rcases hw with hx | hx | hx <;>
    linarith [hh hx, sq_nonneg w.1.1, sq_nonneg w.1.2, sq_nonneg w.2]

def cut (L : ℝ) (f : Scalar) (w : Plane × ℝ) := smoothTransition (level L w) * f (point w)

lemma cut_off {w : Plane × ℝ} (hw : radius (point w) < L) (f : Scalar) :
    cut L f =ᶠ[𝓝 w] fun _ => 0 := by
  filter_upwards [(level_smooth L).continuous.continuousAt.eventually
    (gt_mem_nhds (level_neg hl hw))] with p hp
  rw [cut, smoothTransition.zero_of_nonpos hp.le, zero_mul]

lemma cut_eq {w : Plane × ℝ} (hw : 2*L ≤ radius (point w)) (f : Scalar) :
    cut L f w = f (point w) := by
  rw [cut, smoothTransition.one_of_one_le (level_pos hl hw), one_mul]

lemma cut_control {f : Scalar}
    (hf : ∀ p : Vec4, L ≤ radius p → ContDiffAt ℝ ∞ f p ∧ |f p| < 1/8) :
    ContDiff ℝ ∞ (cut L f) ∧ ∀ p, |cut L f p| ≤ 1/8 := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    rcases lt_or_ge (radius (point p)) L with hp | hp
    · exact contDiffAt_const.congr_of_eventuallyEq (cut_off hl hp f)
    · exact (smoothTransition.contDiff.comp (level_smooth L)).contDiffAt.mul
        ((hf _ hp).1.comp p point_smooth.contDiffAt)
  · intro p
    rcases lt_or_ge (radius (point p)) L with hp | hp
    · rw [(cut_off hl hp f).eq_of_nhds]
      norm_num
    · rw [cut,abs_mul,abs_of_nonneg (smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans
        (hf _ hp).2.le

lemma away {b c : Coeff} {Z : Plane → ℝ} (h : Lift b c (8*L) Z) (w : Plane) :
    2 * L ≤ radius (liftPt 0 Z w) := by
  change 2*L ≤ radius (point (w,Z w))
  rw [radius_eq]
  by_contra! hh
  simp only [max_lt_iff] at hh
  have ha := (abs_le.mp (h.bound w)).1
  linarith [hh.1,hh.2.1,hh.2.2,le_abs_self (Z w)]

end Radial

def loc (Z : Plane → ℝ) := liftPt 0 Z

structure Graph (g : Sym2Field4) (R q : ℝ) (Z : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Z
  reg : ∀ w, Regular g {x | R < radius x} (loc Z w)
  good : ∀ w, ∀ r : ℝ, |r| ≤ 2 * radius (loc Z w) →
    ∀ θ ∈ Icc 0 (2*π), ∀ e, Good g R q r θ (loc Z w) e
  origin : ∀ w, along w Z 0 = w.1 * A g 1 (loc Z 0) + w.2 * A g 2 (loc Z 0)
  direction : ∀ w, along w Z w = w.1 * A g 1 (loc Z w) + w.2 * A g 2 (loc Z w)

open Radial

theorem End.graph {g : Sym2Field4} {a R q : ℝ} (h : End g R a)
    (hq : 0 < q) (hu : q ≤ 1/2) : ∃ Z, Graph g R q Z := by
  obtain ⟨L,hl,hg⟩ := h.good hq hu
  have hk (p) (hp : L ≤ radius p) : Good g R q 0 0 p 0 :=
    hg p hp 0 (by rw [abs_zero]; linarith) 0 ⟨le_rfl,by positivity⟩ 0
  obtain ⟨sb,hb⟩ := cut_control hl (f := A g 1)
    (fun p hp => ⟨h.stat.smoothA (hk p hp).reg _,(hk p hp).first⟩)
  obtain ⟨sc,hc⟩ := cut_control hl (f := A g 2)
    (fun p hp => ⟨h.stat.smoothA (hk p hp).reg _,(hk p hp).second⟩)
  obtain ⟨Z,hZ⟩ := exists_lift ⟨sb,sc,hb,hc⟩ (8*L)
  have hL (w : Plane) : L ≤ radius (loc Z w) :=
    (by linarith : L ≤ 2*L).trans (away hl hZ w)
  have he (i : Ix) (w : Plane) : cut L (A g i) (w,Z w) = A g i (loc Z w) :=
    cut_eq hl (w := (w,Z w)) (away hl hZ w) _
  refine ⟨Z,hZ.smooth,fun w => (hk _ (hL w)).reg, fun w => hg _ (hL w),?_,?_⟩
  · intro w
    rw [along,hZ.origin,he,he]
  · intro w
    rw [along,hZ.direction,he,he]

end TruthMines.Results.WeakStationaryEnd

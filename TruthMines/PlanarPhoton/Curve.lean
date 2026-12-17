import TruthMines.PlanarPhoton.Primitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Simple regular plane curves and their angular kernels

Use a parameter of period one and identify the Euclidean plane with ℂ.
The angular kernel is the derivative in the second parameter of the
argument of the chord. Values at zero chords can be set to zero.
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real

/-- Twice continuously differentiable, regular and injective modulo the period. -/
structure Curve (z : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 2 z
  regular : ∀ t, deriv z t ≠ 0
  periodic : Function.Periodic z 1
  simple : ∀ t s : ℝ, t < s → s < t + 1 → z t ≠ z s

def angle (z : ℝ → ℂ) (t s : ℝ) : ℝ := (deriv z s / (z s - z t)).im

def logChord (z : ℝ → ℂ) (t s : ℝ) : ℝ := Real.log ‖z s - z t‖

abbrev unit : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure unit := by
  constructor
  simp [unit]

namespace Curve

variable {z : ℝ → ℂ} (h : Curve z)
include h

theorem cont : Continuous z := h.smooth.continuous
theorem vel : Continuous (deriv z) := h.smooth.continuous_deriv (by norm_num)
theorem diff (t : ℝ) : HasDerivAt z (deriv z t) t :=
  (h.smooth.differentiable (by norm_num) t).hasDerivAt

theorem periodic_vel : Function.Periodic (deriv z) 1 := by
  intro t
  rw [← deriv_comp_add_const, show (fun x => z (x+1)) = z from funext h.periodic]

theorem periodic_angle (x : ℝ) : Function.Periodic (angle z x) 1 := by
  intro y
  simp only [angle, h.periodic_vel y, h.periodic y]

theorem separated {x y : ℝ} (hd : |y-x| < 1) (hne : x ≠ y) : z x ≠ z y := by
  rcases ne_iff_lt_or_gt.mp hne with e | e
  · exact h.simple _ _ e (by linarith [(abs_lt.mp hd).2])
  · exact (h.simple _ _ e (by linarith [(abs_lt.mp hd).1])).symm

theorem inj : InjOn z (Ioc 0 1) := by
  intro x hx y hy he
  by_contra hn
  exact h.separated (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]) hn he

theorem measurable_angle : Measurable (fun p : ℝ × ℝ => angle z p.1 p.2) :=
  Complex.continuous_im.measurable.comp
    ((h.vel.measurable.comp measurable_snd).div
      ((h.cont.measurable.comp measurable_snd).sub (h.cont.measurable.comp measurable_fst)))

theorem measurable_log : Measurable (fun p : ℝ × ℝ => logChord z p.1 p.2) :=
  ((h.cont.comp continuous_snd).sub (h.cont.comp continuous_fst)).norm.measurable.log

local notation "J" => Icc (-1:ℝ) 2

/-- A uniform first-order Taylor estimate, with the expansion based at either endpoint. -/
theorem remainder :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ J, ∀ y ∈ J,
      ‖z y - z x - (y-x) • deriv z x‖ ≤ M * |y-x| ^ 2 := by
  have hc : ContDiff ℝ 1 (deriv z) := h.smooth.deriv' (n := 1)
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hc.continuous_deriv_one.continuousOn)
  have hn := (norm_nonneg _).trans (hm 0 (by norm_num))
  refine ⟨M, hn, ?_⟩
  intro x hx y hy
  let f (s : ℝ) := z s - s • deriv z x
  have hd (s : ℝ) : HasDerivAt f (deriv z s - deriv z x) s := by
    simpa only [one_smul] using! (h.diff s).sub ((hasDerivAt_id' s).smul_const (deriv z x))
  have hb (s : ℝ) (hs : s ∈ uIcc x y) : ‖deriv z s - deriv z x‖ ≤ M * |y-x| := by
    have e := (convex_Icc (-1:ℝ) 2).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => h.smooth.differentiable_deriv_two t) hm hx (uIcc_subset_Icc hx hy hs)
    rw [Real.norm_eq_abs] at e
    exact e.trans (mul_le_mul_of_nonneg_left (by
      rcases mem_uIcc.mp hs with ⟨l,r⟩ | ⟨l,r⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr l), abs_of_nonneg (sub_nonneg.mpr (l.trans r))]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr r), abs_of_nonpos (sub_nonpos.mpr (l.trans r))]
        linarith) hn)
  have e := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hd s).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rw [show f y - f x = z y - z x - (y-x) • deriv z x by unfold f; module, Real.norm_eq_abs,
    mul_assoc, ← sq] at e
  exact e

theorem lower_chord :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ J, ∀ y ∈ J, |y-x| ≤ 1/2 → c * |y-x| ≤ ‖z y-z x‖ := by
  obtain ⟨M, _, hm⟩ := h.remainder
  let A := (J ×ˢ J) ∩ {p : ℝ × ℝ | |p.2-p.1| ≤ 1/2}
  let f (p : ℝ × ℝ) := max (‖deriv z p.1‖ - M * |p.2-p.1|) ‖z p.2-z p.1‖
  have hc : IsCompact A := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_snd.sub continuous_fst).abs continuous_const)
  have hf : Continuous f := by
    have := h.vel
    have := h.cont
    unfold f
    fun_prop
  obtain ⟨⟨a,b⟩, hab, mn⟩ := hc.exists_isMinOn ⟨(0,0), by norm_num [A]⟩ hf.continuousOn
  refine ⟨f (a,b), ?_, ?_⟩
  · by_cases e : a = b
    · simp [f, e, norm_pos_iff.mpr (h.regular b)]
    · exact lt_of_lt_of_le (norm_pos_iff.mpr
        (sub_ne_zero.mpr (h.separated (lt_of_le_of_lt hab.2 (by norm_num)) e).symm)) (le_max_right _ _)
  · intro x hx y hy hxy
    have le : f (a,b) ≤ f (x,y) := mn ⟨⟨hx,hy⟩,hxy⟩
    refine le_trans (mul_le_mul_of_nonneg_right le (abs_nonneg _)) ?_
    dsimp only [f]
    rw [max_mul_of_nonneg _ _ (abs_nonneg _)]
    apply max_le
    · have h1 := norm_sub_norm_le ((y-x) • deriv z x) (z y-z x)
      rw [norm_smul, Real.norm_eq_abs, norm_sub_rev ((y-x) • deriv z x)] at h1
      nlinarith [hm x hx y hy]
    · exact mul_le_of_le_one_right (norm_nonneg _) (by linarith)

end Curve

end TruthMines.PlanarPhoton

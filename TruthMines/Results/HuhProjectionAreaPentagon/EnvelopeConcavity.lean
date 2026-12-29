/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.HuhProjectionAreaPentagon.EnvelopeArithmetic
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The one-dimensional concavity estimates used by the finite-slab proof. -/

@[expose] public section

open Set MeasureTheory intervalIntegral
open scoped Interval

namespace TruthMines.Results.HuhProjectionAreaPentagon

/-- Ordinary Lebesgue mass on the unit interval. -/
noncomputable def unitMass (f : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, f x

theorem unitMass_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) :
    0 ≤ unitMass f :=
  intervalIntegral.integral_nonneg zero_le_one hf

theorem concave_chord_le {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hax : a ≤ x) (hxb : x ≤ b)
    (hab : a < b) :
    ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b ≤ f x := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hb⟩
  have hw0 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) hd.le
  have hw1 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) hd.le
  have hsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
    field_simp [ne_of_gt hd]
    ring
  have hcomb : (b - x) / (b - a) * a + (x - a) / (b - a) * b = x := by
    field_simp [ne_of_gt hd]
    ring
  simpa only [smul_eq_mul, hcomb] using hf.2 ha' hb' hw0 hw1 hsum

private theorem integral_affine (a b A B : ℝ) :
    (∫ x in a..b, A + B * x) = (b - a) * A + B * ((b ^ 2 - a ^ 2) / 2) := by
  have hA : IntervalIntegrable (fun _ : ℝ => A) volume a b := continuous_const.intervalIntegrable a b
  have hB : IntervalIntegrable (fun x : ℝ => B * x) volume a b :=
    (show Continuous (fun x : ℝ => B * x) by fun_prop).intervalIntegrable a b
  rw [intervalIntegral.integral_add hA hB, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  simp [smul_eq_mul]

/-- Concavity bounds the true integral from below by the area of its chord trapezoid. -/
theorem chord_trapezoid_le_integral {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    (b - a) * ((f a + f b) / 2) ≤ ∫ x in a..b, f x := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · simp
  have hd : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab')
  let slope := (f b - f a) / (b - a)
  let g : ℝ → ℝ := fun x => f a - slope * a + slope * x
  have hg : Continuous g := by fun_prop
  have hfi : IntervalIntegrable f volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hm := intervalIntegral.integral_mono_on hab (hg.intervalIntegrable a b) hfi
    (fun x hx => by
      have heq : g x = (b - x) / (b - a) * f a + (x - a) / (b - a) * f b := by
        dsimp [g, slope]
        field_simp [hd]
        ring
      rw [heq]
      exact concave_chord_le hf ha hb hx.1 hx.2 hab')
  have hgi : (∫ x in a..b, g x) = (b - a) * ((f a + f b) / 2) := by
    change (∫ x in a..b, f a - slope * a + slope * x) = _
    rw [integral_affine]
    dsimp [slope]
    field_simp [hd]
    ring
  rw [hgi] at hm
  exact hm

/-- Every pointwise height of a nonnegative concave function on the unit interval is at
most twice its integral. This includes both boundary endpoints. -/
theorem height_le_twice_mass {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) (hc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t ≤ 2 * unitMass f := by
  have h1 := chord_trapezoid_le_integral hf hc (a := 0) (b := t) le_rfl ht.2 ht.1
  have h2 := chord_trapezoid_le_integral hf hc (a := t) (b := 1) ht.1 le_rfl ht.2
  have hI1 : IntervalIntegrable f volume 0 t :=
    (hc.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hI2 : IntervalIntegrable f volume t 1 :=
    (hc.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
  have ha := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
  have hft := hp 1 ⟨zero_le_one, le_rfl⟩
  have h01 := mul_nonneg ht.1 h0
  have h11 := mul_nonneg (sub_nonneg.mpr ht.2) hft
  unfold unitMass
  nlinarith [h01, h11]

/-- Reflection of a unit-interval concave function, with the same mass. -/
theorem reflect_concave {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun x => f (1 - x)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have heq : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by
    linear_combination hab
  simpa only [smul_eq_mul, heq] using hf.2 hx' hy' ha hb hab

theorem reflect_mass (f : ℝ → ℝ) : unitMass (fun x => f (1 - x)) = unitMass f := by
  unfold unitMass
  rw [intervalIntegral.integral_comp_sub_left]
  norm_num

theorem reflect_continuous {f : ℝ → ℝ} (hc : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x => f (1 - x)) (Icc (0 : ℝ) 1) := by
  apply hc.comp (continuous_const.sub continuous_id).continuousOn
  intro x hx
  change 0 ≤ 1 - x ∧ 1 - x ≤ 1
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The pointwise cap for a nonnegative backward-decaying envelope. -/
noncomputable def envelopeCap (I y : ℝ) : ℝ := min (2 * I) (1 - y)

theorem envelopeCap_concave (I : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (envelopeCap I) := by
  have h : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun y => 1 - y) := by
    exact (concaveOn_const 1 (convex_Icc 0 1)).sub (convexOn_id (convex_Icc 0 1))
  exact (concaveOn_const (2 * I) (convex_Icc 0 1)).inf h

theorem envelopeCap_continuous (I : ℝ) : Continuous (envelopeCap I) := by
  unfold envelopeCap
  fun_prop

/-- Exact capped area on a terminal interval, including the two possible positions of
the crossing of its constant and affine pieces. -/
theorem envelopeCap_integral {I m : ℝ} (hI : 0 ≤ I) (hm : m ∈ Icc (0 : ℝ) 1)
    (hm' : m < 1) :
    (∫ x in m..1, envelopeCap I x) = (1 - m) * envelopePsi I m := by
  have hd : 1 - m ≠ 0 := ne_of_gt (sub_pos.mpr hm')
  unfold envelopePsi
  split_ifs with h
  · have heq : (∫ x in m..1, envelopeCap I x) = ∫ x in m..1, 1 + (-1 : ℝ) * x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hm.2] at hx
      unfold envelopeCap
      rw [min_eq_right (by linarith [hx.1])]
      ring
    rw [heq, integral_affine]
    ring
  · let k := 1 - 2 * I
    have hmk : m ≤ k := (lt_of_not_ge h).le
    have hk1 : k ≤ 1 := by dsimp [k]; linarith
    have hleft : (∫ x in m..k, envelopeCap I x) = (k - m) * (2 * I) := by
      rw [show (∫ x in m..k, envelopeCap I x) = ∫ _ in m..k, 2 * I by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hmk] at hx
        exact min_eq_left (by dsimp [k] at hx; linarith [hx.2])]
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hright : (∫ x in k..1, envelopeCap I x) = (1 - k) ^ 2 / 2 := by
      rw [show (∫ x in k..1, envelopeCap I x) = ∫ x in k..1, 1 + (-1 : ℝ) * x by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hk1] at hx
        unfold envelopeCap
        rw [min_eq_right (by dsimp [k] at hx; linarith [hx.1])]
        ring]
      rw [integral_affine]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((envelopeCap_continuous I).intervalIntegrable m k)
      ((envelopeCap_continuous I).intervalIntegrable k 1), hleft, hright]
    dsimp [k]
    field_simp [hd]
    ring

end TruthMines.Results.HuhProjectionAreaPentagon

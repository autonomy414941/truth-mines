module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTable

/-!
# A one-box criterion without a lower cutoff on the period

For every positive time test the *original* periodic Wilson action at
space side twice that time. The result controls all larger spatial
cubes, their whole physical transfer spectra and arbitrarily long Wilson
partition ratios. The hypothesis is one scalar inequality. No evaluation
of the interacting partition function is asserted here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open IntegerTest
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

variable {N n t L : ℕ} [NeZero n] [NeZero t] [NeZero L] {β q r x : ℝ}

/-- Log excess for aspect ratio two. -/
def seam (N : ℕ) (β : ℝ) (t : ℕ) [NeZero t] : ℝ :=
  Real.log (ratio N β t (2*t) (2*t) (2*t))

theorem input_of_seam (h : seam N β t ≤ r) (hx : Real.exp r ≤ 1+twoMode x) :
    Input N β t x := by
  unfold seam at h
  exact ((Real.log_le_iff_le_exp (ratio_pos _ _ _ _ _ _)).mp h).trans hx

private theorem three_percent :
    Real.exp 0.03 ≤ 1+twoMode (unit 10000000000 152310000) := by
  apply (Real.exp_bound' (x := 0.03) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial, unit, twoMode]

private theorem larger :
    Real.exp 0.0445 ≤ 1+twoMode (unit 10000000000 227669170) := by
  apply (Real.exp_bound' (x := 0.0445) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial, unit, twoMode]

/-- A single log test, valid at *any* positive integer time. -/
theorem all_periods (hβ : 0 ≤ β) (h : seam N β t ≤ 0.03)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0.9842 ≤ q^t) (hL : 2*t ≤ L) :
    Anchor N hβ L q := by
  have hq18 : 0.75 ≤ q^(18*t) := by
    rw [Nat.mul_comm, pow_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 18)
  apply shortFrom1.close (t := t) (by decide) (by norm_num [unit]) hβ hq hq' hq18
  · exact le_trans (by norm_num [unit, base])
      (mul_le_mul_of_nonneg_left hq18 (by norm_num [base]))
  · simpa using hL
  · simpa only [one_mul] using input_of_seam h three_percent

/-- Allow additional scalar errors at the expense of the rate. -/
theorem all_large (hβ : 0 ≤ β) (h : seam N β t ≤ 0.03046)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0.99894 ≤ q^t) (hL : 2*t ≤ L) :
    Anchor N hβ L q := by
  have hq270 : 0.75 ≤ q^(270*t) := by
    rw [Nat.mul_comm, pow_mul]
    exact le_trans (by rw [show 270 = 135*2 by decide, pow_mul]; norm_num)
      (pow_le_pow_left₀ (by norm_num) ht 270)
  have hu : Real.exp 0.03046 ≤ 1+twoMode (unit 10000000000 154722000) := by
    apply (Real.exp_bound' (x := 0.03046) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
    norm_num [Finset.sum_range_succ, Nat.factorial, unit, twoMode]
  apply longFrom1.close (t := t) (by decide) (by norm_num [unit]) hβ hq hq' hq270
  · exact le_trans (by norm_num [unit, base])
      (mul_le_mul_of_nonneg_left hq270 (by norm_num [base]))
  · simpa using hL
  · simpa only [one_mul] using input_of_seam h hu

/-- A larger log threshold at even periods, useful for a mesh of small
boxes. In particular the actual test t = 1 uses a time of two. -/
theorem even_large (hβ : 0 ≤ β) (h : seam N β (2*t) ≤ 0.0445)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0.99788 ≤ q^(2*t)) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L q := by
  have hq270 : 0.75 ≤ q^(270*t) := by
    rw [show 270*t = 2*t*135 by ring, pow_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 135)
  apply longFrom2.close (t := t) (by decide) (by norm_num [unit]) hβ hq hq' hq270
    _ hL (input_of_seam h larger)
  exact le_trans (by norm_num [unit, base]) (mul_le_mul_of_nonneg_left hq270 (by norm_num [base]))

/-- When time is even the smaller threshold gives a much faster
uniform rate. -/
theorem even_fast (hβ : 0 ≤ β) (h : seam N β (2*t) ≤ 0.03)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0.758 ≤ q^(2*t)) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L q := by
  have h0 := input_of_seam h three_percent
  have hr := select hβ (by norm_num [unit] : unit 10000000000 152310000 < 1) h0
  have hs : Seed N hβ (2*t) q := hr.mono <|
    le_trans (by norm_num [unit, base]) (mul_le_mul_of_nonneg_left ht (by norm_num [base]))
  exact hs.anchor hq hq' hL

omit [NeZero t] in
private theorem rate (hr : r*(t:ℝ) ≤ x) :
    1-x ≤ Real.exp (-r)^t := by
  rw [← Real.exp_nat_mul]
  exact le_trans (by linarith only [hr]) (Real.add_one_le_exp _)

/-- A mass in lattice units. The conclusion can also be used for
a varying coupling and time by taking r proportional to the spacing. -/
theorem all_rate (hβ : 0 ≤ β) (h : seam N β t ≤ 0.03)
    (hr : 0 ≤ r) (hrt : r*(t:ℝ) ≤ 0.0158) (hL : 2*t ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply all_periods hβ h (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) _ hL
  exact le_trans (by norm_num) (rate hrt)

theorem even_large_rate (hβ : 0 ≤ β) (h : seam N β (2*t) ≤ 0.0445)
    (hr : 0 ≤ r) (hrt : r*↑(2*t) ≤ 0.00212) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply even_large hβ h (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) _ hL
  exact le_trans (by norm_num) (rate hrt)

theorem even_fast_rate (hβ : 0 ≤ β) (h : seam N β (2*t) ≤ 0.03)
    (hr : 0 ≤ r) (hrt : r*↑(2*t) ≤ 0.276) (hL : 2*(2*t) ≤ L) :
    Anchor N hβ L (Real.exp (-r)) := by
  apply even_fast hβ h (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)) _ hL
  rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  apply (Real.exp_le_exp.mpr (by simpa [mul_comm] using hrt :
    (↑(2*t) : ℝ)*r ≤ 0.276)).trans
  apply (Real.exp_bound' (x := 0.276) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The original partition ratio and the entire physical eigenbasis
are controlled at once. -/
theorem spectrum_and_trace (hβ : 0 ≤ β) (h : seam N β t ≤ 0.03)
    (hr : 0 < r) (hrt : r*(t:ℝ) ≤ 0.0158) (hL : 2*t ≤ L) (hn : L ≤ n) :
    Separated N hβ L L L (Real.exp (-r)) ∧ Real.exp (-r) < 1 ∧
    ratio N β n L L L - 1 ≤ Real.exp (-r*n) := by
  have hx := all_rate hβ h hr.le hrt hL
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
  refine ⟨hx.separated (Real.exp_pos _).le, hq, ?_⟩
  rw [mul_comm, Real.exp_nat_mul]
  exact hx.long (Real.exp_pos _).le hq.le hn

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

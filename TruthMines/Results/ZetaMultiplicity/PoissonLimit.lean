module

public import TruthMines.Results.ZetaMultiplicity.ProbeZeta
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Poisson Comparison and Local Counting Resolution

Probe zeta upper bounds, jet series, tapering, shift estimates, horizontal increments, Poisson kernel comparison, local limit, and double-logarithm resolution.
-/

@[expose] public noncomputable section
/-!
## ProbeZeta
-/

section

/-! # Local zero counts from the logarithmic derivative of the completed zeta function -/


open Complex Filter Metric Set
open scoped Topology Classical

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {N : ℕ} {s : ℂ}

/-- Integrate a test function against the divisor inside the product disk. -/
def tested (m : ℂ → ℤ) (R : ℝ) (u : ℂ → ℝ) : ℝ :=
  ∑ᶠ z, if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0

def diskZeros (R : ℝ) := (mult_finite K (2 * R)).toFinset

theorem mem_diskZeros (R : ℝ) (z : ℂ) :
    z ∈ diskZeros K R ↔ ‖-1 - z‖ ≤ 2 * R ∧ multiplicity K z ≠ 0 :=
  Set.Finite.mem_toFinset _

theorem tested_sum (m : ℂ → ℤ) (R : ℝ) (u : ℂ → ℝ) {S : Finset ℂ}
    (h : ∀ z, ‖-1 - z‖ ≤ 2 * R → m z ≠ 0 → z ∈ S) :
    tested m R u = ∑ z ∈ S, if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0 := by
  refine finsum_eq_sum_of_support_subset _ ?_
  intro z hz
  change (if ‖-1 - z‖ ≤ 2 * R then (m z : ℝ) * u z else 0) ≠ 0 at hz
  by_cases hx : ‖-1 - z‖ ≤ 2 * R
  · exact h z hx (by intro hm; simp [hm] at hz)
  · exact (hz (ite_eq_right hx)).elim

theorem zeta_tested (R : ℝ) (u : ℂ → ℝ) :
    tested (multiplicity K) R u = ∑ z ∈ diskZeros K R, (multiplicity K z : ℝ) * u z := by
  rw [tested_sum _ _ _ (S := diskZeros K R) (fun z hz hm => (mem_diskZeros K R z).mpr ⟨hz, hm⟩)]
  exact Finset.sum_congr rfl fun z hz => ite_eq_left ((mem_diskZeros K R z).mp hz).1

private lemma centered_probe {c : ℝ} (N : ℕ) (hs : 1 < s.re) :
    probe N s (centeredZeta K) c = probe N s poleFactor c + probe N s (completedZeta K) c := by
  have hp (z) (hz : z ∈ sites s) : z.re ≠ 0 ∧ z.re ≠ 1 := by
    rcases sites_outside hs hz with h | h <;> constructor <;> linarith
  have hn (z) (hz : z ∈ sites s) : z ≠ 0 ∧ z ≠ 1 := by
    constructor <;> rintro rfl <;> simpa using hp _ hz
  have he : ∀ z ∈ sites s, centeredZeta K =ᶠ[𝓝 z] poleFactor * completedZeta K := by
    intro z hz
    filter_upwards [eventually_ne_nhds (hn z hz).1, eventually_ne_nhds (hn z hz).2] with t ht hu
    exact centered_eq K ht hu
  rw [probe_congr N he]
  exact probe_mul N (fun z hz => ⟨poleFactor_analytic z, poleFactor_ne (hp z hz).1 (hp z hz).2⟩)
    fun z hz => ⟨completed_analytic K (hn z hz).1 (hn z hz).2,
      (sites_outside hs hz).elim (completed_left_ne K) (completed_right_ne K)⟩

private def correction (z : ℂ) : ℝ :=
  |(multiplicity K z : ℝ) - (vanish (completedZeta K) z : ℝ)|

/-- Two-sided estimate with a uniform pole allowance. The product radius
may depend on all the other parameters. In particular we may take finitely
many estimates on the very same disk, including ones for different fields. -/
theorem tested_probe :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ c : ℝ, |c| ≤ 100 →
      ∀ s : ℂ, 1 < s.re → 2 ≤ |s.im| →
      ∀ᶠ R : ℝ in atTop,
        |tested (multiplicity K) R (fun z => kernel N s z c) - probe N s (completedZeta K) c| ≤ C * N := by
  let P : Finset ℂ := {0, 1}
  let D := ∑ z ∈ P, correction K z
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 + D * 500, by positivity, ?_⟩
  intro N hN c hu s hs ht
  filter_upwards [(centered_strip K).probe_estimate hN hu hs,
    poleFactor_strip.probe_estimate hN hu hs, eventually_ge_atTop (1 : ℝ)] with R hc hp hr
  let T := (centered_strip K).zeros R ∪ poleFactor_strip.zeros R ∪ (diskZeros K R ∪ P)
  have he : P ⊆ T := Finset.subset_union_right.trans Finset.subset_union_right
  have h (z) (hz : z ∈ T) : z ∈ closedBall (-1 : ℂ) (2 * R) ∧ (0 ≤ z.re ∧ z.re ≤ 1) := by
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub]
    simp only [T, Finset.mem_union, (centered_strip K).mem_zeros, poleFactor_strip.mem_zeros,
      mem_diskZeros, P, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ((⟨hz, ha⟩ | ⟨hz, ha⟩) | ⟨hz, ha⟩ | rfl | rfl)
    · exact ⟨hz, (centered_strip K).strip _ ha⟩
    · exact ⟨hz, poleFactor_strip.strip _ ha⟩
    · exact ⟨hz, (mult_strip K ha).1.le, (mult_strip K ha).2.le⟩
    · norm_num
      linarith
    · rw [show (-1 : ℂ) - 1 = -2 by ring, norm_neg, norm_ofNat]
      norm_num
      linarith
  specialize hc T (Finset.subset_union_left.trans Finset.subset_union_left) h
  specialize hp T (Finset.subset_union_right.trans Finset.subset_union_left) h
  simp only [centered_probe K N hs, vanish_centered, Int.cast_add, add_mul, Finset.sum_add_distrib] at hc
  have ha :
      |tested (multiplicity K) R (fun z => kernel N s z c) -
        ∑ z ∈ T, (vanish (completedZeta K) z : ℝ) * kernel N s z c| ≤ D * (500 * N) := by
    rw [tested_sum _ _ _ (S := T) (fun z hz hn =>
      Finset.mem_union_right _ (Finset.mem_union_left _ ((mem_diskZeros K R z).mpr ⟨hz,hn⟩)))]
    have hb (z) (hz : z ∈ T) : ‖-1 - z‖ ≤ 2 * R := by
      simpa only [mem_closedBall, dist_comm z, dist_eq_norm_sub] using (h z hz).1
    rw [Finset.sum_congr rfl (fun z hz => ite_eq_left (hb z hz)), ← Finset.sum_sub_distrib,
      ← Finset.sum_subset he (f := fun z => (multiplicity K z : ℝ) * kernel N s z c -
        (vanish (completedZeta K) z : ℝ) * kernel N s z c) (by
        intro z _ hz
        simp [P] at hz
        rw [mult_eq K _ hz.1 hz.2, sub_self])]
    unfold D
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun z hz => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (kernel_pole N hu ht (by simpa [P] using hz)) (abs_nonneg _)
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hc, abs_le.mp hp, abs_le.mp ha]

/-- Bound the zero mass of any short interval centered at the test height.
The constant is uniform in the degree of the kernel and the height. -/
theorem local_probe (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ |s.im| →
      ∀ S : Finset ℂ, (∀ z ∈ S, multiplicity K z ≠ 0 ∧ N * |s.im - z.im| ≤ 1 / 2) →
      (∑ z ∈ S, (multiplicity K z : ℝ)) * ((N : ℝ) ^ 2 / 4) ≤
        probe N s (completedZeta K) + C * N := by
  obtain ⟨C,hC,h⟩ := tested_probe K
  refine ⟨C,hC,?_⟩
  intro N hN s hs ht S hS
  have ev : ∀ᶠ R : ℝ in atTop, S ⊆ diskZeros K R := by
    apply (eventually_all_finset S).mpr
    intro z hz
    filter_upwards [eventually_ge_atTop (‖-1 - z‖ / 2)] with R hR
    exact (mem_diskZeros K R z).mpr ⟨by linarith, (hS z hz).1⟩
  obtain ⟨R, hb, hT⟩ := ((h N hN 100 (by norm_num) s (by linarith) ht).and ev).exists
  rw [zeta_tested] at hb
  rw [Finset.sum_mul]
  refine le_trans (b := ∑ z ∈ S, (multiplicity K z : ℝ) * kernel N s z) ?_ ?_
  · exact Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (kernel_near hs (line z (hS z hz).1) (hS z hz).2) (by exact_mod_cast multiplicity_nonneg K z)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hT ?_).trans ?_
  · intro z hz _
    exact mul_nonneg (by exact_mod_cast multiplicity_nonneg K z)
      (kernel_nonneg hN hs (line z ((mem_diskZeros K R z).mp hz).2))
  · linarith [(abs_le.mp hb).2]

end TruthMines.ZetaMultiplicity

end

/-!
## ProbeUpper
-/

section

/-! # Reduction of the local counting bound to a Dirichlet series -/


open Complex Filter
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma completed_clear (hs : 1 < s.re) : Clear (completedZeta K) s := by
  refine ⟨completed_analytic K ?_ ?_, completed_right_ne K hs⟩ <;> rintro rfl <;> norm_num at hs

private lemma shift_clear {f : ℂ → ℂ} (h : Clear f (s+2)) :
    Clear (fun z => f (z+2)) s :=
  ⟨h.analytic.comp (f := fun z => z+2) (analyticAt_id.add analyticAt_const), h.ne⟩

theorem completed_increment {c : ℂ} {a b : ℕ} (hc : c ≠ 0)
    (ha : ∀ s : ℂ, 0 < s.re → arch K (s + 2) = arch K s * multiplier c a b s)
    (hs : 1 < s.re) (N : ℕ) :
    Real.log ‖completedZeta K (s + 2)‖ - Real.log ‖completedZeta K s‖ =
      Real.log ‖multiplier c a b s‖ + (Real.log ‖zeta K (s+2)‖ - Real.log ‖zeta K s‖) ∧
    triangle N (completedZeta K) s - triangle N (completedZeta K) (s+2) =
      triangle N (zeta K) s - triangle N (zeta K) (s+2) - triangle N (multiplier c a b) s := by
  have hp := zero_lt_one.trans hs
  have ht : 1 < (s+2).re := by norm_num; linarith
  have h₁ := completed_clear K hs
  have h₂ := completed_clear K ht
  have h₃ := zeta_clear K hs
  have h₄ := zeta_clear K ht
  have h₅ := multiplier_clear hc a b hp
  have he : (fun z => completedZeta K (z+2)) * zeta K =ᶠ[𝓝 s]
      completedZeta K * (fun z => zeta K (z+2)) * multiplier c a b := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hp)] with z hz
    have hz' : 0 < (z+2).re := by norm_num; linarith
    simp only [Pi.mul_apply, completed_eq K hz', completed_eq K hz, ha z hz, zeta]
    ring
  constructor
  · have hh := congrArg (fun z : ℂ => Real.log ‖z‖) he.eq_of_nhds
    simp only [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h₂.ne)
      (norm_ne_zero_iff.mpr h₃.ne), Real.log_mul
      (mul_ne_zero (norm_ne_zero_iff.mpr h₁.ne) (norm_ne_zero_iff.mpr h₄.ne))
      (norm_ne_zero_iff.mpr h₅.ne), Real.log_mul (norm_ne_zero_iff.mpr h₁.ne)
      (norm_ne_zero_iff.mpr h₄.ne)] at hh
    linarith
  · have hh := triangle_congr N he
    rw [triangle_mul N (shift_clear h₂) h₃, triangle_mul N (h₁.mul (shift_clear h₄)) h₅,
      triangle_mul N h₁ (shift_clear h₄), triangle_shift, triangle_shift] at hh
    linarith

def jetDifference (N : ℕ) (s : ℂ) : ℝ :=
  triangle N (zeta K) s - triangle N (zeta K) (s+2)

private lemma probe_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (s : ℂ), s.re = 3 / 2 → 2 ≤ |s.im| →
      probe N s (completedZeta K) ≤ C * N * (1 + Real.log (|s.im| + 3)) + |jetDifference K N s| := by
  obtain ⟨c, a, b, hc, _, ha⟩ := shift_arch K
  obtain ⟨D, hd⟩ := zeta_increment K
  let d := a + (b : ℝ)
  let A := Real.log ‖c‖ + D + 2 * (Real.log ‖completedZeta K (-2)‖ - Real.log ‖completedZeta K (-1)‖)
  have dp : 0 ≤ d := by unfold d; positivity
  refine ⟨100 * |A| + 101 * d, by positivity, ?_⟩
  intro N s hs ht
  obtain ⟨he, hu⟩ := completed_increment K hc ha (by linarith : 1 < s.re) N
  let L := Real.log (|s.im| + 3)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hl : rise (fun z => Real.log ‖completedZeta K z‖) s ≤ |A| + d * L := by
    apply le_trans _ (add_le_add_left (le_abs_self A) _)
    rw [rise, he]
    unfold A d L
    linarith [hd s hs, multiplier_log hc a b hs]
  have hm : -(d * N) ≤ triangle N (multiplier c a b) s :=
    (abs_le.mp (multiplier_triangle hc a b N (by linarith : 0 < s.re) ht)).1
  have hn := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [probe, hu, jetDifference]
  have hv := le_abs_self (triangle N (zeta K) s - triangle N (zeta K) (s+2))
  change _ ≤ (100 * |A| + 101 * d) * N * (1 + L) + _
  linarith [mul_le_mul_of_nonneg_left hl hn, mul_nonneg dp hn, mul_nonneg (mul_nonneg dp hn) hL,
    mul_nonneg (mul_nonneg (abs_nonneg A) hn) hL]

/-- At height `t` the zeroth order term costs at most a constant times
`N log (3 + |t|)`. Only a finite Taylor sum on the Euler-product side remains. -/
theorem local_jet (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, s.re = 3 / 2 → 2 ≤ |s.im| →
      ∀ S : Finset ℂ, (∀ z ∈ S, multiplicity K z ≠ 0 ∧ N * |s.im - z.im| ≤ 1 / 2) →
      (∑ z ∈ S, (multiplicity K z : ℝ)) * ((N : ℝ) ^ 2 / 4) ≤
        C * N * (1 + Real.log (|s.im| + 3)) + |jetDifference K N s| := by
  obtain ⟨C, hC, h₁⟩ := local_probe K line
  obtain ⟨D, hD, h₂⟩ := probe_upper K
  refine ⟨C+D, by positivity, ?_⟩
  intro N hN s hs ht S hS
  have hp : 0 ≤ Real.log (|s.im| + 3) := Real.log_nonneg (by linarith)
  apply (h₁ N hN s hs ht S hS).trans
  linarith [h₂ N s hs ht, mul_nonneg (mul_nonneg hC (Nat.cast_nonneg N : 0 ≤ (N : ℝ))) hp]

end TruthMines.ZetaMultiplicity

end

/-!
## JetSeries
-/

section

/-! # The Dirichlet series of the triangular average -/


open Complex Filter LSeries Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma iterate_log (n m : ℕ) :
    logMul^[n] (coefficients K) m = ↑((Real.log m)^n * mangoldt K m) := by
  induction n with
  | zero => simp [coefficients]
  | succ n ih =>
    rw [Function.iterate_succ_apply', logMul, ih, ← ofReal_natCast m,
      ← ofReal_log (Nat.cast_nonneg m), pow_succ]
    push_cast
    ring

private lemma term_eq (s : ℂ) (n m : ℕ) :
    term (logMul^[n] (coefficients K)) s m =
      ↑((Real.log m)^n * mangoldt K m) * exp (-s * ↑(Real.log m)) := by
  by_cases hm : m = 0
  · simp [hm, term_def, mangoldt_zero]
  rw [term_of_ne_zero hm, iterate_log, div_eq_mul_inv, cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hm), ← exp_neg, ← ofReal_natCast m,
    ← ofReal_log (Nat.cast_nonneg m), mul_comm _ s, neg_mul]

theorem jet_series (hs : 1 < s.re) (n : ℕ) :
    HasSum (fun m : ℕ => ↑(mangoldt K m * (Real.log m)^n / n.factorial) *
      exp (-s * ↑(Real.log m))) (-jet n (zeta K) s) := by
  have he : logDeriv (zeta K) =ᶠ[𝓝 s] -LSeries (coefficients K) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    rw [Pi.neg_apply, (log_series K hz).LSeries_eq, inv_log K hz, neg_neg]
  have ha := log_abscissa K hs
  have hr := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (f := logMul^[n] (coefficients K)) (s := s) (by rwa [abscissaOfAbsConv_logPowMul])
  rw [jet, he.iteratedDeriv_eq, iteratedDeriv_neg, LSeries_iteratedDeriv n ha,
    mul_neg, neg_neg, ← mul_assoc, div_mul_eq_mul_div, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  apply (hr.hasSum.mul_left (1 / (n.factorial : ℂ))).congr_fun
  intro m
  rw [term_eq]
  push_cast
  ring

/-- Heights at which the series is sampled. -/
def linePoint (t : ℝ) : ℂ := 3 / 2 + t * I

@[simp] theorem linePoint_re (t : ℝ) : (linePoint t).re = 3/2 := by simp [linePoint]

@[simp] theorem linePoint_im (t : ℝ) : (linePoint t).im = t := by simp [linePoint]

/-- Oscillatory factor at real frequency `x` and height `t`. -/
def phase (x t : ℝ) : ℂ := exp (↑(-x*t) * I)

@[simp] theorem phase_norm (x t : ℝ) : ‖phase x t‖ = 1 := norm_exp_ofReal_mul_I _

/-- A triangularly weighted exponential polynomial. -/
def taper (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, (N - (n : ℝ)) * (x^n / n.factorial)

/-- The coefficient of the logarithmic derivative with the two shifts combined. -/
def sampleCoeff (N m : ℕ) : ℝ :=
  mangoldt K m * (1 - Real.exp (-2 * Real.log m)) * Real.exp (-(3/2) * Real.log m) *
    taper N (Real.log m)

private lemma jet_shifted (n : ℕ) (t : ℝ) :
    HasSum (fun m : ℕ => mangoldt K m * (1 - Real.exp (-2 * Real.log m)) *
      Real.exp (-(3/2) * Real.log m) * ((Real.log m)^n / n.factorial) *
      (phase (Real.log m) t).re)
      (-(jet n (zeta K) (linePoint t)).re + (jet n (zeta K) (linePoint t + 2)).re) := by
  have h := (jet_series K (s := linePoint t) (by simp; norm_num) n).sub
    (jet_series K (s := linePoint t + 2) (by simp; norm_num) n)
  have hr := Complex.hasSum_re h
  rw [sub_neg_eq_add, add_re, neg_re] at hr
  apply hr.congr_fun
  intro m
  have h1 : exp (-(linePoint t) * (Real.log m : ℂ)) =
      (Real.exp (-(3 / 2) * Real.log m) : ℂ) * phase (Real.log m) t := by
    rw [ofReal_exp, phase, ← exp_add, linePoint]
    push_cast
    congr 1
    ring
  have h2 : exp (-(linePoint t + 2) * (Real.log m : ℂ)) =
      exp (-(linePoint t) * (Real.log m : ℂ)) * (Real.exp (-2 * Real.log m) : ℂ) := by
    rw [ofReal_exp, ← exp_add]
    push_cast
    congr 1
    ring
  rw [h2, h1, sub_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, mul_re,
    ofReal_re, ofReal_im, re_ofReal_mul]
  ring

theorem sample_sum (N : ℕ) (t : ℝ) :
    HasSum (fun m => sampleCoeff K N m * (phase (Real.log m) t).re)
      (-jetDifference K N (linePoint t)) := by
  have h := hasSum_sum (s := range N) fun n _ => (jet_shifted K n t).mul_left ((N:ℝ) - n)
  simp only [mul_add, mul_neg, sum_add_distrib, sum_neg_distrib] at h
  rw [jetDifference, triangle, triangle, neg_sub, sub_eq_neg_add]
  refine h.congr_fun ?_
  intro m
  rw [sampleCoeff, taper, mul_sum, sum_mul]
  apply sum_congr rfl
  intro n _
  ring

end TruthMines.ZetaMultiplicity

end

/-!
## Taper
-/

section

/-! # Exponential majorants for the sampling coefficients

The unscaled exponential bounds the square sum below the cutoff.
A rescaling by four gives a summable majorant for the tail.
-/


open Finset Real

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {N m : ℕ}

theorem mass_sum {x : ℝ} (hx : 1 < x) :
    HasSum (fun m => mangoldt K m * exp (-x * log m)) (mass K x) := by
  have h := Complex.hasSum_re (jet_series K (s := x) hx 0)
  rw [mass, inv_log K (s := x) hx]
  simp only [jet, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    iteratedDeriv_zero] at h
  apply h.congr_fun
  intro m
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, mul_one]

theorem mass_nonneg {x : ℝ} (hx : 1 < x) : 0 ≤ mass K x := by
  rw [← (mass_sum K hx).tsum_eq]
  exact tsum_nonneg fun m => mul_nonneg (mangoldt_nonneg K m) (exp_pos _).le

theorem taper_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ taper N x := by
  refine sum_nonneg fun n hn => mul_nonneg (sub_nonneg.mpr ?_) (by positivity)
  exact_mod_cast (mem_range.mp hn).le

theorem taper_le {x : ℝ} (hx : 0 ≤ x) : taper N x ≤ N * exp x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx N) (Nat.cast_nonneg N))
  rw [mul_sum]
  exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (by simp) (by positivity)

theorem taper_tilt {x : ℝ} (hx : 0 ≤ x) : taper N x ≤ 4^N * (N * exp (x/4)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (taper_le (N := N) (show 0 ≤ x/4 by positivity))
    (by positivity))
  rw [taper, taper, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have h : (0 : ℝ) ≤ (N : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hn).le)
  calc
    _ = 4^n * ((N - (n : ℝ)) * ((x/4)^n / n.factorial)) := by
      rw [div_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.mp hn).le)
      (by positivity)

private lemma one_sub_nonneg (m : ℕ) : 0 ≤ 1 - exp (-2 * log m) := by
  rw [sub_nonneg, exp_le_one_iff]
  nlinarith [log_natCast_nonneg m]

theorem sampleCoeff_nonneg : 0 ≤ sampleCoeff K N m := by
  unfold sampleCoeff
  exact mul_nonneg (mul_nonneg (mul_nonneg (mangoldt_nonneg K m)
    (one_sub_nonneg m)) (exp_pos _).le) (taper_nonneg (log_natCast_nonneg _))

private lemma coeff_of_taper {B : ℝ} (h : taper N (log m) ≤ B) :
    sampleCoeff K N m ≤ mangoldt K m * exp (-(3/2) * log m) * B := by
  have hm := mangoldt_nonneg K m
  have ht := taper_nonneg (N := N) (log_natCast_nonneg m)
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hm (sub_le_self _ (exp_pos _).le)) (exp_pos _).le)
    h ht (by positivity)

theorem sampleCoeff_le :
    sampleCoeff K N m ≤ N * mangoldt K m * exp (-(1/2) * log m) := by
  apply (coeff_of_taper K (taper_le (log_natCast_nonneg m))).trans_eq
  rw [show -(1/2) * log m = -(3/2) * log m + log m by ring, exp_add]
  ring

theorem sampleCoeff_tail (h : 32 * (N : ℝ) ≤ log m) :
    sampleCoeff K N m ≤ N * (mangoldt K m * exp (-(9/8) * log m)) := by
  have hm := mangoldt_nonneg K m
  have hd : (4 : ℝ)^N ≤ exp (log m / 8) := by
    rw [← exp_log (by norm_num : (0:ℝ) < 4), ← exp_nat_mul]
    exact exp_le_exp.mpr (by nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)])
  apply (coeff_of_taper K (taper_tilt (log_natCast_nonneg m))).trans
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by positivity))
    (by positivity)).trans_eq ?_
  rw [show -(9/8) * log m = -(3/2) * log m + (log m / 8 + log m / 4) by ring,
    exp_add, exp_add]
  ring

end TruthMines.ZetaMultiplicity

end

/-!
## A uniform bound for the difference between two triangular sums

A quarter of the horizontal margin in the Euler product pays for every
Taylor coefficient. A shift by two leaves just a polynomial from the
archimedean factors.
-/

section

open Finset Filter Real

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K] {s : ℂ}

private lemma jet_majorant (hs : 3 / 2 ≤ s.re) (n : ℕ) :
    ‖jet n (zeta K) s‖ ≤ 4^n * mass K (5/4) := by
  rw [← norm_neg]
  refine (jet_series K (by linarith : 1 < s.re) n).norm_le_of_bounded
    ((mass_sum K (by norm_num : (1 : ℝ) < 5/4)).mul_left (4^n)) ?_
  intro m
  have hm := mangoldt_nonneg K m
  have hl := log_natCast_nonneg m
  rw [norm_mul, Complex.norm_real, norm_of_nonneg (by positivity), Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  calc
    _ = mangoldt K m * 4^n * ((log m/4)^n / n.factorial) * exp (-s.re * log m) := by
      rw [div_pow]
      field_simp
    _ ≤ mangoldt K m * 4^n * exp (log m/4) * exp (-s.re * log m) := by
      gcongr
      exact pow_div_factorial_le_exp _ (by positivity) _
    _ ≤ _ := by
      rw [mul_assoc, ← exp_add, mul_left_comm (4^n) (mangoldt K m), ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [exp_le_exp]
      nlinarith

private lemma triangle_majorant (hs : 3 / 2 ≤ s.re) (N : ℕ) :
    |triangle N (zeta K) s| ≤ (4:ℝ)^N * (N * mass K (5/4)) := by
  have hp := mass_nonneg K (by norm_num : (1:ℝ) < 5/4)
  have he : ∑ i ∈ range N, (4:ℝ)^i ≤ 4^N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith [show (0:ℝ) ≤ 4^n by positivity]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ N * mass K (5/4)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hn : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn)]
  exact (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _))
    ((Complex.abs_re_le_norm _).trans (jet_majorant K hs i))
    (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)

def jetKernel (N : ℕ) (s z : ℂ) : ℝ :=
  fejer N (s - z)⁻¹ - fejer N (s + 2 - z)⁻¹

/-- Uniform in the height, the horizontal shift and the Taylor length. -/
theorem tested_jet :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ s : ℂ, 3/2 ≤ s.re → 2 ≤ |s.im| →
      ∀ᶠ R : ℝ in atTop, |tested (multiplicity K) R (jetKernel N s)| ≤ C * 4^N * N := by
  obtain ⟨C,hC,h⟩ := tested_probe K
  obtain ⟨c,a,b,hc,_,ha⟩ := shift_arch K
  have hp := mass_nonneg K (by norm_num : (1:ℝ) < 5/4)
  refine ⟨C + 2 * mass K (5/4) + (a + (b : ℝ)), by positivity, ?_⟩
  intro N hN s hs ht
  filter_upwards [h N hN 0 (by norm_num) s (by linarith) ht] with R hR
  simp only [probe, kernel, zero_mul, zero_add] at hR
  rw [(completed_increment K hc ha (by linarith : 1 < s.re) N).2] at hR
  have h₁ := abs_le.mp (triangle_majorant K hs N)
  have h₂ := abs_le.mp (triangle_majorant K (s := s+2) (by norm_num; linarith) N)
  have h₃ := abs_le.mp (multiplier_triangle hc a b N (by linarith : 0 < s.re) ht)
  have hx : (1 : ℝ) ≤ 4^N := one_le_pow₀ (by norm_num)
  have hb := mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (C + (a + (b : ℝ))) * N)
  unfold jetKernel
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hR]

end TruthMines.ZetaMultiplicity

end

/-!
## The logarithmic increment of the completed zeta function

For each fixed horizontal position to the right of the strip, the main
term of the increment over two units is the absolute degree times log t.
Taking the difference of two probes isolates this increment on the
zero side without estimates of vertical gamma factors.
-/

section

open Finset Filter Complex

namespace TruthMines.ZetaMultiplicity

/-- A point at horizontal distance a from the critical line. -/
def site (a t : ℝ) : ℂ := ↑(a + 1/2) + ↑t * I

@[simp] theorem site_re (a t : ℝ) : (site a t).re = a + 1/2 := by simp [site]
@[simp] theorem site_im (a t : ℝ) : (site a t).im = t := by simp [site]

theorem site_add (a t : ℝ) : site (a+2) t = site a t + 2 := by
  unfold site
  push_cast
  ring

private lemma log_distance {z : ℂ} {t : ℝ} (hz : 0 ≤ z.re) (hi : z.im = t) (ht : 2 ≤ t) :
    |Real.log ‖z‖ - Real.log t| ≤ z.re := by
  have hp : 0 < t := by linarith
  have he : t ≤ ‖z‖ := by simpa [hi, abs_of_pos hp] using abs_im_le_norm z
  have hn := hp.trans_le he
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp he)), ← Real.log_div hn.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_nonneg hz, hi, abs_of_pos hp]
  nlinarith

private lemma multiplier_error {c : ℂ} (hc : c ≠ 0) (m n : ℕ) {a t : ℝ}
    (ha : 1 ≤ a) (ht : 2 ≤ t) :
    |Real.log ‖multiplier c m n (site a t)‖ - (m + (n : ℝ)) * Real.log t| ≤
      |Real.log ‖c‖| + (m + (n : ℝ)) * (a + 2) := by
  have hr : 0 < (site a t - 0).re := by simp; linarith
  have hs : 0 < (site a t - (-1)).re := by simp; linarith
  have hp : ‖site a t - 0‖ ≠ 0 := (hr.trans_le (re_le_norm _)).ne'
  have hq : ‖site a t - (-1)‖ ≠ 0 := (hs.trans_le (re_le_norm _)).ne'
  have h₁ := log_distance hr.le (show (site a t - 0).im = t by simp) ht
  have h₂ := log_distance hs.le (show (site a t - (-1)).im = t by simp) ht
  have h₃ : (site a t - 0).re ≤ a + 2 := by simp; linarith
  have h₄ : (site a t - (-1)).re ≤ a + 2 := by simp; linarith
  rw [multiplier, norm_mul, norm_mul, norm_pow, norm_pow, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp)) (pow_ne_zero _ hq),
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp), Real.log_pow, Real.log_pow,
    show ∀ x y z u : ℝ, x + m * y + n * z - (m + (n : ℝ)) * u =
      x + (m * (y-u) + n * (z-u)) from fun x y z u => by ring]
  refine (abs_add_le ..).trans (add_le_add_right ((abs_add_le ..).trans ?_) _)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h₁.trans h₃) (by positivity))
    (mul_le_mul_of_nonneg_left (h₂.trans h₄) (by positivity))

variable (K : Type) [Field K] [NumberField K] {a t : ℝ}

private theorem completed_rise (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |rise (fun z => Real.log ‖completedZeta K z‖) (site a t) -
        Module.finrank ℚ K * Real.log t| ≤ C := by
  obtain ⟨c,m,n,hc,hd,hm⟩ := shift_arch K
  obtain ⟨D,_,hD⟩ := zeta_log_bound K
  let B := 2 * (Real.log ‖completedZeta K (-2)‖ - Real.log ‖completedZeta K (-1)‖)
  refine ⟨|Real.log ‖c‖| + (m + (n : ℝ)) * (a + 2) + 2 * D + |B|, ?_⟩
  intro t ht
  have hs : 3/2 ≤ (site a t).re := by rw [site_re]; linarith
  have hu : 3/2 ≤ (site a t + 2).re := by norm_num; linarith
  have hl := abs_le.mp (multiplier_error hc m n ha ht)
  rw [rise, (completed_increment K hc hm (by linarith : 1 < (site a t).re) 1).1, ← hd,
    Nat.cast_add, abs_le]
  unfold B
  constructor <;> linarith [abs_le.mp (hD _ hs), abs_le.mp (hD _ hu),
    le_abs_self B, neg_le_abs B]

theorem tested_sub (R : ℝ) (u v : ℂ → ℝ) :
    tested (multiplicity K) R (fun z => u z - v z) =
      tested (multiplicity K) R u - tested (multiplicity K) R v := by
  simp only [zeta_tested, mul_sub, sum_sub_distrib]

theorem tested_mul (R : ℝ) (u : ℂ → ℝ) (b : ℝ) :
    tested (multiplicity K) R (fun z => b * u z) = b * tested (multiplicity K) R u := by
  simp only [zeta_tested, mul_sum]
  exact sum_congr rfl fun z _ => mul_left_comm ..

theorem tested_mono (R : ℝ) {u v : ℂ → ℝ}
    (h : ∀ z, multiplicity K z ≠ 0 → u z ≤ v z) :
    tested (multiplicity K) R u ≤ tested (multiplicity K) R v := by
  rw [zeta_tested, zeta_tested]
  exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h _ ((mem_diskZeros K R z).mp hz).2)
    (by exact_mod_cast multiplicity_nonneg K z)

def logarithmicTest (s z : ℂ) : ℝ := rise (fun w => Real.log ‖w-z‖) s

theorem tested_rise (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (logarithmicTest (site a t)) - Module.finrank ℚ K * Real.log t| ≤ C := by
  obtain ⟨C,_,h⟩ := tested_probe K
  obtain ⟨D,hD⟩ := completed_rise K ha
  refine ⟨2 * C + D, fun t ht => ?_⟩
  have hs : 1 < (site a t).re := by rw [site_re]; linarith
  have hu : 2 ≤ |(site a t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
  filter_upwards [h 1 le_rfl 1 (by norm_num) _ hs hu,
    h 1 le_rfl 0 (by norm_num) _ hs hu] with R h₁ h₂
  have he : logarithmicTest (site a t) = fun z =>
      kernel 1 (site a t) z 1 - kernel 1 (site a t) z 0 := by
    funext z
    simp [logarithmicTest, kernel]
  rw [he, tested_sub, abs_le]
  simp only [probe, Nat.cast_one, mul_one, one_mul, zero_mul, zero_add] at h₁ h₂
  constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂, abs_le.mp (hD _ ht)]

end TruthMines.ZetaMultiplicity

end

/-!
## Comparing a horizontal increment with the Poisson kernel

Moving far enough to the right makes the comparison as precise as
desired. The first logarithmic derivative lets us move back in steps
of two, with a bounded loss per step.
-/

section

open Finset Filter Complex

namespace TruthMines.ZetaMultiplicity

variable {a t : ℝ} {z : ℂ}

private lemma compare_logs {x y : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) (hy : 0 < y)
    (h : y^2 = x^2 + 4*(a+1)) :
    (2 - 8/a) * (a / x^2) ≤ Real.log y - Real.log x ∧
      Real.log y - Real.log x ≤ (2 + 8/a) * (a / x^2) := by
  have hp : 0 < a := by linarith
  have hq : 0 < x := by linarith
  have hl := Real.log_le_sub_one_of_pos (show 0 < x^2 / y^2 by positivity)
  have hu := Real.log_le_sub_one_of_pos (show 0 < y^2 / x^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl hu
  norm_num at hl hu
  have he : x^2 / y^2 + 4*(a+1)/y^2 = 1 := by rw [← add_div, ← h, div_self (by positivity)]
  have he' : y^2 / x^2 = 1 + 4*(a+1)/x^2 := by rw [h, add_div, div_self (by positivity)]
  constructor
  · have hb : (2*(a+1))/y^2 ≤ Real.log y - Real.log x := by
      linarith [show 4*(a+1)/y^2 = 2*(2*(a+1)/y^2) by ring]
    refine le_trans ?_ hb
    rw [← mul_div_assoc, sub_mul, div_mul_cancel₀ _ hp.ne', div_le_div_iff₀ (by positivity) (by positivity), h]
    nlinarith
  · have hb : Real.log y - Real.log x ≤ (2*(a+1))/x^2 := by
      linarith [show 4*(a+1)/x^2 = 2*(2*(a+1)/x^2) by ring]
    refine hb.trans ?_
    rw [← mul_div_assoc, add_mul, div_mul_cancel₀ _ hp.ne']
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Test at horizontal distance a from the line. -/
def poissonTest (a t : ℝ) (z : ℂ) : ℝ := poisson a (t - z.im)

private def baseline (z : ℂ) : ℝ := 2 * (Real.log ‖-2 - z‖ - Real.log ‖-1 - z‖)

private lemma compare_test (hz : z.re = 1/2) (ha : 1 ≤ a) (t : ℝ) :
    (2 - 8/a) * poissonTest a t z ≤ logarithmicTest (site a t) z - baseline z ∧
    logarithmicTest (site a t) z - baseline z ≤ (2 + 8/a) * poissonTest a t z := by
  have he : (site a t-z).re = a := by simp; linarith
  have hf : (site a t+2-z).re = a+2 := by norm_num; linarith
  have hx : ‖site a t-z‖^2 = a^2 + (t-z.im)^2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, he, sub_im, site_im, sq, sq]
  have hy : ‖site a t + 2 - z‖^2 = ‖site a t - z‖^2 + 4*(a+1) := by
    rw [hx, ← normSq_eq_norm_sq, normSq_apply, hf, sub_im]
    norm_num
    ring
  rw [logarithmicTest, rise, baseline, add_sub_cancel_right, poissonTest, poisson, ← hx]
  exact compare_logs ha (he.ge.trans (re_le_norm _)) (by linarith [re_le_norm (site a t+2-z)]) hy

private lemma baseline_bounds (hz : z.re = 1/2) :
    0 ≤ baseline z ∧ baseline z ≤ logarithmicTest (site 1 2) z := by
  have hl := sq_norm_sub_sq_re (-1-z)
  have hr := sq_norm_sub_sq_re (-2-z)
  have hu := sq_norm_sub_sq_re (site 1 2-z)
  have hv := sq_norm_sub_sq_re (site 1 2+2-z)
  have hp := abs_re_le_norm (-1-z)
  have hq := re_le_norm (site 1 2-z)
  norm_num [hz] at hl hr hu hv hp hq
  rw [baseline, logarithmicTest, rise]
  constructor
  · apply mul_nonneg (by norm_num)
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith [norm_nonneg (-2-z)]))
  · apply le_add_of_nonneg_left
    exact sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith [norm_nonneg (site 1 2+2-z)]))

variable (K : Type) [Field K] [NumberField K]

/-- Comparison up to a bounded error, uniform in t for each fixed distance. -/
theorem poisson_comparison (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) (ha : 1 ≤ a) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      (2 - 8/a) * tested (multiplicity K) R (poissonTest a t) ≤ Module.finrank ℚ K * Real.log t + C ∧
      Module.finrank ℚ K * Real.log t - C ≤ (2 + 8/a) * tested (multiplicity K) R (poissonTest a t) := by
  obtain ⟨C,h⟩ := tested_rise K ha
  obtain ⟨D,hd⟩ := tested_rise K (le_refl 1)
  refine ⟨C + (D + Module.finrank ℚ K * Real.log 2), fun t ht => ?_⟩
  filter_upwards [h t ht, hd 2 le_rfl] with R hc hb
  have he : 0 ≤ tested (multiplicity K) R baseline := by
    rw [zeta_tested]
    exact sum_nonneg fun z hz => mul_nonneg (by exact_mod_cast multiplicity_nonneg K z)
      (baseline_bounds (line z ((mem_diskZeros K R z).mp hz).2)).1
  have h₀ := tested_mono K R (u := baseline) (v := logarithmicTest (site 1 2))
    fun z hz => (baseline_bounds (line z hz)).2
  have h₁ := tested_mono K R (u := fun z => (2 - 8/a) * poissonTest a t z)
    (v := fun z => logarithmicTest (site a t) z - baseline z)
    fun z hz => (compare_test (line z hz) ha t).1
  have h₂ := tested_mono K R (v := fun z => (2 + 8/a) * poissonTest a t z)
    (u := fun z => logarithmicTest (site a t) z - baseline z)
    fun z hz => (compare_test (line z hz) ha t).2
  rw [tested_mul, tested_sub] at h₁ h₂
  constructor <;> linarith [abs_le.mp hb, abs_le.mp hc]

private theorem jet_one (hz : z.re = 1/2) (a t : ℝ) :
    jetKernel 1 (site a t) z = poissonTest a t z - poissonTest (a+2) t z := by
  have he (x : ℝ) : fejer 1 (site x t - z)⁻¹ = poissonTest x t z := by
    have hr : (site x t-z).re = x := by rw [sub_re, site_re, hz]; ring
    simp only [fejer, sum_range_one, Nat.cast_one, Nat.cast_zero, sub_zero, zero_add, pow_one, one_mul,
      inv_re, normSq_apply, hr, sub_im, site_im, poissonTest, poisson, sq]
  rw [jetKernel, ← site_add, he, he]

theorem poisson_transport (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) (n : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (poissonTest 2 t) -
        tested (multiplicity K) R (poissonTest (2+2*n) t)| ≤ C := by
  obtain ⟨C,_,h⟩ := tested_jet K
  induction n with
  | zero => exact ⟨0, fun t _ => Eventually.of_forall fun R => by simp⟩
  | succ n ih =>
    obtain ⟨D,hd⟩ := ih
    let a : ℝ := 2+2*n
    refine ⟨D + C * 4, fun t ht => ?_⟩
    have ha : 3/2 ≤ (site a t).re := by simp [a]; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    have hb : 2 ≤ |(site a t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
    filter_upwards [hd t ht, h 1 le_rfl _ ha hb] with R hD hC
    have he : tested (multiplicity K) R (jetKernel 1 (site a t)) =
        tested (multiplicity K) R (poissonTest a t) -
          tested (multiplicity K) R (poissonTest (a+2) t) := by
      rw [← tested_sub, zeta_tested, zeta_tested]
      exact sum_congr rfl fun z hz => by rw [jet_one (line z ((mem_diskZeros K R z).mp hz).2)]
    rw [he, pow_one, Nat.cast_one, mul_one] at hC
    rw [show (2 : ℝ)+2*(↑(n+1 : ℕ) : ℝ) = a+2 by unfold a; push_cast; ring]
    exact (abs_sub_le _ _ _).trans (add_le_add hD hC)

end TruthMines.ZetaMultiplicity

end

/-!
## Normalization of the local counting kernel

Comparisons at a fixed but arbitrarily large horizontal displacement,
transported back to distance two, identify the main term. All estimates
hold on sufficiently large product disks for each test height. This
avoids any interchange of an infinite zero sum and a growing Taylor sum.
-/

section

open Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- First choose a sufficiently large height, then a sufficiently large
product radius depending on that height. -/
def highDisks : Filter (ℝ × ℝ) := atTop.curry atTop

theorem height_top : Tendsto Prod.fst highDisks (atTop : Filter ℝ) :=
  tendsto_fst.mono_left curry_le_prod

theorem disks_iff {p : ℝ × ℝ → Prop} :
    (∀ᶠ x in highDisks, p x) ↔ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop, p (t, R) := Iff.rfl

private theorem error_top :
    Tendsto (fun n : ℕ => 8 / (2 + 2 * (n : ℝ))) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  simpa only [add_comm, Function.comp_def] using
    (affine_top (by norm_num : (0:ℝ) < 2) 2).comp (tendsto_natCast_atTop_atTop (R := ℝ))

variable (K : Type) [Field K] [NumberField K]

/-- At horizontal distance two, the Poisson sum has main term
`[K:ℚ] log t / 2` at every sufficiently large height. -/
theorem poisson_limit (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    Tendsto (fun x : ℝ × ℝ =>
      tested (multiplicity K) x.2 (poissonTest 2 x.1) / log x.1) highDisks
        (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  let d : ℝ := Module.finrank ℚ K
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh := (error_top.const_add 2).mul_const b
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (2 + (0:ℝ))*b < d by
      unfold d; linarith))).exists
    let a : ℝ := 2+2*n
    let r := 2 + 8/a
    have hr : 0 < r := by unfold r a; positivity
    have he : 0 < d - r*b := sub_pos.mpr hn
    obtain ⟨C,h⟩ := poisson_comparison K line (a := a) (by unfold a; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
    obtain ⟨D,g⟩ := poisson_transport K line n
    rw [disks_iff]
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_gt_atTop (C+r*D))] with t ht hu
    filter_upwards [h t ht, g t ht] with R hc hg
    change b < tested (multiplicity K) R (poissonTest 2 t) / log t
    rw [lt_div_iff₀ (log_pos (by linarith))]
    apply lt_of_mul_lt_mul_left _ hr.le
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 hr.le
    unfold r a d at *
    linarith [hc.2]
  · intro b hb
    have hh := error_top.const_sub 2
    obtain ⟨n,hn,hp⟩ := (((hh.mul_const b).eventually (lt_mem_nhds (show d < (2 - (0:ℝ))*b by
      unfold d; linarith))).and (hh.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 2-0)))).exists
    let a : ℝ := 2+2*n
    let r := 2 - 8/a
    have hr : 0 < r := hp
    have he : 0 < r*b - d := sub_pos.mpr hn
    obtain ⟨C,h⟩ := poisson_comparison K line (a := a) (by unfold a; linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])
    obtain ⟨D,g⟩ := poisson_transport K line n
    rw [disks_iff]
    filter_upwards [eventually_ge_atTop (2:ℝ),
      (tendsto_log_atTop.const_mul_atTop he).eventually (eventually_gt_atTop (C+r*D))] with t ht hu
    filter_upwards [h t ht, g t ht] with R hc hg
    change tested (multiplicity K) R (poissonTest 2 t) / log t < b
    rw [div_lt_iff₀ (log_pos (by linarith))]
    apply lt_of_mul_lt_mul_left _ hr.le
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hg).2 hr.le
    unfold r a d at *
    linarith [hc.1]

end TruthMines.ZetaMultiplicity

end

/-!
## A positive test of increasing resolution

The test uses only the ordinate, so the same function can be used
for a signed combination of fields. Its integral against the zero
measure has the correct main term as long as 4^N is small compared
with the logarithm of the height.
-/

section

open Finset Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

def offset (t : ℝ) (z : ℂ) : ℂ := 1 + ↑(t-z.im) * Complex.I

@[simp] theorem offset_re (t : ℝ) (z : ℂ) : (offset t z).re = 1 := by simp [offset]
@[simp] theorem offset_im (t : ℝ) (z : ℂ) : (offset t z).im = t-z.im := by simp [offset]

def focus (N : ℕ) (t : ℝ) (z : ℂ) : ℝ := fejer N (offset t z)⁻¹

theorem focus_nonneg (N : ℕ) (t : ℝ) (z : ℂ) : 0 ≤ focus N t z :=
  fejer_vertical_nonneg (offset_re t z) N

theorem focus_le (N : ℕ) (t : ℝ) (z : ℂ) : focus N t z ≤ (N : ℝ)^2 :=
  fejer_vertical_upper (offset_re t z) N

theorem focus_tail {M : ℕ} {t : ℝ} {z : ℂ} (h : 4 ≤ M * |t-z.im|) (N : ℕ) :
    M * focus N t z ≤ 4 * ∑ j ∈ range M, focus (j+1) t z :=
  fejer_vertical_tail (offset_re t z) (by rwa [offset_im]) N

structure Slow (N : ℝ → ℕ) : Prop where
  grows : Tendsto N atTop atTop
  small : Tendsto (fun t => (4:ℝ)^(N t) / log t) atTop (𝓝 0)

/-- Smoothed count at the natural normalization for our test. -/
def normalized (m : ℂ → ℤ) (N : ℝ → ℕ) (x : ℝ × ℝ) : ℝ :=
  tested m x.2 (focus (N x.1) x.1) / ((N x.1:ℝ) * log x.1)

variable (K : Type) [Field K] [NumberField K]

theorem focus_error (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 1 ≤ N → ∀ᶠ R : ℝ in atTop,
      |tested (multiplicity K) R (focus N t) -
        N * tested (multiplicity K) R (poissonTest 2 t)| ≤
          C * 4^N * N + tested (multiplicity K) R (poissonTest 2 t) := by
  obtain ⟨C,hC,h⟩ := tested_jet K
  refine ⟨C,hC,fun t ht N hN => ?_⟩
  have hr : 3/2 ≤ (site 1 t).re := by norm_num
  have hi : 2 ≤ |(site 1 t).im| := by rw [site_im]; exact ht.trans (le_abs_self _)
  filter_upwards [h N hN _ hr hi] with R hR
  let f := jetKernel N (site 1 t)
  let g := fun z => focus N t z - N * poissonTest 2 t z
  rw [← tested_mul, ← tested_sub]
  change |tested (multiplicity K) R g| ≤ _
  rw [show tested (multiplicity K) R g = tested (multiplicity K) R f +
        tested (multiplicity K) R (fun z => g z - f z) by rw [tested_sub K R g f, add_sub_cancel]]
  refine (abs_add_le ..).trans (add_le_add hR ?_)
  rw [zeta_tested, zeta_tested]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun z hz => ?_
  have hn := line z ((mem_diskZeros K R z).mp hz).2
  have hs : site 1 t - z = offset t z := by apply Complex.ext <;> simp [hn]
  have hs' : (site 1 t + 2 - z).re = 3 := by norm_num [hn]
  have hu : 0 ≤ (multiplicity K z : ℝ) := by exact_mod_cast multiplicity_nonneg K z
  rw [abs_mul, abs_of_nonneg hu]
  apply mul_le_mul_of_nonneg_left _ hu
  simp only [f,g,jetKernel,focus,hs,sub_sub_sub_cancel_left,poissonTest]
  simpa using
    fejer_shift_error hs' N

theorem focus_limit (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2)
    {N : ℝ → ℕ} (hN : Slow N) :
    Tendsto (normalized (multiplicity K) N) highDisks
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  obtain ⟨C,_,h⟩ := focus_error K line
  let p := fun x : ℝ × ℝ => tested (multiplicity K) x.2 (poissonTest 2 x.1) / log x.1
  have hp := poisson_limit K line
  have hg := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (hN.grows.comp height_top)
  have he := ((hN.small.comp height_top).const_mul C).add (hp.div_atTop hg)
  rw [mul_zero,add_zero] at he
  suffices hh : Tendsto (fun x => normalized (multiplicity K) N x - p x) highDisks (𝓝 0) by
    simpa [p] using hh.add hp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => abs_nonneg _) _ he
  rw [disks_iff]
  filter_upwards [eventually_ge_atTop (2:ℝ), hN.grows.eventually (eventually_ge_atTop 1)]
    with t ht hn
  filter_upwards [h t ht _ hn] with R hR
  have hu : 0 < (N t : ℝ) := by exact_mod_cast hn
  have hl := log_pos (show 1 < t by linarith)
  simp only [normalized, p, Function.comp_apply]
  convert div_le_div_of_nonneg_right hR (by positivity : 0 ≤ (N t : ℝ) * log t) using 1
  · conv_rhs => rw [← abs_of_pos (mul_pos hu hl), ← abs_div]
    congr 1
    field_simp
  · field_simp

end TruthMines.ZetaMultiplicity

end

/-!
## Resolution on the scale of the double logarithm

The longer test has length k times that of the average used to
control the tails. The constant in the bound for this average must
be independent of k.
-/

section

open Finset Filter Real
open scoped Topology

namespace TruthMines.ZetaMultiplicity

def widthIndex (k : ℕ) (t : ℝ) : ℕ := ⌊log (log t) / (8 * k)⌋₊

def mainIndex (k : ℕ) (t : ℝ) : ℕ := k * widthIndex k t

variable {k : ℕ}

theorem width_top (hk : 0 < k) : Tendsto (widthIndex k) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const
    (by positivity : 0 < 8 * (k:ℝ)))

theorem width_bounds (hk : 0 < k) :
    ∀ᶠ t : ℝ in atTop, 0 < log (log t) ∧ 0 < widthIndex k t ∧
      8 * k * widthIndex k t ≤ log (log t) ∧ log (log t) ≤ 16 * k * widthIndex k t := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_gt_atTop 0),
    (width_top hk).eventually (eventually_ge_atTop 1)] with t ht hu
  refine ⟨ht,hu,?_,?_⟩
  · rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (div_nonneg ht.le (by positivity))
  · have h₁ := (div_lt_iff₀ (by positivity : 0 < 8*(k:ℝ))).mp
      (Nat.lt_floor_add_one (log (log t)/(8*k)))
    have h₂ : (1:ℝ) ≤ widthIndex k t := by exact_mod_cast hu
    unfold widthIndex at *
    nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg k)]

theorem slow_main (hk : 0 < k) : Slow (mainIndex k) := by
  constructor
  · exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left _ hk) (width_top hk)
  · have he := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_log_atTop.comp tendsto_log_atTop).atTop_div_const (by norm_num : (0:ℝ) < 2))
    refine squeeze_zero' ?_ ?_ he
    · filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht using div_nonneg
        (by positivity) (log_pos ht).le
    filter_upwards [eventually_gt_atTop (1:ℝ),width_bounds hk] with t ht hu
    rw [div_le_iff₀ (log_pos ht)]
    change (4:ℝ)^mainIndex k t ≤ exp (-(log (log t)/2)) * log t
    rw [← exp_log (by norm_num : (0:ℝ) < 4), ← exp_nat_mul]
    conv_rhs => rhs; rw [← exp_log (log_pos ht)]
    rw [← exp_add,exp_le_exp, mainIndex, Nat.cast_mul]
    have hb := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4))
      (show 0 ≤ (k:ℝ) * widthIndex k t by positivity)
    linarith [hu.2.2.1,hu.1]

variable (K : Type) [Field K] [NumberField K]

theorem prefix_bound (line : ∀ z, multiplicity K z ≠ 0 → z.re = 1/2) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 0 < k → ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℝ in atTop,
      ∀ j ∈ range (widthIndex k t),
        tested (multiplicity K) R (focus (j+1) t) ≤ B * widthIndex k t * log t := by
  obtain ⟨C,hC,h⟩ := focus_error K line
  let D := (Module.finrank ℚ K : ℝ)/2 + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨C + 2 * D, by positivity, fun k hk => ?_⟩
  have hp := disks_iff.mp ((poisson_limit K line).eventually (gt_mem_nhds
    (show (Module.finrank ℚ K : ℝ)/2 < D by unfold D; linarith)))
  filter_upwards [hp,eventually_ge_atTop (2:ℝ),
    (slow_main hk).small.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht₂ he
  have hl := log_pos (show 1 < t by linarith)
  have he' := (div_lt_iff₀ hl).mp he
  rw [one_mul] at he'
  have hu : ∀ᶠ R : ℝ in atTop, ∀ j ∈ range (widthIndex k t),
      |tested (multiplicity K) R (focus (j+1) t) -
        ↑(j+1) * tested (multiplicity K) R (poissonTest 2 t)| ≤
          C * 4^(j+1) * ↑(j+1) + tested (multiplicity K) R (poissonTest 2 t) :=
    (eventually_all_finset _).mpr fun j _ => h t ht₂ _ (Nat.succ_pos j)
  filter_upwards [ht,hu] with R hR hh j hj
  have hj' : j+1 ≤ widthIndex k t := mem_range.mp hj
  have hn : (↑(j+1):ℝ) ≤ widthIndex k t := by exact_mod_cast hj'
  have ha := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
    (hj'.trans (Nat.le_mul_of_pos_left _ hk))).trans he'.le
  have hb : C * 4^(j+1) * (↑(j+1):ℝ) ≤ C * log t * widthIndex k t := by gcongr
  have hc : tested (multiplicity K) R (poissonTest 2 t) ≤ D * log t :=
    ((div_lt_iff₀ hl).mp hR).le
  have hf : 1 ≤ (↑(j+1):ℝ) := by exact_mod_cast Nat.succ_pos j
  have hg := mul_le_mul_of_nonneg_right (show (↑(j+1):ℝ)+1 ≤ 2*widthIndex k t by linarith)
    (mul_pos hd hl).le
  have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (↑(j+1):ℝ) + 1)
  linarith only [hm, hg, hb, (abs_le.mp (hh j hj)).2]

end TruthMines.ZetaMultiplicity

end

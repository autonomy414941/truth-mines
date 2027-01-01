module

public import TruthMines.Results.ZetaMultiplicity.Density
import all TruthMines.Results.ZetaMultiplicity.CompletedZeta
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LSeries.Deriv
public import TruthMines.Core.NumberTheory.Arith.Place.Below
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import all TruthMines.Core.NumberTheory.Arith.Prime.PrimeIdeal
import all TruthMines.Core.NumberTheory.Arith.Prime.Summable

/-!
# Fejer Kernels and Logarithmic-Derivative Probes

Fejer and vertical kernels, logarithmic jets, additive probes, von Mangoldt grouping, Euler bounds, Dirichlet log series, and Gamma shifts.
-/

@[expose] public noncomputable section
/-!
## A finite kernel on the closed unit disk

The real part of the triangular sum is bounded below on the disk
by an elementary form of Fejér positivity. The saving of two powers
at zero, after taking out the linear term, will allow us to sum the
kernel over a divisor of convergence exponent one.
-/

section

open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Triangularly weighted powers, without the constant term. -/
def fejer (N : ℕ) (z : ℂ) : ℝ :=
  ∑ n ∈ range N, ((N : ℝ) - n) * (z ^ (n + 1)).re

private lemma fejer_succ (N : ℕ) (z : ℂ) :
    fejer (N+1) z = fejer N z + (z * ∑ n ∈ range (N+1), z ^ n).re := by
  rw [mul_sum, re_sum]
  simp only [← pow_succ', fejer, sum_range_succ, Nat.cast_add, Nat.cast_one]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

theorem fejer_pos {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    normSq (∑ i ∈ range (N+1), z ^ i) ≤ N + 1 + 2 * fejer N z := by
  induction N with
  | zero => simp [fejer]
  | succ N ih =>
    rw [geom_sum_succ, normSq_add, normSq_mul, normSq_one, map_one, mul_one, fejer_succ]
    have hn : normSq z ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    push_cast
    linarith [mul_le_of_le_one_left (normSq_nonneg (∑ i ∈ range (N+1), z ^ i)) hn]

theorem fejer_lower {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (hn : 1 ≤ N) :
    -(N : ℝ) ≤ fejer N z := by
  have hb : (1 : ℝ) ≤ N := by exact_mod_cast hn
  linarith [(normSq_nonneg _).trans (fejer_pos hz N)]

private lemma fejer_mass (N : ℕ) :
    ∑ n ∈ range N, ((N : ℝ) - n) = N * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ x : ℝ, N + 1 - x = (N : ℝ) - x + 1 from fun x => by ring]
    rw [sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul]
    ring

private lemma power_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simpa using sum_le_sum (s := range n) (f := fun i => ‖z ^ i‖) (g := fun _ => (1 : ℝ))
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)

theorem fejer_near {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (h : N * ‖z - 1‖ ≤ 1 / 2) :
    (N : ℝ) ^ 2 / 4 ≤ fejer N z := by
  calc
    _ ≤ (∑ n ∈ range N, ((N : ℝ) - n)) * (1 / 2) := by
      rw [fejer_mass]
      nlinarith [(Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hN : ((i+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast mem_range.mp hi
      have hb := (abs_re_le_norm _).trans <| (power_bound hz (i+1)).trans
        ((mul_le_mul_of_nonneg_right hN (norm_nonneg _)).trans h)
      rw [sub_re, one_re, abs_le] at hb
      push_cast at hN
      exact mul_le_mul_of_nonneg_left (by linarith [hb.1]) (by linarith)

private lemma geom_bound {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 2) (N : ℕ) :
    ∑ i ∈ range N, x ^ i ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [geom_sum_succ]
    linarith [mul_le_mul_of_nonneg_left ih h]

theorem fejer_tail {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (N : ℕ) :
    |fejer N z - N * z.re| ≤ 2 * N * ‖z‖ ^ 2 := by
  cases N with
  | zero => simp [fejer]
  | succ N =>
    rw [fejer, sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, zero_add, pow_one, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ i ∈ range N, (((N+1 : ℕ) : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ i := by
        refine sum_le_sum fun i hi => ?_
        have h : ((i+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (mem_range.mp hi).le
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
        refine (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (abs_re_le_norm _)
          (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
        rw [norm_pow, show i + 1 + 1 = i + 2 by omega, pow_add]
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (geom_bound (norm_nonneg _) hz N)
          (by positivity)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity

end

/-!
## Detecting zeros at reciprocal resolution

At real part three halves, a zero on the critical line has horizontal
distance one. The reciprocal displacement then lies on the circle
with diameter from zero to one. A logarithmic difference compensates
for the possible negative part of the triangular sum.
-/

section

open Complex

namespace TruthMines.ZetaMultiplicity

/-- Difference of horizontal increments. This annihilates real affine functions. -/
def rise (u : ℂ → ℝ) (s : ℂ) : ℝ :=
  u (s + 2) - u s + 2 * (u (-2) - u (-1))

/-- The contribution per zero to the local counting formula. -/
def kernel (N : ℕ) (s ρ : ℂ) (c : ℝ := 100) : ℝ :=
  c * N * rise (fun z => Real.log ‖z - ρ‖) s +
    (fejer N (s - ρ)⁻¹ - fejer N (s + 2 - ρ)⁻¹)

private theorem rise_base {ρ : ℂ} (h : 0 ≤ ρ.re) :
    Real.log ‖-1 - ρ‖ ≤ Real.log ‖-2 - ρ‖ := by
  have hp := sq_norm_sub_sq_re (-1 - ρ)
  have hq := sq_norm_sub_sq_re (-2 - ρ)
  norm_num at hp hq
  apply Real.log_le_log
  · have := re_le_norm (1 + ρ)
    rw [← neg_add', norm_neg]
    exact lt_of_lt_of_le (by simpa using (by linarith : 0 < 1 + ρ.re)) this
  · nlinarith [norm_nonneg (-2 - ρ)]

private theorem log_increment {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (he : b^2 = a^2 + 8) :
    a⁻¹ ^ 2 ≤ 3 * (Real.log b - Real.log a) := by
  have hp : 0 < a := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < a^2 / b^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  have hm : 4 / b^2 ≤ Real.log b - Real.log a := by
    have hu : a^2 / b^2 + 8 / b^2 = 1 := by rw [← add_div, ← he, div_self (by positivity)]
    linarith [show (8 : ℝ) / b^2 = 2 * (4 / b^2) by ring]
  rw [inv_pow, ← one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private theorem linear {z : ℂ} (a : ℝ) (h : z.re = a) : z⁻¹.re = a * ‖z⁻¹‖ ^ 2 := by
  rw [inv_re, h, normSq_eq_norm_sq, norm_inv, inv_pow, div_eq_mul_inv]

private theorem left_bound {N : ℕ} (hn : 1 ≤ N) {z : ℂ} (hz : z.re = 1) :
    -(4 * N * ‖z⁻¹‖ ^ 2) ≤ fejer N z⁻¹ := by
  have hn' : 0 ≤ (N : ℝ) := by positivity
  rcases le_total ‖z⁻¹‖ (1 / 2) with h | h
  · have hb := (abs_le.mp (fejer_tail h N)).1
    rw [linear 1 hz] at hb
    nlinarith [mul_nonneg hn' (sq_nonneg ‖z⁻¹‖)]
  · have he : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv, inv_le_one₀ (by linarith [re_le_norm z])]
      linarith [re_le_norm z]
    apply le_trans _ (fejer_lower he hn)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 4 * ‖z⁻¹‖ ^ 2 by nlinarith) hn']

private theorem right_bound {N : ℕ} {z : ℂ} (hz : z.re = 3) :
    fejer N z⁻¹ ≤ 5 * N * ‖z⁻¹‖ ^ 2 := by
  have h : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [re_le_norm z])
  have hb := (abs_le.mp (fejer_tail h N)).2
  rw [linear 3 hz] at hb
  linarith

variable {N : ℕ} {s ρ : ℂ}

private lemma compensate (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) :
    fejer N (s - ρ)⁻¹ + 4 * N * ‖(s - ρ)⁻¹‖ ^ 2 ≤ kernel N s ρ := by
  have hl : (s - ρ).re = 1 := by rw [sub_re, hs, hρ]; norm_num
  have hr : (s + 2 - ρ).re = 3 := by norm_num [hs, hρ]
  have ha : 1 ≤ ‖s - ρ‖ := hl ▸ re_le_norm _
  have hb : 0 < ‖s + 2 - ρ‖ := by linarith [re_le_norm (s + 2 - ρ)]
  have he : ‖s + 2 - ρ‖ ^ 2 = ‖s - ρ‖ ^ 2 + 8 := by
    have hx := sq_norm_sub_sq_re (s - ρ)
    have hy := sq_norm_sub_sq_re (s + 2 - ρ)
    rw [hl] at hx
    rw [hr, show (s + 2 - ρ).im = (s - ρ).im by simp] at hy
    linarith
  have h : ‖(s - ρ)⁻¹‖ ^ 2 ≤ 3 * rise (fun z => Real.log ‖z - ρ‖) s := by
    rw [norm_inv, rise]
    linarith [log_increment ha hb he, rise_base (ρ := ρ) (by linarith)]
  have hx : ‖(s + 2 - ρ)⁻¹‖ ^ 2 ≤ ‖(s - ρ)⁻¹‖ ^ 2 := by
    rw [norm_inv, norm_inv, inv_pow, inv_pow]
    exact inv_anti₀ (by positivity) (by linarith)
  have hy : 0 ≤ rise (fun z => Real.log ‖z - ρ‖) s := by linarith [sq_nonneg ‖(s - ρ)⁻¹‖]
  have hn : (0 : ℝ) ≤ N := by positivity
  rw [kernel]
  linarith [mul_le_mul_of_nonneg_left h hn, mul_le_mul_of_nonneg_left hx hn,
    mul_nonneg hn hy, right_bound (N := N) hr]

theorem kernel_nonneg (hn : 1 ≤ N) (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) :
    0 ≤ kernel N s ρ := by
  apply le_trans _ (compensate hs hρ)
  exact neg_le_iff_add_nonneg.mp (left_bound (z := s - ρ) hn (by rw [sub_re, hs, hρ]; norm_num))

theorem kernel_near (hs : s.re = 3 / 2) (hρ : ρ.re = 1 / 2) (h : N * |s.im - ρ.im| ≤ 1 / 2) :
    (N : ℝ) ^ 2 / 4 ≤ kernel N s ρ := by
  have hl : (s - ρ).re = 1 := by rw [sub_re, hs, hρ]; norm_num
  have hp : 0 < ‖s - ρ‖ := by linarith [re_le_norm (s - ρ)]
  have hu : ‖(s - ρ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one₀ hp]
    exact hl ▸ re_le_norm _
  have hd : ‖(s - ρ)⁻¹ - 1‖ ≤ |s.im - ρ.im| := by
    have ht : ‖1 - (s - ρ)‖ = |s.im - ρ.im| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
      have := sq_norm_sub_sq_re (1 - (s - ρ))
      rw [sub_re, one_re, hl, sub_im, one_im, sub_im] at this
      linarith
    have he : (s - ρ)⁻¹ - 1 = (s - ρ)⁻¹ * (1 - (s - ρ)) := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ (norm_pos_iff.mp hp)]
    rw [he, norm_mul, ht]
    exact mul_le_of_le_one_left (abs_nonneg _) hu
  exact (fejer_near hu ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans h)).trans
    ((le_add_of_nonneg_right (by positivity)).trans (compensate hs hρ))

private theorem diff_log {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : |a - b| ≤ d) :
    |Real.log a - Real.log b| ≤ d := by
  have ab := abs_le.mp hd
  have hd0 := (abs_nonneg _).trans hd
  have bd (x y : ℝ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hd' : x - y ≤ d) :
      Real.log x - Real.log y ≤ d := by
    have ux : 0 < x := by linarith
    have uy : 0 < y := by linarith
    rw [← Real.log_div ux.ne' uy.ne']
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ uy]
    nlinarith
  exact abs_sub_le_iff.mpr ⟨bd _ _ ha hb ab.2, bd _ _ hb ha (by linarith)⟩

theorem fejer_small (N : ℕ) {z : ℂ} (h : 2 ≤ ‖z‖) : |fejer N z⁻¹| ≤ N := by
  have hz : ‖z⁻¹‖ ≤ 1 / 2 := by rw [norm_inv, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  have he := (abs_re_le_norm z⁻¹).trans hz
  have hx : 2 * ‖z⁻¹‖ ^ 2 ≤ 1 / 2 := by nlinarith [norm_nonneg z⁻¹]
  have hu := abs_le.mp (fejer_tail hz N)
  have hn := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hn
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hn
  have hv := mul_le_mul_of_nonneg_left hx hn
  rw [abs_le]
  constructor <;> linarith

/-- Uniform allowance for the pole terms at zero and one. -/
theorem kernel_pole (N : ℕ) {c : ℝ} (hweight : |c| ≤ 100) (h : 2 ≤ |s.im|) (hρ : ρ = 0 ∨ ρ = 1) :
    |kernel N s ρ c| ≤ 500 * N := by
  have h₀ : ρ.im = 0 := by rcases hρ with rfl | rfl <;> simp
  have hl : 2 ≤ ‖s - ρ‖ := le_trans (by simpa [h₀]) (abs_im_le_norm _)
  have hr : 2 ≤ ‖s + 2 - ρ‖ := le_trans (by simpa [h₀]) (abs_im_le_norm _)
  have hb : 1 ≤ ‖-2 - ρ‖ ∧ 1 ≤ ‖-1 - ρ‖ := by
    rcases hρ with rfl | rfl <;> constructor <;> apply le_trans _ (abs_re_le_norm _) <;> norm_num
  have ha := diff_log (show 1 ≤ ‖s + 2 - ρ‖ by linarith) (show 1 ≤ ‖s - ρ‖ by linarith)
    (abs_norm_sub_norm_le (s + 2 - ρ) (s - ρ))
  have hc := diff_log hb.1 hb.2 (abs_norm_sub_norm_le (-2 - ρ) (-1 - ρ))
  rw [show s + 2 - ρ - (s - ρ) = 2 by ring, norm_ofNat] at ha
  rw [show -2 - ρ - (-1 - ρ) = -1 by ring, norm_neg, norm_one] at hc
  have hu : |rise (fun z => Real.log ‖z - ρ‖) s| ≤ 4 := by
    rw [rise, abs_le]
    constructor <;> linarith [abs_le.mp ha, abs_le.mp hc]
  have hx := (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [kernel]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have ha := mul_le_mul (mul_le_mul_of_nonneg_right hweight hx) hu (abs_nonneg _) (by positivity)
  have he := abs_sub (fejer N (s - ρ)⁻¹) (fejer N (s + 2 - ρ)⁻¹)
  linarith [fejer_small N hl, fejer_small N hr]

end TruthMines.ZetaMultiplicity

end

/-!
## LogJets
-/

section

/-! # Taylor coefficients of the logarithmic derivative with alternating signs -/


open Complex Filter Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- A point at which the logarithmic derivative is regular. -/
structure Clear (f : ℂ → ℂ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ f z
  ne : f z ≠ 0

/-- The coefficient of `x^n` in the logarithmic derivative at `s-x`. -/
def jet (n : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℂ :=
  (-1) ^ n / (n.factorial : ℂ) * iteratedDeriv n (logDeriv f) s

variable {f g : ℂ → ℂ} {s : ℂ}

theorem Clear.mul (hf : Clear f s) (hg : Clear g s) : Clear (f * g) s :=
  ⟨hf.analytic.mul hg.analytic, mul_ne_zero hf.ne hg.ne⟩

theorem Clear.zpow (hf : Clear f s) (k : ℤ) : Clear (f ^ k) s :=
  ⟨hf.analytic.zpow hf.ne, zpow_ne_zero _ hf.ne⟩

theorem Clear.logDeriv (hf : Clear f s) : AnalyticAt ℂ (_root_.logDeriv f) s :=
  hf.analytic.deriv.div hf.analytic hf.ne

theorem Clear.eventually (hf : Clear f s) : ∀ᶠ z in 𝓝 s, Clear f z := by
  filter_upwards [hf.analytic.eventually_analyticAt, hf.analytic.continuousAt.eventually_ne hf.ne]
    with z ha hn using ⟨ha, hn⟩

theorem jet_congr (h : f =ᶠ[𝓝 s] g) (n : ℕ) : jet n f s = jet n g s := by
  have he : logDeriv f =ᶠ[𝓝 s] logDeriv g := logDeriv_congr_nhds h
  rw [jet, jet, he.iteratedDeriv_eq n]

theorem jet_mul (hf : Clear f s) (hg : Clear g s) (n : ℕ) :
    jet n (f * g) s = jet n f s + jet n g s := by
  have h : logDeriv (f * g) =ᶠ[𝓝 s] logDeriv f + logDeriv g := by
    filter_upwards [hf.eventually, hg.eventually] with z ha hb
    exact logDeriv_mul _ ha.ne hb.ne ha.analytic.differentiableAt hb.analytic.differentiableAt
  rw [jet, h.iteratedDeriv_eq, iteratedDeriv_add hf.logDeriv.contDiffAt hg.logDeriv.contDiffAt,
    mul_add, jet, jet]

theorem jet_zpow (hf : Clear f s) (k : ℤ) (n : ℕ) :
    jet n (f ^ k) s = k * jet n f s := by
  have h : logDeriv (f ^ k) =ᶠ[𝓝 s] fun z => k * logDeriv f z := by
    filter_upwards [hf.eventually] with z hz using logDeriv_fun_zpow hz.analytic.differentiableAt k
  rw [jet, h.iteratedDeriv_eq, iteratedDeriv_const_mul _ hf.logDeriv.contDiffAt, jet, mul_left_comm]

theorem jet_shift (f : ℂ → ℂ) (s a : ℂ) (n : ℕ) :
    jet n (fun z => f (z + a)) s = jet n f (s + a) := by
  have h : logDeriv (fun z => f (z + a)) = fun z => logDeriv f (z + a) := by
    ext1 z
    rw [logDeriv_apply, deriv_comp_add_const, logDeriv_apply]
  rw [jet, h, iteratedDeriv_comp_add_const, jet]

@[simp] theorem jet_const (c : ℂ) (n : ℕ) (s : ℂ) : jet n (fun _ => c) s = 0 := by
  simp [jet, logDeriv_const]

private lemma reciprocal (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv n (fun x : ℂ => x⁻¹) z = (-1)^n * n.factorial * (z⁻¹)^(n+1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (fun x : ℂ => x⁻¹) =ᶠ[𝓝 z]
        fun x => (-1)^n * (n.factorial : ℂ) * (x⁻¹)^(n+1) := by
      filter_upwards [eventually_ne_nhds hz] with x hx using ih hx
    have hd := (((hasDerivAt_id' z).inv hz).pow (n+1)).const_mul ((-1)^n * (n.factorial : ℂ))
    rw [iteratedDeriv_succ, he.deriv_eq, Nat.factorial_succ]
    refine hd.deriv.trans ?_
    simp only [Pi.inv_apply]
    push_cast
    simp only [pow_succ, div_eq_mul_inv]
    ring

theorem jet_linear (n : ℕ) {ρ : ℂ} (h : s ≠ ρ) :
    jet n (fun x => x - ρ) s = ((s - ρ)⁻¹) ^ (n + 1) := by
  have he : logDeriv (fun x : ℂ => x - ρ) = fun x => (x - ρ)⁻¹ := by
    ext1 x
    rw [logDeriv_apply, (hasDerivAt_id' x |>.sub_const ρ).deriv, one_div]
  rw [jet, he, iteratedDeriv_comp_sub_const n (fun x : ℂ => x⁻¹)]
  dsimp only
  rw [reciprocal n (sub_ne_zero.mpr h)]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h1 : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  rw [← mul_assoc, div_mul_eq_mul_div, ← mul_assoc, h1, one_mul, div_self hn, one_mul]

end TruthMines.ZetaMultiplicity

end

/-!
## Grouping powers of prime ideals by their norm

A fixed rational prime power comes from at most one exponent for
each place above its prime. The cardinality bound suffices here.
-/

section

open TruthMines.Core.NumberTheory Arith NumberField
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K : Type} [Field K] [NumberField K]

def primePower (i : FinPlace K × ℕ) : ℕ := i.1.asIdeal.absNorm ^ (i.2 + 1)

theorem power_gt (i : FinPlace K × ℕ) : 1 < primePower i :=
  one_lt_pow₀ (NumberField.HeightOneSpectrum.one_lt_absNorm i.1) (by omega)

theorem power_log (i : FinPlace K × ℕ) :
    Real.log (primePower i) = ((i.2 : ℝ) + 1) * Real.log i.1.asIdeal.absNorm := by
  rw [primePower, Nat.cast_pow, Real.log_pow]
  push_cast
  rfl

private theorem same_prime {i j : FinPlace K × ℕ} (h : primePower i = primePower j) :
    i.1.resPrime.val = j.1.resPrime.val := by
  rw [primePower, primePower, i.1.absNorm_eq, j.1.absNorm_eq, ← pow_mul, ← pow_mul] at h
  have hd : i.1.resPrime.val ∣ j.1.resPrime.val := by
    refine i.1.resPrime.property.dvd_of_dvd_pow (n := j.1.f * (j.2 + 1)) ?_
    rw [← h]
    exact dvd_pow_self _ (mul_ne_zero i.1.f_pos.ne' (Nat.succ_ne_zero _))
  exact ((Nat.dvd_prime j.1.resPrime.property).mp hd).resolve_left i.1.resPrime.property.ne_one

/-- The coefficient of `n⁻ˢ` in the negative logarithmic derivative. -/
def mangoldt (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑' i : (primePower (K := K) ⁻¹' {n}), Real.log i.val.1.asIdeal.absNorm

theorem mangoldt_nonneg (K : Type) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ mangoldt K n :=
  tsum_nonneg fun i => Real.log_nonneg (by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm i.val.1).le)

theorem mangoldt_zero (K : Type) [Field K] [NumberField K] : mangoldt K 0 = 0 := by
  have : IsEmpty (primePower (K := K) ⁻¹' {0}) := by
    constructor
    intro i
    exact (one_pos.trans (power_gt i.val)).ne' i.property
  exact tsum_empty

theorem mangoldt_bound (K : Type) [Field K] [NumberField K] (n : ℕ) :
    mangoldt K n ≤ Module.finrank ℚ K * Real.log n := by
  let I := primePower (K := K) ⁻¹' {n}
  have hl : 0 ≤ Real.log n := by
    rcases n.eq_zero_or_pos with rfl | h
    · simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  rcases isEmpty_or_nonempty I with hI | ⟨i⟩
  · have : mangoldt K n = 0 := tsum_empty
    rw [this]
    positivity
  obtain ⟨i⟩ := i
  let p := i.val.1.resPrime.val
  have : Fact p.Prime := ⟨i.val.1.resPrime.property⟩
  let J := pPlaces K p
  let g (j : I) : J := ⟨j.val.1, mem_pPlaces.mpr
    (same_prime ((show primePower j.val = n from j.property).trans
      (show primePower i.val = n from i.property).symm))⟩
  have hg : Function.Injective g := by
    intro j k he
    have hu : j.val.1 = k.val.1 := congrArg Subtype.val he
    have h : primePower j.val = primePower k.val := (show primePower j.val = n from j.property).trans
      (show primePower k.val = n from k.property).symm
    rw [primePower, primePower, hu] at h
    have hv := Nat.pow_right_injective (NumberField.HeightOneSpectrum.one_lt_absNorm k.val.1) h
    exact Subtype.ext (Prod.ext hu (Nat.succ.inj hv))
  let _ : Fintype I := Fintype.ofInjective g hg
  have hcard : Fintype.card I ≤ Module.finrank ℚ K := by
    refine (Fintype.card_le_of_injective g hg).trans ?_
    rw [Fintype.card_coe]
    exact card_pPlaces_le K p
  change (∑' j : I, Real.log j.val.1.asIdeal.absNorm) ≤ _
  rw [tsum_fintype]
  apply le_trans (b := ∑ _j : I, Real.log n)
  · apply Finset.sum_le_sum
    intro j _
    apply Real.log_le_log (by exact_mod_cast (one_pos.trans
      (NumberField.HeightOneSpectrum.one_lt_absNorm j.val.1)))
    rw [← (show primePower j.val = n from j.property)]
    exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero _) _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hl

end TruthMines.ZetaMultiplicity

end

/-!
## An additive functional on products

Evaluate the triangular sum of logarithmic derivatives at two points.
The correction involving the log modulus forces a positive contribution
from every zero on the critical line.
-/

section

open Complex Filter Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- A triangular average of derivatives, with their Taylor normalization. -/
def triangle (N : ℕ) (f : ℂ → ℂ) (s : ℂ) : ℝ :=
  ∑ n ∈ range N, ((N : ℝ) - n) * (jet n f s).re

/-- Four evaluation points of the functional. -/
def sites (s : ℂ) : Set ℂ := {s, s + 2, -1, -2}

/-- The zero-counting functional at the point `s`. -/
def probe (N : ℕ) (s : ℂ) (f : ℂ → ℂ) (c : ℝ := 100) : ℝ :=
  c * N * rise (fun z => Real.log ‖f z‖) s + (triangle N f s - triangle N f (s + 2))

variable {f g : ℂ → ℂ} {s : ℂ} (N : ℕ)

theorem triangle_congr (h : f =ᶠ[𝓝 s] g) : triangle N f s = triangle N g s :=
  sum_congr rfl fun n _ => by rw [jet_congr h]

theorem triangle_mul (hf : Clear f s) (hg : Clear g s) :
    triangle N (f * g) s = triangle N f s + triangle N g s := by
  simp only [triangle, jet_mul hf hg, add_re, mul_add, sum_add_distrib]

theorem triangle_shift (f : ℂ → ℂ) (s a : ℂ) :
    triangle N (fun z => f (z + a)) s = triangle N f (s + a) := by
  simp only [triangle, jet_shift]

@[simp] theorem triangle_const (c : ℂ) (s : ℂ) : triangle N (fun _ => c) s = 0 := by
  simp [triangle]

theorem triangle_linear {ρ : ℂ} (h : s ≠ ρ) :
    triangle N (fun x => x - ρ) s = fejer N (s - ρ)⁻¹ := by
  simp only [triangle, jet_linear _ h, fejer]

theorem triangle_zpow (hf : Clear f s) (k : ℤ) :
    triangle N (f ^ k) s = k * triangle N f s := by
  rw [triangle, triangle, mul_sum]
  apply sum_congr rfl
  intro n _
  rw [jet_zpow hf, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, mul_left_comm]

variable {c : ℝ}

theorem probe_congr (h : ∀ z ∈ sites s, f =ᶠ[𝓝 z] g) : probe N s f c = probe N s g c := by
  rw [probe, probe, triangle_congr N (h s (by simp [sites])),
    triangle_congr N (h (s+2) (by simp [sites])), rise, rise]
  simp only [(h s (by simp [sites])).eq_of_nhds, (h (s+2) (by simp [sites])).eq_of_nhds,
    (h (-1) (by simp [sites])).eq_of_nhds, (h (-2) (by simp [sites])).eq_of_nhds]

theorem probe_mul (hf : ∀ z ∈ sites s, Clear f z) (hg : ∀ z ∈ sites s, Clear g z) :
    probe N s (f * g) c = probe N s f c + probe N s g c := by
  have he (z) (h : z ∈ sites s) : Real.log ‖(f * g) z‖ =
      Real.log ‖f z‖ + Real.log ‖g z‖ := by
    rw [Pi.mul_apply, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hf z h).ne)
      (norm_ne_zero_iff.mpr (hg z h).ne)]
  rw [probe, probe, probe, triangle_mul N (hf s (by simp [sites])) (hg s (by simp [sites])),
    triangle_mul N (hf (s + 2) (by simp [sites])) (hg (s+2) (by simp [sites])), rise, rise, rise,
    he s (by simp [sites]), he (s+2) (by simp [sites]), he (-1) (by simp [sites]),
    he (-2) (by simp [sites])]
  ring

theorem probe_zpow (hf : ∀ z ∈ sites s, Clear f z) (k : ℤ) :
    probe N s (f ^ k) c = k * probe N s f c := by
  rw [probe, probe, triangle_zpow N (hf s (by simp [sites])),
    triangle_zpow N (hf (s+2) (by simp [sites]))]
  simp only [rise, Pi.pow_apply, norm_zpow, Real.log_zpow]
  ring

theorem probe_linear {ρ : ℂ} (h : ρ ∉ sites s) :
    probe N s (fun z => z - ρ) c = kernel N s ρ c := by
  have hl : s ≠ ρ := by rintro rfl; simp [sites] at h
  have hr : s+2 ≠ ρ := by rintro rfl; simp [sites] at h
  rw [probe, kernel, triangle_linear N hl, triangle_linear N hr]

theorem probe_product {S : Finset ℂ} (m : ℂ → ℤ) (h : ∀ ρ ∈ S, ρ ∉ sites s) :
    (∀ z ∈ sites s, Clear (∏ ρ ∈ S, (fun x => x - ρ) ^ m ρ) z) ∧
    probe N s (∏ ρ ∈ S, (fun x => x - ρ) ^ m ρ) c =
      ∑ ρ ∈ S, (m ρ : ℝ) * kernel N s ρ c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    refine ⟨fun z _ => ⟨analyticAt_const, one_ne_zero⟩, ?_⟩
    change probe N s (fun _ => 1) c = 0
    simp [probe, rise]
  | @insert a S ha ih =>
    obtain ⟨hu, he⟩ := ih (fun ρ hρ => h _ (mem_insert_of_mem hρ))
    have hh := h a (mem_insert_self ..)
    have hc : ∀ z ∈ sites s, Clear (fun x => x - a) z :=
      fun z hz => ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr (by rintro rfl; exact hh hz)⟩
    rw [prod_insert ha, sum_insert ha]
    refine ⟨fun z hz => ((hc _ hz).zpow _).mul (hu z hz), ?_⟩
    rw [probe_mul N (fun z hz => (hc z hz).zpow _) hu, he, probe_zpow N hc, probe_linear N hh]

end TruthMines.ZetaMultiplicity

end

/-!
## EulerBound
-/

section

/-! # Uniform bounds away from the pole by the Euler product -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Arith.Prime.PIT.Analytic Filter

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem zeta_clear {s : ℂ} (hs : 1 < s.re) : Clear (zeta K) s := by
  let := Thesis.assemblyStepLTheory.{0}
  exact ⟨zeta_analytic K (by rintro rfl; simp at hs), Hecke.L_ne_zero _ _ hs⟩

private lemma log_inv {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    -Real.log ‖zeta K s‖ ≤ ∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ)) := by
  let := Thesis.assemblyStepLTheory.{0}
  have h : 1 < s.re := by linarith
  have he : HasProd (fun v : FinPlace K => d v s) (zeta K s)⁻¹ := by
    refine (Tendsto.inv₀ ((1 : Hecke K).L_empty_hasProd h) (zeta_clear K h).ne).congr ?_
    intro t
    simp [d_eq]
  have hu : Summable (fun v : FinPlace K => normReal v ^ (-(3/2 : ℝ))) :=
    FinPlace.summable_absNorm K (by norm_num)
  rw [← Real.log_inv, ← norm_inv]
  apply le_trans (b := Real.log (Real.exp (∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ)))))
    _ (Real.log_exp _).le
  apply Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero (zeta_clear K h).ne))
  refine le_of_tendsto_of_tendsto he.norm hu.hasSum.rexp (Eventually.of_forall ?_)
  intro t
  dsimp only [Function.comp_apply]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  refine (norm_add_le (1 : ℂ) (-x v s)).trans ?_
  rw [norm_one, norm_neg, add_comm]
  exact (add_le_add_left (x_bound v hs) _).trans (Real.add_one_le_exp _)

theorem zeta_log_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 3 / 2 ≤ s.re → |Real.log ‖zeta K s‖| ≤ C := by
  let A := Real.log ‖dedekindZeta K (3 / 2 : ℝ)‖
  let B := ∑' v : FinPlace K, normReal v ^ (-(3/2 : ℝ))
  refine ⟨|A| + |B|, by positivity, fun s hs => abs_le.mpr ⟨?_, ?_⟩⟩
  · have hb : -Real.log ‖zeta K s‖ ≤ B := log_inv K hs
    linarith [le_abs_self B, abs_nonneg A]
  · have h : 1 < s.re := by linarith
    have hu : Real.log ‖zeta K s‖ ≤ A := by
      apply Real.log_le_log (norm_pos_iff.mpr (zeta_clear K h).ne)
      rw [zeta_eq K h]
      exact majorize K (by norm_num) hs
    linarith [le_abs_self A, abs_nonneg B]

theorem zeta_increment :
    ∃ C : ℝ, ∀ s : ℂ, s.re = 3 / 2 → Real.log ‖zeta K (s + 2)‖ - Real.log ‖zeta K s‖ ≤ C := by
  obtain ⟨C, _, hc⟩ := zeta_log_bound K
  exact ⟨2 * C, fun s hs => by linarith [(abs_le.mp (hc s hs.ge)).1,
    (abs_le.mp (hc (s+2) (by norm_num [hs]))).2]⟩

end TruthMines.ZetaMultiplicity

end

/-!
## An analytic logarithm up to an affine function

We need bounds on high derivatives on a fixed disk. Lift the log modulus
to an analytic function and remove its value and first derivative at
the base point. The resulting function tends uniformly to zero on every
fixed disk as the radius grows and the log modulus is subquadratic.
-/

section

open Complex Metric Filter InnerProductSpace Set
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- An analytic lift of the log modulus determines the logarithmic derivative. -/
theorem derivative_of_lift {f h : ℂ → ℂ} {s : ℂ} {c : ℝ} (hf : Clear f s)
    (hh : AnalyticAt ℂ h s) (he : ∀ᶠ z in 𝓝 s, Real.log ‖f z‖ = (h z).re + c) :
    logDeriv f s = deriv h s := by
  let g (z : ℂ) := f z / exp (h z)
  have hn : ∀ᶠ z in 𝓝 s, ‖g z‖ = Real.exp c := by
    filter_upwards [he, hf.eventually] with z hz hcz
    have hu := congrArg Real.exp hz
    rw [Real.exp_log (norm_pos_iff.mpr hcz.ne), Real.exp_add] at hu
    rw [show g z = _ from rfl, norm_div, norm_exp, hu, mul_div_cancel_left₀ _
      (Real.exp_pos _).ne']
  have hm : IsLocalMax (norm ∘ g) s := by
    filter_upwards [hn] with z hz using hz.trans_le (hn.self_of_nhds.symm.le)
  have hd : AnalyticAt ℂ g s := hf.analytic.div hh.cexp (exp_ne_zero _)
  have hc : g =ᶠ[𝓝 s] fun _ => g s :=
    eventually_eq_of_isLocalMax_norm
      (hd.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hm
  have heq : f =ᶠ[𝓝 s] fun z => g s * exp (h z) := by
    filter_upwards [hc] with z hu
    exact (div_eq_iff (exp_ne_zero _)).mp hu
  have hv := (hh.differentiableAt.hasDerivAt.cexp).const_mul (g s)
  rw [logDeriv_apply, heq.deriv_eq, hv.deriv, ← mul_assoc, ← heq.eq_of_nhds,
    mul_div_cancel_left₀ _ hf.ne]

/-- On the smaller disk we may subtract a complex affine function,
with the remaining log modulus represented by a small analytic lift. -/
theorem flat_log {f : ℂ → ℂ} {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * R), f (z - 1) ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖f (z - 1)‖ - Real.log ‖f (0 - 1)‖ ≤ M) :
    ∃ (H : ℂ → ℂ) (v : ℂ) (c : ℝ), ∀ z ∈ ball (-1 : ℂ) R,
      AnalyticAt ℂ H z ∧ ‖H z‖ ≤ 4 * (M / R ^ 2) * ‖z + 1‖ ^ 2 ∧
      Real.log ‖f z‖ = (H z + (z + 1) * v).re + c ∧
      logDeriv f z = deriv H z + v := by
  let u (z : ℂ) := Real.log ‖f (z - 1)‖
  have ha : HarmonicOnNhd u (ball 0 (2 * R)) := by
    intro z hz
    have h : AnalyticAt ℂ (fun w : ℂ => f (w - 1)) z :=
      (hf _).comp (analyticAt_id.sub analyticAt_const)
    exact h.harmonicAt_log_norm (hn z hz)
  obtain ⟨k, hk, he⟩ := ha.exists_analyticOnNhd_ball_re_eq
  let g (z : ℂ) := k z - k 0
  have hg : AnalyticOnNhd ℂ g (ball 0 (2 * R)) := fun z hz => (hk z hz).sub analyticAt_const
  have bg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : (g z).re = u z - u 0 :=
    (sub_re _ _).trans (congrArg₂ (· - ·) (he hz) (he (mem_ball_self (by positivity))))
  have bb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M} :=
    fun z hz => (bg z hz).trans_le (hb z hz)
  let v := deriv g 0
  let H (z : ℂ) := g (z + 1) - (z + 1) * v
  have sm (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) : z + 1 ∈ ball (0 : ℂ) R := by
    rwa [mem_ball_zero_iff, ← sub_neg_eq_add, ← dist_eq_norm_sub]
  have lg (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) : z + 1 ∈ ball (0 : ℂ) (2 * R) :=
    ball_subset_ball (by linarith : R ≤ 2 * R) (sm z hz)
  have eq (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) :
      Real.log ‖f z‖ = (H z + (z + 1) * v).re + u 0 := by
    change _ = (g (z + 1) - _ + _).re + _
    rw [sub_add_cancel, bg _ (lg z hz), sub_add_cancel]
    simp [u]
  refine ⟨H, v, u 0, fun z hz => ?_⟩
  have hs : AnalyticAt ℂ (fun z : ℂ => z + 1) z := analyticAt_id.add analyticAt_const
  have hd : AnalyticAt ℂ H z :=
    ((hg _ (lg z hz)).comp (f := fun z => z + 1) hs).sub (hs.mul analyticAt_const)
  refine ⟨hd, affine_bound hm hr hg.differentiableOn bb (sub_self _) (sm z hz), eq z hz, ?_⟩
  have ne : Clear f z := ⟨hf z, by simpa using hn _ (lg z hz)⟩
  have hv := (hasDerivAt_id' z |>.add_const 1).mul_const v
  have hl := hd.add (hs.mul (analyticAt_const (v := v)))
  exact (derivative_of_lift ne hl (c := u 0)
    (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using eq w hw)).trans
      ((hd.differentiableAt.hasDerivAt.add hv).deriv.trans (by rw [one_mul]))

end TruthMines.ZetaMultiplicity

end

/-!
## A two-step shift of the archimedean factors

The shift is a product of linear factors and a constant. This avoids
any estimates of the gamma function in the vertical direction.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Form of the multiplier in the shift by two. -/
def multiplier (c : ℂ) (a b : ℕ) (s : ℂ) := c * (s - 0) ^ a * (s - (-1)) ^ b

variable {K : Type} [Field K] [NumberField K]

private lemma shift_factor (w : InfinitePlace K) :
    ∃ (c : ℂ) (a b : ℕ), c ≠ 0 ∧ a + b = w.mult ∧ ∀ s : ℂ, 0 < s.re →
      (1 : Hecke K).gammaFactor w (s+2) =
        (1 : Hecke K).gammaFactor w s * multiplier c a b s := by
  let c : ℂ := 1 / 2 / (Real.pi : ℂ)
  have hc : c ≠ 0 := by
    have := ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold c
    exact div_ne_zero (by norm_num) this
  by_cases hw : w.IsReal
  · refine ⟨c, 1, 0, hc, (InfinitePlace.mult_isReal ⟨w, hw⟩).symm, fun s hs => ?_⟩
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    simp only [Hecke.gammaFactor, ite_eq_left hw, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Gammaℝ_add_two hn, multiplier, c, div_eq_mul_inv]
    ring
  · refine ⟨c*c, 1, 1, mul_ne_zero hc hc,
        (InfinitePlace.mult_isComplex ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).symm, fun s hs => ?_⟩
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    have hu : s + 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at this
      linarith
    simp only [Hecke.gammaFactor, ite_eq_right hw, multiplier, c, div_eq_mul_inv]
    rw [show s + 2 = s + 1 + 1 by ring, Gammaℂ_add_one hu, Gammaℂ_add_one hn]
    simp only [div_eq_mul_inv]
    ring

theorem shift_arch (K : Type) [Field K] [NumberField K] :
    ∃ (c : ℂ) (a b : ℕ), c ≠ 0 ∧ a + b = Module.finrank ℚ K ∧ ∀ s : ℂ, 0 < s.re →
      arch K (s + 2) = arch K s * multiplier c a b s := by
  classical
  rw [← InfinitePlace.sum_mult_eq]
  unfold arch
  induction (univ : Finset (InfinitePlace K)) using Finset.induction_on with
  | empty => exact ⟨1, 0, 0, one_ne_zero, by simp, fun _ _ => by simp [multiplier]⟩
  | @insert w t hw ih =>
    obtain ⟨c, a, b, hc, ht, he⟩ := ih
    obtain ⟨d, m, n, hd, hr, hu⟩ := shift_factor w
    refine ⟨d*c, m+a, n+b, mul_ne_zero hd hc, by rw [sum_insert hw, ← ht, ← hr]; omega, fun s hs => ?_⟩
    rw [prod_insert hw, prod_insert hw, he s hs, hu s hs]
    simp only [multiplier, pow_add]
    ring

variable {c s : ℂ} {a b : ℕ}

private lemma clear_factors (hs : 0 < s.re) :
    Clear (fun z => z - 0) s ∧ Clear (fun z => z - (-1)) s := by
  constructor <;> refine ⟨analyticAt_id.sub analyticAt_const, sub_ne_zero.mpr ?_⟩ <;>
    rintro rfl <;> norm_num at hs

theorem multiplier_clear (hc : c ≠ 0) (a b : ℕ) (hs : 0 < s.re) :
    Clear (multiplier c a b) s := by
  obtain ⟨h₁, h₂⟩ := clear_factors hs
  have hh : Clear (fun _ => c) s := ⟨analyticAt_const, hc⟩
  have hp := (hh.mul (h₁.zpow a)).mul (h₂.zpow b)
  simp only [zpow_natCast] at hp
  exact hp

theorem multiplier_triangle (hc : c ≠ 0) (a b N : ℕ) (hs : 0 < s.re) (ht : 2 ≤ |s.im|) :
    |triangle N (multiplier c a b) s| ≤ (a + (b : ℝ)) * N := by
  obtain ⟨h₁, h₂⟩ := clear_factors hs
  have hh : Clear (fun _ => c) s := ⟨analyticAt_const, hc⟩
  have he : multiplier c a b = ((fun _ => c) * ((fun z => z - 0) ^ (a : ℤ))) *
      ((fun z => z - (-1)) ^ (b : ℤ)) := by ext1 z; simp [multiplier]
  have hl : 2 ≤ ‖s - 0‖ := le_trans (by simpa) (abs_im_le_norm _)
  have hr : 2 ≤ ‖s - (-1)‖ := le_trans (by simpa) (abs_im_le_norm _)
  rw [he, triangle_mul N (hh.mul (h₁.zpow _)) (h₂.zpow _), triangle_mul N hh (h₁.zpow _),
    triangle_const, zero_add, triangle_zpow N h₁, triangle_zpow N h₂,
    triangle_linear N (sub_ne_zero.mp h₁.ne), triangle_linear N (sub_ne_zero.mp h₂.ne)]
  push_cast
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (fejer_small N hl) (by positivity))
    (mul_le_mul_of_nonneg_left (fejer_small N hr) (by positivity))

theorem multiplier_log (hc : c ≠ 0) (a b : ℕ) (hs : s.re = 3 / 2) :
    Real.log ‖multiplier c a b s‖ ≤ Real.log ‖c‖ + (a + (b : ℝ)) * Real.log (|s.im| + 3) := by
  have hx : 0 < s.re := by linarith
  obtain ⟨h₁, h₂⟩ := clear_factors hx
  have hp : 0 < ‖s - 0‖ := norm_pos_iff.mpr h₁.ne
  have hq : 0 < ‖s - (-1)‖ := norm_pos_iff.mpr h₂.ne
  have hl : ‖s - 0‖ ≤ |s.im| + 3 := by
    rw [sub_zero]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hx]
    linarith
  have hr : ‖s - (-1)‖ ≤ |s.im| + 3 := by
    apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [hs]
    linarith
  rw [multiplier, norm_mul, norm_mul, norm_pow, norm_pow, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp.ne')) (pow_ne_zero _ hq.ne'),
    Real.log_mul (norm_ne_zero_iff.mpr hc) (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow,
    add_assoc, add_mul]
  exact add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hp hl) (by positivity))
    (mul_le_mul_of_nonneg_left (Real.log_le_log hq hr) (by positivity))) _

end TruthMines.ZetaMultiplicity

end

/-!
## Dirichlet series of the logarithmic derivative

Expand each Euler factor in the absolutely convergent half-plane.
Absolute convergence of the series over pairs follows from the
logarithmic derivative at the real part of the argument.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT
open Arith.Prime.PIT.Analytic Filter Complex LSeries

namespace TruthMines.ZetaMultiplicity

variable {K : Type} [Field K] [NumberField K] {s : ℂ}

private def primeTerm (s : ℂ) (i : FinPlace K × ℕ) : ℂ :=
  Real.log (normReal i.1) * x i.1 s ^ (i.2 + 1)

private lemma at_place (v : FinPlace K) (hs : 1 < s.re) :
    HasSum (fun k : ℕ => primeTerm s (v, k)) (logDeriv (d v) s) := by
  have hx : ‖x v s‖ < 1 := (x_small v hs.le).trans_lt
    (inv_lt_one_of_one_lt₀ (by linarith [norm_two v]))
  have hd : HasDerivAt (d v) (x v s * Real.log (normReal v)) s := by
    unfold d x
    simpa using (((((hasDerivAt_id' s).neg.mul_const
      (Real.log (normReal v) : ℂ)).cexp).neg).const_add 1)
  have he := (hasSum_geometric_of_norm_lt_one hx).mul_left (x v s * Real.log (normReal v))
  rw [logDeriv_apply, hd.deriv, div_eq_mul_inv, d, ← sub_eq_add_neg]
  refine he.congr_fun ?_
  intro n
  simp only [primeTerm, pow_succ]
  ring

private lemma prime_norm (s : ℂ) (i : FinPlace K × ℕ) :
    ‖primeTerm s i‖ = (primeTerm s.re i).re := by
  have hp : 0 ≤ Real.log (normReal i.1) := Real.log_nonneg (by linarith [norm_two i.1])
  rw [primeTerm, primeTerm, norm_mul, norm_real, Real.norm_of_nonneg hp, norm_pow,
    x, x, norm_exp, ← ofReal_neg, ← ofReal_mul, ← ofReal_exp, ← ofReal_pow, ← ofReal_mul,
    ofReal_re, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private lemma prime_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    HasSum (primeTerm (K := K) s) (logDeriv (zeta K)⁻¹ s) := by
  let := Thesis.assemblyStepLTheory.{0}
  have hr : 1 < (s.re : ℂ).re := hs
  have hsum : Summable (fun i : FinPlace K × ℕ => ‖primeTerm s i‖) := by
    simp_rw [prime_norm]
    have hn : 0 ≤ fun i : FinPlace K × ℕ => (primeTerm s.re i).re := by
      intro i
      change 0 ≤ (primeTerm s.re i).re
      rw [← prime_norm s i]
      exact norm_nonneg _
    apply (summable_prod_of_nonneg hn).mpr
    have h := fun v : FinPlace K => Complex.hasSum_re (at_place v hr)
    refine ⟨fun v => (h v).summable, ?_⟩
    exact (Complex.hasSum_re (logDerivative K hr)).summable.congr fun v => (h v).tsum_eq.symm
  have ht := hsum.of_norm
  rw [← (show HasSum _ (logDeriv (zeta K)⁻¹ s) from logDerivative K hs).tsum_eq]
  have he := ht.tsum_prod
  simp_rw [(at_place _ hs).tsum_eq] at he
  exact he ▸ ht.hasSum

private lemma primeTerm_eq (s : ℂ) (i : FinPlace K × ℕ) :
    primeTerm s i = Real.log (normReal i.1) / (primePower i : ℂ)^s := by
  have hp := one_pos.trans (power_gt i)
  rw [primeTerm, x, ← Complex.exp_nat_mul, div_eq_mul_inv, cpow_def_of_ne_zero
    (Nat.cast_ne_zero.mpr hp.ne'), ← exp_neg, ← ofReal_natCast (primePower i), ← ofReal_log (Nat.cast_nonneg (primePower i)),
    power_log, ofReal_mul, ofReal_add, ofReal_natCast, ofReal_one, normReal]
  push_cast
  ring_nf

/-- Rational indexing of the ideal von Mangoldt function. -/
def coefficients (K : Type) [Field K] [NumberField K] (n : ℕ) : ℂ := mangoldt K n

theorem log_series (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    LSeriesHasSum (coefficients K) s (logDeriv (zeta K)⁻¹ s) := by
  refine ((prime_sum K hs).tsum_fiberwise primePower).congr_fun ?_
  intro n
  rw [term_def]
  by_cases hn : n = 0
  · have : IsEmpty (primePower (K := K) ⁻¹' {n}) := by
      constructor
      intro i
      exact (one_pos.trans (power_gt i.val)).ne' ((show primePower i.val = n from i.property).trans hn)
    simp [hn, tsum_empty]
  rw [ite_eq_right hn, coefficients, mangoldt, ofReal_tsum, div_eq_mul_inv, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [primeTerm_eq, show primePower i.val = n from i.property, div_eq_mul_inv]
  rfl

theorem log_abscissa (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    abscissaOfAbsConv (coefficients K) < s.re := by
  obtain ⟨r, hr, hu⟩ := exists_between hs
  exact (log_series K (s := r) hr).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
    (by simpa using hu)

theorem inv_log (K : Type) [Field K] [NumberField K] (hs : 1 < s.re) :
    logDeriv (zeta K)⁻¹ s = -logDeriv (zeta K) s := by
  change logDeriv (fun z => (zeta K z)⁻¹) s = _
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul] using
    logDeriv_fun_zpow (zeta_clear K hs).analytic.differentiableAt (-1)

open scoped Topology

/-- The absolutely convergent real series to the right of the pole. -/
def mass (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  (logDeriv (zeta K)⁻¹ x).re

theorem mass_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ => mass K (1 + 1/n) / n) atTop (𝓝 1) := by
  let := Thesis.assemblyStepLTheory.{0}
  obtain ⟨g, hg, he⟩ := pole K 1
  rw [res_one] at he
  have ht : Tendsto (fun n : ℕ => ((1 / n : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz := ht.const_add 1
  rw [add_zero] at hz
  have hw : Tendsto (fun n : ℕ => (1 : ℂ) + ↑(1 / n : ℝ)) atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [hn.ne']
  have hl := (continuous_re.tendsto _).comp ((ht.mul (hg.tendsto.comp hz)).const_add 1)
  rw [zero_mul, add_zero, one_re] at hl
  apply hl.congr'
  filter_upwards [hw.eventually he, eventually_gt_atTop 0] with n hr hn
  change _ = (logDeriv (L K)⁻¹ (↑(1 + 1/n : ℝ))).re / n
  simp only [Function.comp_apply, ofReal_add, ofReal_one, hr, add_sub_cancel_left, Int.cast_one]
  conv_rhs => rw [div_eq_inv_mul, ← one_div (n : ℝ), ← re_ofReal_mul]
  congr 1
  have : ((1 / n : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem mass_le (K : Type) [Field K] [NumberField K] :
    ∀ᶠ n : ℕ in atTop, mass K (1 + 1/n) ≤ 2*n := by
  filter_upwards [(mass_limit K).eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    eventually_gt_atTop 0] with n h hn
  exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h).le

end TruthMines.ZetaMultiplicity

end

/-!
## ProbeBound
-/

section

/-! # Estimate for the zero-free factor by Cauchy's inequalities -/


open Complex Filter Metric Set Finset
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable {s : ℂ} {f H : ℂ → ℂ} {v : ℂ} {B : ℝ}

private lemma jet_bound {z : ℂ} (n : ℕ)
    (hh : ∀ w ∈ closedBall z 1, AnalyticAt ℂ H w ∧ ‖H w‖ ≤ B)
    (he : ∀ᶠ w in 𝓝 z, logDeriv f w = deriv H w + v) :
    ‖jet n f z - (if n = 0 then v else 0)‖ ≤ (n + 1 : ℝ) * B := by
  have hc : DiffContOnCl ℂ H (ball z 1) := by
    refine ⟨fun x hx => (hh _ (ball_subset_closedBall hx)).1.differentiableAt.differentiableWithinAt, ?_⟩
    exact fun x hx => (hh _ (closure_ball_subset_closedBall hx)).1.continuousAt.continuousWithinAt
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n + 1) zero_lt_one hc
    (fun x hx => (hh x (sphere_subset_closedBall hx)).2)
  rw [one_pow, div_one, Nat.factorial_succ] at h
  have hn : (0 : ℝ) < n.factorial := by positivity
  have hx : logDeriv f =ᶠ[𝓝 z] deriv H + fun _ => v := he
  have ha := (hh _ (mem_closedBall_self zero_le_one)).1
  have heq : jet n f z - (if n = 0 then v else 0) =
      (-1)^n / (n.factorial : ℂ) * iteratedDeriv (n+1) H z := by
    rw [jet, hx.iteratedDeriv_eq n, iteratedDeriv_add ha.deriv.contDiffAt
      analyticAt_const.contDiffAt, ← iteratedDeriv_succ', iteratedDeriv_const]
    split_ifs with h0
    · simp [h0]
    · simp
  rw [heq, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast,
    one_div, inv_mul_le_iff₀ hn]
  push_cast at h
  exact h.trans_eq (by ring)

private lemma triangle_bound (N : ℕ) (hB : 0 ≤ B)
    (h : ∀ z ∈ sites s, ∀ n : ℕ, ‖jet n f z - (if n = 0 then v else 0)‖ ≤ (n+1 : ℝ) * B) :
    |triangle N f s - triangle N f (s+2)| ≤ 2 * (N : ℝ)^3 * B := by
  rw [triangle, triangle, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _n ∈ range N, (N : ℝ) * (2 * N * B) := by
      refine sum_le_sum fun n hn => ?_
      have hx : (n : ℝ) + 1 ≤ N := by exact_mod_cast mem_range.mp hn
      have hu := abs_le.mp ((abs_re_le_norm _).trans (h s (by simp [sites]) n))
      have hv := abs_le.mp ((abs_re_le_norm _).trans (h (s+2) (by simp [sites]) n))
      rw [sub_re] at hu hv
      rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (N : ℝ) - n)]
      exact mul_le_mul (sub_le_self _ (Nat.cast_nonneg _))
        (abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right hx hB]))
          (abs_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

private lemma rise_bound {c : ℝ} (h : ∀ z ∈ sites s,
    ‖H z‖ ≤ B ∧ Real.log ‖f z‖ = (H z + (z + 1) * v).re + c) :
    |rise (fun z => Real.log ‖f z‖) s| ≤ 6 * B := by
  have hl (z) (hz : z ∈ sites s) := abs_le.mp ((abs_re_le_norm _).trans (h z hz).1)
  have he : rise (fun z => Real.log ‖f z‖) s = rise (fun z => (H z).re) s := by
    rw [rise, rise, (h s (by simp [sites])).2, (h (s+2) (by simp [sites])).2,
      (h (-1) (by simp [sites])).2, (h (-2) (by simp [sites])).2]
    norm_num [mul_re]
    ring
  rw [he, rise, abs_le]
  constructor <;> linarith [hl s (by simp [sites]), hl (s+2) (by simp [sites]),
    hl (-1) (by simp [sites]), hl (-2) (by simp [sites])]

theorem site_norm {z : ℂ} (hz : z ∈ sites s) : ‖z‖ ≤ ‖s‖ + 2 := by
  simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · linarith
  · simpa using norm_add_le s (2 : ℂ)
  · rw [norm_neg, norm_one]
    linarith [norm_nonneg s]
  · rw [norm_neg, norm_ofNat]
    linarith [norm_nonneg s]

theorem probe_bound (N : ℕ) {c : ℝ} (hc : |c| ≤ 100) {R M : ℝ} (hr : ‖s‖ + 5 < R) (hm : 0 < M)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * R), f (z - 1) ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖f (z - 1)‖ - Real.log ‖f (0 - 1)‖ ≤ M) :
    |probe N s f c| ≤ (600 * N + 2 * (N : ℝ)^3) * (4 * (M / R^2) * (‖s‖ + 5)^2) := by
  obtain ⟨H, v, c, hd⟩ := flat_log (by linarith [norm_nonneg s]) hm hf hn hb
  let B := 4 * (M / R^2) * (‖s‖ + 5)^2
  have hp : 0 < R := by linarith [norm_nonneg s]
  have hB : 0 ≤ B := by unfold B; positivity
  have hw (z : ℂ) (hz : z ∈ sites s) (w : ℂ) (hw : w ∈ closedBall z 1) :
      ‖w + 1‖ ≤ ‖s‖ + 5 := by
    have hu := mem_closedBall.mp hw
    rw [dist_eq_norm_sub] at hu
    linarith [site_norm hz, norm_add_le w (1 : ℂ), norm_one (α := ℂ),
      norm_le_norm_sub_add w z]
  have hq (z : ℂ) (hz : z ∈ sites s) (w : ℂ) (h : w ∈ closedBall z 1) :
      w ∈ ball (-1 : ℂ) R := by
    rw [mem_ball, dist_eq_norm_sub, sub_neg_eq_add]
    exact (hw z hz w h).trans_lt hr
  have ht (z) (hz : z ∈ sites s) (w) (h : w ∈ closedBall z 1) :
      AnalyticAt ℂ H w ∧ ‖H w‖ ≤ B := by
    obtain ⟨ha, he, _⟩ := hd _ (hq z hz w h)
    exact ⟨ha, he.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw z hz w h) _) (by positivity))⟩
  have hu : |rise (fun z => Real.log ‖f z‖) s| ≤ 6 * B :=
    rise_bound (H := H) (v := v) (c := c) fun z hz =>
      ⟨(ht z hz z (mem_closedBall_self zero_le_one)).2,
        (hd z (hq z hz z (mem_closedBall_self zero_le_one))).2.2.1⟩
  have hv := triangle_bound (s := s) (f := f) (v := v) N hB (by
    intro z hz n
    refine jet_bound n (ht _ hz) ?_
    filter_upwards [closedBall_mem_nhds z zero_lt_one] with w h using (hd _ (hq z hz w h)).2.2.2)
  rw [probe]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)) hu
    (abs_nonneg _) (by positivity)
  exact (add_le_add h hv).trans_eq (by unfold B; ring)

end TruthMines.ZetaMultiplicity

end

/-!
## ProbeProduct
-/

section

/-! # A finite zero formula for the local counting kernel -/


open Complex Filter Metric Set
open scoped Topology

namespace TruthMines.ZetaMultiplicity

variable {s : ℂ}

theorem sites_outside (hs : 1 < s.re) {z : ℂ} (hz : z ∈ sites s) :
    z.re < 0 ∨ 1 < z.re := by
  simp only [sites, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num <;> right <;> linarith

theorem Regular.probe_estimate {f : ℂ → ℂ} (hf : Regular f) (hg : SmallGrowth f)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : |c| ≤ 100) (hn : ∀ z ∈ sites s, f z ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R)) →
      (∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) →
      (∀ w ∈ S, w ∉ sites s) →
      |probe N s f c - ∑ w ∈ S, (vanish f w : ℝ) * kernel N s w c| ≤ 1 := by
  let C := 600 * (N : ℝ) + 2 * (N : ℝ)^3
  let d := ‖s‖ + 5
  have hC : 0 < C := by unfold C; positivity
  have hd : 0 < d := by unfold d; positivity
  let ε := (4 * C * d^2)⁻¹
  have hp : 0 < ε := by unfold ε; positivity
  filter_upwards [eventually_gt_atTop d, hg ε hp] with R hR hb S hs hz hdj
  have hr := hd.trans hR
  obtain ⟨g, ha, hu, hv, he⟩ := hf.remove_bound hr hb hs hz
  have hm := probe_bound (s := s) N hc hR (by positivity) ha hu hv
  obtain ⟨hk, ht⟩ := probe_product N (c := c) (vanish f) hdj
  have hn' (z) (h : z ∈ sites s) : Clear g z :=
    ⟨ha z, left_ne_zero_of_mul (by rw [← he z (.inr (hn z h))]; exact hn z h)⟩
  have hh : ∀ z ∈ sites s, f =ᶠ[𝓝 z] g * (∏ ρ ∈ S, (fun x => x - ρ) ^ vanish f ρ) := by
    intro z h
    filter_upwards [(hf.analytic z).continuousAt.eventually_ne (hn z h)] with t hne
    rw [Pi.mul_apply, Finset.prod_apply]
    exact he t (.inr hne)
  rw [probe_congr N hh, probe_mul N hn' hk, ht, add_sub_cancel_right]
  refine hm.trans_eq ?_
  change C * (4 * (ε * R^2 / R^2) * d^2) = 1
  unfold ε
  field_simp

theorem StripFunction.probe_estimate {f : ℂ → ℂ} {d : ℝ} (hf : StripFunction f d)
    {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : |c| ≤ 100) (hs : 1 < s.re) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      hf.zeros R ⊆ S →
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R) ∧ (0 ≤ w.re ∧ w.re ≤ 1)) →
      |probe N s f c - ∑ w ∈ S, (vanish f w : ℝ) * kernel N s w c| ≤ 1 := by
  have hn : ∀ z ∈ sites s, f z ≠ 0 := by
    intro z h he
    rcases sites_outside hs h with ha | ha <;> linarith [hf.strip z he]
  filter_upwards [hf.toRegular.probe_estimate hf.growth hN hc hn] with R hR S hb hu
  refine hR S (fun z hz => (hu z hz).1) ?_ ?_
  · intro w hw hn
    rw [mem_closedBall, dist_comm, dist_eq_norm_sub] at hw
    exact hb <| (hf.mem_zeros R w).mpr ⟨hw, by by_contra ht; exact hn ((hf.vanish_iff w).mpr ht)⟩
  · intro w hw h
    rcases sites_outside hs h with ha | ha <;> linarith [(hu w hw).2]

end TruthMines.ZetaMultiplicity

end

/-!
## Fejér sums on a vertical line

On the circle of reciprocals of points of real part one, the triangular
sum is nonnegative without any additive correction. Its average over the
first M lengths controls the tails at all lengths. Two units to the right,
the leading term is instead a Poisson kernel.
-/

section

open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Poisson kernel without the factor of π. -/
def poisson (a y : ℝ) : ℝ := a / (a^2 + y^2)

variable {z : ℂ} {N M : ℕ}

private lemma vertical_geom (hz : z ≠ 0) (hd : z - 1 ≠ 0) (n : ℕ) :
    z⁻¹ * ∑ i ∈ range n, (z⁻¹) ^ i = (1 - (z⁻¹)^n) / (z - 1) := by
  rw [eq_div_iff hd, mul_comm z⁻¹, mul_assoc,
    show z⁻¹ * (z - 1) = -(z⁻¹ - 1) by field_simp; ring, mul_neg, geom_sum_mul]
  ring

private lemma closed_form (hz : z ≠ 0) (hd : z - 1 ≠ 0) (N : ℕ) :
    fejer N z⁻¹ = ((N : ℂ) / (z - 1) - (1 - (z⁻¹)^N) / (z - 1)^2).re := by
  induction N with
  | zero => simp [fejer]
  | succ N ih =>
    rw [fejer_succ, ih, vertical_geom hz hd, ← add_re]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
    ring_nf
    rw [mul_inv_cancel₀ hz]
    ring

private lemma inverse_le (hz : 1 ≤ z.re) : ‖z⁻¹‖ ≤ 1 := by
  have h := hz.trans (re_le_norm z)
  rwa [norm_inv, inv_le_one₀ (by linarith)]

private lemma numerator (hz : 1 ≤ z.re) (N : ℕ) : ‖1 - (z⁻¹)^N‖ ≤ 2 := by
  have h := pow_le_one₀ (norm_nonneg _) (inverse_le hz) (n := N)
  refine (norm_sub_le ..).trans ?_
  rw [norm_one, norm_pow]
  linarith

private lemma vertical (hz : z.re = 1) (N : ℕ) :
    z.im^2 * fejer N z⁻¹ = 1 - ((z⁻¹)^N).re := by
  by_cases hi : z.im = 0
  · have he : z = 1 := by apply Complex.ext <;> simp [hz, hi]
    simp [he]
  have h : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hi; simp at hi
  have he : (z - 1)^2 = -((z.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [sq, hz]
  rw [closed_form h hd, sub_re, he, div_neg, neg_re, div_ofReal_re, div_re]
  simp only [natCast_re, natCast_im, sub_re, hz, one_re, sub_self, mul_zero, zero_mul,
    add_zero, zero_div, zero_sub, neg_neg]
  field_simp

theorem fejer_vertical_nonneg (hz : z.re = 1) (N : ℕ) : 0 ≤ fejer N z⁻¹ := by
  by_cases hi : z.im = 0
  · have he : z = 1 := by apply Complex.ext <;> simp [hz, hi]
    have h := fejer_near (N := N) (inverse_le hz.ge) (by simp [he])
    exact (by positivity : 0 ≤ (N : ℝ)^2 / 4).trans h
  have h := re_le_norm ((z⁻¹)^N)
  rw [norm_pow] at h
  have hu := h.trans (pow_le_one₀ (norm_nonneg _) (inverse_le hz.ge))
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero hi)
  rw [vertical hz]
  exact sub_nonneg.mpr hu

theorem fejer_vertical_upper (hz : z.re = 1) (N : ℕ) : fejer N z⁻¹ ≤ (N : ℝ)^2 := by
  rw [fejer]
  calc
    _ ≤ ∑ _i ∈ range N, (N : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hn : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
      refine (mul_le_of_le_one_right (sub_nonneg.mpr hn) ?_).trans (sub_le_self _ (Nat.cast_nonneg _))
      refine (re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (inverse_le hz.ge)
    _ = _ := by simp [sq]

/-- Outside a window of radius 4/M the average of shorter sums majorizes
one fourth of the long sum. No hypothesis on their relative lengths is needed. -/
theorem fejer_vertical_tail (hz : z.re = 1) (h : 4 ≤ M * |z.im|) (N : ℕ) :
    M * fejer N z⁻¹ ≤ 4 * ∑ j ∈ range M, fejer (j+1) z⁻¹ := by
  have hi : z.im ≠ 0 := by intro e; rw [e, abs_zero, mul_zero] at h; norm_num at h
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro e; rw [sub_eq_zero.mp e] at hi; simp at hi
  have hb : (∑ j ∈ range M, ((z⁻¹)^(j+1)).re) ≤ (M : ℝ)/2 := by
    simp_rw [pow_succ']
    rw [← re_sum, ← mul_sum, vertical_geom hn hd]
    refine (re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd)]
    have hl := abs_im_le_norm (z-1)
    rw [sub_im, one_im, sub_zero] at hl
    linarith [numerator hz.ge M, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hi)
  rw [mul_left_comm, vertical hz, mul_left_comm _ (4 : ℝ), mul_sum]
  simp_rw [vertical hz]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hu := (re_le_norm _).trans (numerator hz.ge N)
  rw [sub_re, one_re] at hu
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]

theorem fejer_shift_error (hz : z.re = 3) (N : ℕ) :
    |fejer N z⁻¹ - N * poisson 2 z.im| ≤ poisson 2 z.im := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  have hd : z - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hz; norm_num at hz
  have hr : (z-1).re = 2 := by rw [sub_re, hz, one_re]; norm_num
  have hs : normSq (z-1) = 2^2 + z.im^2 := by
    rw [normSq_apply, hr, sub_im, one_im, sub_zero, sq, sq]
  have he : ((N : ℂ) / (z-1)).re = N * poisson 2 z.im := by
    rw [div_re, hr, hs, natCast_re, natCast_im, poisson]
    ring
  rw [closed_form hn hd, sub_re, he, sub_right_comm, sub_self, zero_sub, abs_neg]
  refine (abs_re_le_norm _).trans ?_
  rw [norm_div, norm_pow, ← normSq_eq_norm_sq, hs, poisson]
  exact div_le_div_of_nonneg_right (numerator (by linarith) N) (by positivity)

end TruthMines.ZetaMultiplicity

end

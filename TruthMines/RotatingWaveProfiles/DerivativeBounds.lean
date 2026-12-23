/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.PowerSeries.Basic
import TruthMines.RotatingWaveProfiles.TaylorSigns

/-!
# Factorial derivative bounds for solutions of the singular profile equation

A maximum principle for `x d/dx + c` and a majorant argument in weighted partial sums of power
series show that smooth solutions satisfy `|f^(k)| ≤ L k! / r^k` on every interval `[0,b]`, `b < 1`.
-/

open Set Filter Topology
open scoped Nat

namespace WaveProfile

/-- Maximum principle for the Euler operator `x d/dx + c` with `Re c > 0`. -/
theorem euler_norm_le {b C : ℝ} (hb : 0 ≤ b) {c : ℂ} (hc : 0 < c.re) {h h' N : ℝ → ℂ}
    (hh : ∀ x ∈ Icc (0 : ℝ) b, HasDerivAt h (h' x) x)
    (hN : ∀ x ∈ Icc (0 : ℝ) b, (x : ℂ) * h' x + c * h x = N x)
    (hC : ∀ x ∈ Icc (0 : ℝ) b, ‖N x‖ ≤ C) :
    ∀ x ∈ Icc (0 : ℝ) b, c.re * ‖h x‖ ≤ C := by
  have hcont : ContinuousOn (fun x => ‖h x‖) (Icc 0 b) := fun x hx =>
    (hh x hx).continuousAt.continuousWithinAt.norm
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hb⟩ hcont
  -- enough at the maximum point
  suffices hs : c.re * ‖h z‖ ≤ C by
    intro x hx
    exact (mul_le_mul_of_nonneg_left (hmax hx) hc.le).trans hs
  -- `q = |h|^2` has `z q'(z) ≥ 0`
  set q : ℝ → ℝ := fun x => (h x).re ^ 2 + (h x).im ^ 2 with hq
  have hqn : ∀ x, q x = ‖h x‖ ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hq]; ring
  have hre : HasDerivAt (fun x => (h x).re) (h' z).re z :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hh z hz))
  have him : HasDerivAt (fun x => (h x).im) (h' z).im z :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z (hh z hz))
  have hqd : HasDerivAt q (2 * ((h z).re * (h' z).re + (h z).im * (h' z).im)) z := by
    have := (hre.pow 2).add (him.pow 2)
    convert! this using 1
    push_cast; ring
  have hsign : 0 ≤ z * (2 * ((h z).re * (h' z).re + (h z).im * (h' z).im)) := by
    rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · refine mul_nonneg h0.le ?_
      have hlim := (hasDerivAt_iff_tendsto_slope.mp hqd).mono_left
        (nhdsWithin_mono z (fun x (hx : x < z) => ne_of_lt hx) : 𝓝[<] z ≤ 𝓝[≠] z)
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT h0] with x hx
      rw [slope_def_field]
      have h1 : q x ≤ q z := by
        rw [hqn, hqn]
        have : ‖h x‖ ≤ ‖h z‖ := hmax ⟨hx.1.le, hx.2.le.trans hz.2⟩
        gcongr
      exact div_nonneg_of_nonpos (by linarith) (by linarith [hx.2])
  -- take the real part of `conj h * equation`
  have heq := hN z hz
  have e1 : z * ((h z).re * (h' z).re + (h z).im * (h' z).im) + c.re * ‖h z‖ ^ 2
      = (h z).re * (N z).re + (h z).im * (N z).im := by
    rw [← hqn z, ← heq]
    simp only [hq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring
  have e2 : (h z).re * (N z).re + (h z).im * (N z).im ≤ ‖h z‖ * ‖N z‖ := by
    have h1 : (h z).re * (N z).re + (h z).im * (N z).im = ((starRingEnd ℂ) (h z) * N z).re := by
      simp [Complex.mul_re]
    rw [h1]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have e3 : c.re * ‖h z‖ ^ 2 ≤ ‖h z‖ * C := by
    have := mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg (h z))
    nlinarith
  rcases (norm_nonneg (h z)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact (norm_nonneg _).trans (hC z hz)
  · have : ‖h z‖ * (c.re * ‖h z‖) ≤ ‖h z‖ * C := by nlinarith
    exact le_of_mul_le_mul_left this h0

/-- `k!`-normalised derivative bounds on `[0,b]`, with the bounds collected in a power series. -/
def JetBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℝ) (u : ℝ → E)
    (c : PowerSeries ℝ) : Prop :=
  ∀ k, ∀ x ∈ Icc (0 : ℝ) b, ‖iteratedDeriv k u x‖ ≤ k ! * PowerSeries.coeff k c

theorem JetBound.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : ℝ} (hb : 0 ≤ b)
    {u : ℝ → E} {c : PowerSeries ℝ} (h : JetBound b u c) (k : ℕ) : 0 ≤ PowerSeries.coeff k c := by
  have h1 := (norm_nonneg _).trans (h k 0 ⟨le_rfl, hb⟩)
  have h2 : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  exact nonneg_of_mul_nonneg_right h1 h2

theorem JetBound.mul {b : ℝ} (hb : 0 ≤ b) {u v : ℝ → ℂ} {c d : PowerSeries ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) u x)
    (hv : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) v x)
    (h : JetBound b u c) (h' : JetBound b v d) : JetBound b (fun x => u x * v x) (c * d) := by
  intro k x hx
  have e := iteratedDeriv_mul (n := k) ((hu x hx).of_le (by exact_mod_cast le_top))
    ((hv x hx).of_le (by exact_mod_cast le_top))
  have h1 : (fun x => u x * v x) = u * v := rfl
  rw [h1, e, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : ((k.choose i : ℕ) : ℝ) * (i ! * (k - i)!) = k ! := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  have hci := h.nonneg hb i
  calc (k.choose i : ℝ) * ‖iteratedDeriv i u x‖ * ‖iteratedDeriv (k - i) v x‖
      ≤ (k.choose i : ℝ) * (i ! * PowerSeries.coeff i c) *
          ((k - i)! * PowerSeries.coeff (k - i) d) := by
        have e1 := h i x hx
        have e2 := h' (k - i) x hx
        gcongr
    _ = k ! * (PowerSeries.coeff i c * PowerSeries.coeff (k - i) d) := by
        rw [← hc]; ring

/-- Weighted partial sums of a power series. -/
noncomputable def psum (r : ℝ) (K : ℕ) (c : PowerSeries ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), PowerSeries.coeff k c * r ^ k

theorem psum_mul_le {r : ℝ} (hr : 0 ≤ r) (K : ℕ) {c d : PowerSeries ℝ}
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (hd : ∀ k, 0 ≤ PowerSeries.coeff k d) :
    psum r K (c * d) ≤ psum r K c * psum r K d := by
  unfold psum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have h1 : ∀ k ∈ Finset.range (K + 1), PowerSeries.coeff k (c * d) * r ^ k
      = ∑ q ∈ Finset.antidiagonal k,
          (PowerSeries.coeff q.1 c * r ^ q.1) * (PowerSeries.coeff q.2 d * r ^ q.2) := by
    intro k _
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← Finset.mem_antidiagonal.mp hq, pow_add]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro q hq
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
        Finset.mem_product] at hq ⊢
      obtain ⟨k, hk, hq⟩ := hq
      omega
    · intro q _ _
      exact mul_nonneg (mul_nonneg (hc _) (pow_nonneg hr _)) (mul_nonneg (hd _) (pow_nonneg hr _))
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    exact hij ((Finset.mem_antidiagonal.mp hq).symm.trans (Finset.mem_antidiagonal.mp hq'))

theorem coeff_pow_nonneg {c : PowerSeries ℝ} (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (n : ℕ) :
    ∀ k, 0 ≤ PowerSeries.coeff k (c ^ n) := by
  induction n with
  | zero =>
    intro k
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro k
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (ih _) (hc _)

theorem psum_nonneg {r : ℝ} (hr : 0 ≤ r) (K : ℕ) {c : PowerSeries ℝ}
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) : 0 ≤ psum r K c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (hc _) (pow_nonneg hr _)

theorem psum_pow_le {r : ℝ} (hr : 0 ≤ r) (K : ℕ) {c : PowerSeries ℝ}
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (n : ℕ) : psum r K (c ^ n) ≤ psum r K c ^ n := by
  induction n with
  | zero =>
    have : psum r K (1 : PowerSeries ℝ) = 1 := by
      unfold psum
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [PowerSeries.coeff_one, hk]
      · simp
    simp [this]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (psum_mul_le hr K (coeff_pow_nonneg hc n) hc).trans ?_
    exact mul_le_mul_of_nonneg_right ih (psum_nonneg hr K hc)

theorem JetBound.pow {b : ℝ} (hb : 0 ≤ b) {u : ℝ → ℂ} {c : PowerSeries ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) u x) (h : JetBound b u c) (n : ℕ) :
    JetBound b (fun x => u x ^ n) (c ^ n) := by
  induction n with
  | zero =>
    intro k x _
    simp only [pow_zero]
    rw [iteratedDeriv_const, PowerSeries.coeff_one]
    split_ifs with hk
    · simp [hk]
    · simp
  | succ n ih =>
    simp only [pow_succ]
    exact JetBound.mul hb (fun x hx => (hu x hx).pow n) hu ih h

theorem JetBound.conj {b : ℝ} {u : ℝ → ℂ} {c : PowerSeries ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) u x) (h : JetBound b u c) :
    JetBound b (fun x => (starRingEnd ℂ) (u x)) c := by
  intro k x hx
  have := Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left (hu x hx) (i := k)
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this
  have e : (fun x => (starRingEnd ℂ) (u x)) = Complex.conjLIE.toLinearIsometry ∘ u := rfl
  rw [e, this]
  exact h k x hx

theorem JetBound.ofReal {b : ℝ} {u : ℝ → ℝ} {c : PowerSeries ℝ}
    (hu : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) u x) :
    JetBound b (fun x => (u x : ℂ)) c ↔ JetBound b u c := by
  have key : ∀ k, ∀ x ∈ Icc (0 : ℝ) b,
      ‖iteratedDeriv k (fun x => (u x : ℂ)) x‖ = ‖iteratedDeriv k u x‖ := by
    intro k x hx
    have := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hu x hx) (i := k)
      (by exact_mod_cast le_top)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this
    exact this
  constructor
  · intro h k x hx
    rw [← key k x hx]; exact h k x hx
  · intro h k x hx
    rw [key k x hx]; exact h k x hx

theorem psum_mono {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r ≤ r') (K : ℕ) {c : PowerSeries ℝ}
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) : psum r K c ≤ psum r' K c := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrr' k) (hc k)

theorem coeff_le_of_psum_le {r L : ℝ} (hr : 0 < r) {c : PowerSeries ℝ}
    (hc : ∀ k, 0 ≤ PowerSeries.coeff k c) (k : ℕ) (h : psum r k c ≤ L) :
    PowerSeries.coeff k c ≤ L / r ^ k := by
  rw [le_div_iff₀ (pow_pos hr k)]
  refine le_trans ?_ h
  exact Finset.single_le_sum (f := fun k => PowerSeries.coeff k c * r ^ k)
    (fun j _ => mul_nonneg (hc j) (pow_nonneg hr.le j)) (Finset.mem_range.mpr (Nat.lt_succ_self k))

/-- **Factorial bounds.** A smooth solution of the differentiated profile equation on `[0,b]`
satisfies geometric bounds for `|f^(k)| / k!`, uniformly on `[0,b]`. -/
theorem exists_jetBound {m : ℕ} {b r₀ Γ : ℝ} {s : ℂ} (hs : 0 < s.re) (hb : 0 ≤ b)
    {G f : ℝ → ℂ} {γ : PowerSeries ℝ} (hr₀ : 0 < r₀) (hΓ : ∀ K, psum r₀ K γ ≤ Γ)
    (hG : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) G x) (hGb : JetBound b G γ)
    (hf : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hode : ∀ k : ℕ, ∀ x ∈ Icc (0 : ℝ) b,
      (x : ℂ) * iteratedDeriv (k + 2) f x + ((k : ℂ) + s) * iteratedDeriv (k + 1) f x
        = iteratedDeriv k (fun x => G x * (f x * (starRingEnd ℂ) (f x)) ^ m * f x) x) :
    ∃ r > 0, ∃ L ≥ 0, ∃ c : PowerSeries ℝ, JetBound b f c ∧ ∀ K, psum r K c ≤ L := by
  -- attained suprema of the derivatives
  have hmax : ∀ k : ℕ, ∃ z ∈ Icc (0 : ℝ) b, ∀ x ∈ Icc (0 : ℝ) b,
      ‖iteratedDeriv k f x‖ ≤ ‖iteratedDeriv k f z‖ := by
    intro k
    have hc : ContinuousOn (fun x => ‖iteratedDeriv k f x‖) (Icc 0 b) := fun x hx =>
      (contDiffAt_iteratedDeriv (hf x hx) k).continuousAt.continuousWithinAt.norm
    obtain ⟨z, hz, h⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hb⟩ hc
    exact ⟨z, hz, fun x hx => h hx⟩
  choose z hz hzmax using hmax
  set M : ℕ → ℝ := fun k => ‖iteratedDeriv k f (z k)‖ / k ! with hM
  have hfac : ∀ k : ℕ, (0 : ℝ) < k ! := fun k => by exact_mod_cast Nat.factorial_pos k
  have hM0 : ∀ k, 0 ≤ M k := fun k => div_nonneg (norm_nonneg _) (hfac k).le
  set c : PowerSeries ℝ := PowerSeries.mk M with hc
  have hcc : ∀ k, PowerSeries.coeff k c = M k := fun k => PowerSeries.coeff_mk k M
  have hcn : ∀ k, 0 ≤ PowerSeries.coeff k c := fun k => by rw [hcc]; exact hM0 k
  have hfb : JetBound b f c := by
    intro k x hx
    rw [hcc, hM]
    refine (hzmax k x hx).trans (le_of_eq ?_)
    field_simp [(hfac k).ne']
  have hγn := hGb.nonneg hb
  have hfc : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => (starRingEnd ℂ) (f x)) x :=
    fun x hx => (Complex.conjCLE.contDiff.contDiffAt).comp x (hf x hx)
  have hff : ∀ x ∈ Icc (0 : ℝ) b, ContDiffAt ℝ (⊤ : ℕ∞) (fun x => f x * (starRingEnd ℂ) (f x)) x :=
    fun x hx => (hf x hx).mul (hfc x hx)
  have hNb : JetBound b (fun x => G x * (f x * (starRingEnd ℂ) (f x)) ^ m * f x)
      (γ * (c * c) ^ m * c) :=
    JetBound.mul hb (fun x hx => (hG x hx).mul ((hff x hx).pow m)) hf
      (JetBound.mul hb hG (fun x hx => (hff x hx).pow m) hGb
        (JetBound.pow hb hff (JetBound.mul hb hf hfc hfb (hfb.conj hf)) m)) hfb
  set n : ℕ → ℝ := fun k => PowerSeries.coeff k (γ * (c * c) ^ m * c) with hn
  have hn0 : ∀ k, 0 ≤ n k := hNb.nonneg hb
  -- one derivative is gained
  have hstep : ∀ k, M (k + 1) ≤ n k / s.re := by
    intro k
    have hre : 0 < ((k : ℂ) + s).re := by
      simp only [Complex.add_re, Complex.natCast_re]; positivity
    have h1 := euler_norm_le hb hre (h := iteratedDeriv (k + 1) f) (h' := iteratedDeriv (k + 2) f)
      (fun x hx => by
        have := ((contDiffAt_iteratedDeriv (hf x hx) (k + 1)).differentiableAt (by simp)).hasDerivAt
        rwa [← iteratedDeriv_succ] at this)
      (fun x hx => hode k x hx) (fun x hx => hNb k x hx) (z (k + 1)) (hz (k + 1))
    have h2 : s.re ≤ ((k : ℂ) + s).re := by
      simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have h3 : s.re * ‖iteratedDeriv (k + 1) f (z (k + 1))‖ ≤ k ! * n k :=
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
    rw [hM, le_div_iff₀ hs, div_mul_eq_mul_div, div_le_iff₀ (hfac _)]
    calc ‖iteratedDeriv (k + 1) f (z (k + 1))‖ * s.re ≤ k ! * n k := by linarith
      _ ≤ (k + 1)! * n k := by
        have : (k ! : ℝ) ≤ (k + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        exact mul_le_mul_of_nonneg_right this (hn0 k)
      _ = n k * (k + 1)! := mul_comm _ _
  -- choice of radius
  have hΓ0 : 0 ≤ Γ := (psum_nonneg hr₀.le 0 hγn).trans (hΓ 0)
  set L : ℝ := M 0 + 1 with hL
  have hL0 : 0 < L := by have := hM0 0; positivity
  set D : ℝ := Γ * (L * L) ^ m * L with hD
  have hD0 : 0 ≤ D := by positivity
  set r : ℝ := min r₀ (s.re / (D + 1)) with hr
  have hrpos : 0 < r := lt_min hr₀ (by positivity)
  refine ⟨r, hrpos, L, hL0.le, c, hfb, ?_⟩
  intro K
  induction K with
  | zero =>
    simp only [psum, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, hcc]
    linarith
  | succ K ih =>
    have hP0 := psum_nonneg hrpos.le K hcn
    have hNsum : psum r K (γ * (c * c) ^ m * c) ≤ D := by
      have hcc0 : ∀ k, 0 ≤ PowerSeries.coeff k (c * c) := by
        simpa [pow_two] using coeff_pow_nonneg hcn 2
      have e1 : psum r K (c * c) ≤ L * L :=
        (psum_mul_le hrpos.le K hcn hcn).trans (mul_le_mul ih ih hP0 hL0.le)
      have e2 : psum r K ((c * c) ^ m) ≤ (L * L) ^ m :=
        (psum_pow_le hrpos.le K hcc0 m).trans
          (pow_le_pow_left₀ (psum_nonneg hrpos.le K hcc0) e1 m)
      have e3 : psum r K γ ≤ Γ := (psum_mono hrpos.le (min_le_left _ _) K hγn).trans (hΓ K)
      have hcm := coeff_pow_nonneg hcc0 m
      have hγc : ∀ k, 0 ≤ PowerSeries.coeff k (γ * (c * c) ^ m) := fun k => by
        rw [PowerSeries.coeff_mul]
        exact Finset.sum_nonneg fun q _ => mul_nonneg (hγn _) (hcm _)
      have e4 : psum r K (γ * (c * c) ^ m) ≤ Γ * (L * L) ^ m :=
        (psum_mul_le hrpos.le K hγn hcm).trans
          (mul_le_mul e3 e2 (psum_nonneg hrpos.le K hcm) hΓ0)
      exact (psum_mul_le hrpos.le K hγc hcn).trans (mul_le_mul e4 ih hP0 (by positivity))
    have hsplit : psum r (K + 1) c = M 0 + ∑ k ∈ Finset.range (K + 1), M (k + 1) * r ^ (k + 1) := by
      unfold psum
      rw [Finset.sum_range_succ']
      simp only [hcc, pow_zero, mul_one]
      ring
    have hle : ∑ k ∈ Finset.range (K + 1), M (k + 1) * r ^ (k + 1)
        ≤ r / s.re * psum r K (γ * (c * c) ^ m * c) := by
      unfold psum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      calc M (k + 1) * r ^ (k + 1) ≤ n k / s.re * r ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hstep k) (pow_nonneg hrpos.le _)
        _ = r / s.re * (n k * r ^ k) := by rw [pow_succ]; ring
    have hfin : r / s.re * D ≤ 1 := by
      have h1 : r ≤ s.re / (D + 1) := min_le_right _ _
      have h2 : r / s.re ≤ 1 / (D + 1) := by
        rw [div_le_iff₀ hs]
        calc r ≤ s.re / (D + 1) := h1
          _ = 1 / (D + 1) * s.re := by ring
      calc r / s.re * D ≤ 1 / (D + 1) * D := mul_le_mul_of_nonneg_right h2 hD0
        _ ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
    have hrs : 0 ≤ r / s.re := by positivity
    rw [hsplit, hL]
    linarith [hle.trans (mul_le_mul_of_nonneg_left hNsum hrs)]

end WaveProfile

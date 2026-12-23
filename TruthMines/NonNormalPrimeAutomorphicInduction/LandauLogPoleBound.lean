/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Positivity
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import TruthMines.Core.NumberTheory.Arith.Thesis.Positive
public import TruthMines.NonNormalPrimeAutomorphicInduction.DirichletLogElimination

/-!
# Landau's Theorem on `Re(s) > 1/2` and Critical-Line `b_j = O(1/j)` Tail Bounds

This module formalizes the first half of the abstract meromorphic Step 5 rigidity theorem:

1. **Prime-Power Injectivity & Initial Half-Plane Convergence (`σ > 1`)**:
   From `0 ≤ a(p, k) ≤ C₀ / k` (`k ≥ 1`, `a(p, 0) = 0`), unique prime-power encoding
   `(p, k) ↦ p^k` proves absolute convergence of `∑_{p, k} a(p, k) p^{-k σ}` for all `σ > 1`.
2. **Landau's Theorem for Nonnegative Exponential Dirichlet Log-Series on `Re(s) > 1/2`
   (`landau_nonneg_exp_dirichlet_halfPlane`)**:
   Using `TruthMines.Core.NumberTheory.Arith.Thesis.Landau` (`Landau.cone`, `Landau.ringCone`) and
   `DifferentiableOn.nonneg_of_iteratedDeriv_nonneg`, if `U : ℂ → ℂ` is analytic on
   `{s : ℂ | 1 / 2 < s.re}` and agrees with `exp(∑'_{i : ι} a_i exp(-λ_i s))` (`a_i ≥ 0, λ_i ≥ 0`)
   on `{s : ℂ | σ₁ < s.re}`, then `∑'_i a_i exp(-λ_i s)` and its derivative
   `∑'_i (-λ_i a_i) exp(-λ_i s)` converge absolutely on **all** of `{s : ℂ | 1 / 2 < s.re}`, and
   `U(s) = exp(∑'_i a_i exp(-λ_i s))` holds identically on `{s : ℂ | 1 / 2 < s.re}`.
3. **Meromorphic Critical-Line Pole Bound & `b_j = O(1/j) ∈ ℓ²`
   (`meromorphic_criticalLine_bin_inv_bound`)**:
   If `U` is in meromorphic normal form (`MeromorphicNFOn`) on `{s : ℂ | 1 / 2 - η < s.re}`
   (`η > 0`), its order `c₀ = ord_{1/2}(U) ∈ ℤ` at `s = 1/2` (possibly `c₀ < 0` when `U` has a
   critical-line pole!) yields `-U'/U(1/2 + σ + i t) = -c₀ / (σ + i t) + O(1)` near `s = 1/2`.
   Integrating against `(1 + cos((j + 1/2) t)) (1 - |t| / δ)` and invoking
   `criticalLine_pole_bandLimited_integral_bound` proves `b_j ≤ K / j` (`∀ j ≥ 1`), hence
   `Summable (fun j : ℕ => b_j ^ 2)`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.NonNormalPrimeAutomorphicInduction

open Complex Filter MeasureTheory Set Topology
open TruthMines.Core.NumberTheory.Arith.Thesis
open scoped BigOperators Classical ComplexOrder

/-! ## Section 1: Prime-Power Injectivity & `σ > 1` Summability -/

/-- Prime-power logarithm `λ(p, k) = k log p ≥ 0`. -/
def primePowLog (pk : Nat.Primes × ℕ) : ℝ :=
  (pk.2 : ℝ) * Real.log (pk.1 : ℝ)

theorem primePowLog_nonneg (pk : Nat.Primes × ℕ) : 0 ≤ primePowLog pk := by
  unfold primePowLog
  refine mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ?_)
  exact_mod_cast pk.1.2.one_lt.le

private lemma primePow_injective :
    Function.Injective (fun q : {pk : Nat.Primes × ℕ // pk.2 ≠ 0} => (q.1.1 : ℕ) ^ q.1.2) := by
  rintro ⟨⟨p₁, k₁⟩, hk₁⟩ ⟨⟨p₂, k₂⟩, hk₂⟩ hpow
  dsimp only at hpow
  have hdvd₁ : (p₁ : ℕ) ∣ (p₂ : ℕ) ^ k₂ := by
    rw [← hpow]
    exact dvd_pow_self (p₁ : ℕ) hk₁
  have hp_eq_nat : (p₁ : ℕ) = (p₂ : ℕ) :=
    (Nat.prime_dvd_prime_iff_eq p₁.2 p₂.2).mp (p₁.2.dvd_of_dvd_pow hdvd₁)
  have hp_eq : p₁ = p₂ := Subtype.ext hp_eq_nat
  subst hp_eq
  have hk_eq : k₁ = k₂ := Nat.pow_right_injective p₁.2.two_le hpow
  subst hk_eq
  rfl

/-- From `a(p, 0) = 0`, `0 ≤ a(p, k)`, and `a(p, k) ≤ C₀ / k` (`k ≥ 1`), the Dirichlet log-series
`∑_{p, k} a(p, k) exp(-k (log p) σ)` converges absolutely for every `σ > 1`. -/
theorem summable_dirichlet_log_of_inv_k_bound
    (a : Nat.Primes → ℕ → ℝ) (ha_zero : ∀ p, a p 0 = 0)
    (ha_nonneg : ∀ p k, 1 ≤ k → 0 ≤ a p k)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (ha_bound : ∀ p k, 1 ≤ k → a p k ≤ C₀ / (k : ℝ))
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun pk : Nat.Primes × ℕ => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)) := by
  let f : Nat.Primes × ℕ → ℝ := fun pk => a pk.1 pk.2 * Real.exp (-primePowLog pk * σ)
  have hf_out : ∀ pk ∉ Set.range (Subtype.val : {pk : Nat.Primes × ℕ // pk.2 ≠ 0} → _),
      f pk = 0 := by
    intro pk hpk
    have hk0 : pk.2 = 0 := by
      by_contra hne
      exact hpk ⟨⟨pk, hne⟩, rfl⟩
    dsimp [f]
    rw [hk0, ha_zero, zero_mul]
  rw [← (Subtype.val_injective (p := fun pk : Nat.Primes × ℕ => pk.2 ≠ 0)).summable_iff hf_out]
  have hnat_sum : Summable (fun n : ℕ => C₀ * (n : ℝ) ^ (-σ)) :=
    (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).mul_left C₀
  have hcomp_sum : Summable (fun q : {pk : Nat.Primes × ℕ // pk.2 ≠ 0} =>
      C₀ * (((q.1.1 : ℕ) ^ q.1.2 : ℕ) : ℝ) ^ (-σ)) :=
    hnat_sum.comp_injective primePow_injective
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hcomp_sum
  · dsimp [f]
    exact mul_nonneg (ha_nonneg q.1.1 q.1.2 (Nat.pos_of_ne_zero q.2)) (Real.exp_pos _).le
  · dsimp [f]
    have hk1 : 1 ≤ q.1.2 := Nat.pos_of_ne_zero q.2
    have hak : a q.1.1 q.1.2 ≤ C₀ := by
      have hk_ge1 : (1 : ℝ) ≤ (q.1.2 : ℝ) := by exact_mod_cast hk1
      calc a q.1.1 q.1.2 ≤ C₀ / (q.1.2 : ℝ) := ha_bound q.1.1 q.1.2 hk1
        _ ≤ C₀ / 1 := div_le_div_of_nonneg_left hC₀ zero_lt_one hk_ge1
        _ = C₀ := div_one C₀
    have hexp_eq : Real.exp (-primePowLog q.1 * σ) =
        (((q.1.1 : ℕ) ^ q.1.2 : ℕ) : ℝ) ^ (-σ) := by
      have hp_pos : (0 : ℝ) < (q.1.1 : ℝ) := by exact_mod_cast q.1.1.2.pos
      have hpow_pos : (0 : ℝ) < ((q.1.1 : ℝ) ^ q.1.2) := pow_pos hp_pos _
      push_cast
      rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow]
      unfold primePowLog
      ring_nf
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right hak (by positivity)

/-! ## Section 2: Landau's Theorem on `Re(s) > 1/2` for Exponential Dirichlet Log-Series -/

private lemma convex_re_gt (c : ℝ) : Convex ℝ {z : ℂ | c < z.re} := by
  intro x hx y hy a b ha hb hab
  change c < (a • x + b • y).re
  change c < x.re at hx
  change c < y.re at hy
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [ zero_add] at hab; subst hab; simp [hy]
  · have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show a * c + b * c = (a + b) * c by ring, show (a + b) * c = c by rw [hab, one_mul]]

private lemma analyticOnNhd_iteratedDeriv {F : ℂ → ℂ} {U : Set ℂ}
    (hF : AnalyticOnNhd ℂ F U) (n : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma landau_cone_neg_deriv_on {F : ℂ → ℂ} {w₀ : ℝ} (hw₀ : w₀ < 1)
    (hF : (fun x : Landau.Ray => F x) ∈ Landau.cone)
    (hF_ana : AnalyticOnNhd ℂ F {z : ℂ | w₀ < z.re}) :
    (fun x : Landau.Ray => -deriv F x) ∈ Landau.cone := by
  refine Landau.limit (l := 𝓝[>] (0 : ℝ))
      (F := fun h (x : Landau.Ray) => h⁻¹ • (F x - F ((x : ℝ) + h : ℝ))) ?_ ?_
  · intro x
    have hx_mem : ((x : ℝ) : ℂ) ∈ {z : ℂ | w₀ < z.re} := by
      have hx1 : (1 : ℝ) < (x : ℝ) := x.2
      change w₀ < (((x : ℝ) : ℂ)).re
      rw [Complex.ofReal_re]
      linarith
    simpa only [← smul_neg, neg_sub] using
      (hF_ana _ hx_mem).differentiableAt.hasDerivAt.comp_ofReal.tendsto_slope_zero_right.neg
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 ≤ h := (show 0 < h from hh).le
    simp only [Complex.real_smul]
    exact Landau.cone_mul (Landau.cone_const (by positivity))
      (Landau.difference hF hh0 (fun x => ⟨x + h, lt_add_of_lt_of_nonneg x.2 hh0⟩) (fun _ => rfl))

private lemma landau_cone_alternating_on {F : ℂ → ℂ} {w₀ : ℝ} (hw₀ : w₀ < 1)
    (hF : (fun x : Landau.Ray => F x) ∈ Landau.cone)
    (hF_ana : AnalyticOnNhd ℂ F {z : ℂ | w₀ < z.re}) (n : ℕ) :
    (fun x : Landau.Ray => (-1) ^ n * iteratedDeriv n F x) ∈ Landau.cone := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    have hana_n : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) ^ n * iteratedDeriv n F z)
        {z : ℂ | w₀ < z.re} :=
      analyticOnNhd_const.mul (analyticOnNhd_iteratedDeriv hF_ana n)
    simpa only [iteratedDeriv_succ, pow_succ', deriv_const_mul_field, neg_mul, one_mul]
      using landau_cone_neg_deriv_on hw₀ ih hana_n

private lemma real_mul_exp_neg_le_inv_mul_exp {x ε : ℝ} (_hx : 0 ≤ x) (hε : 0 < ε) :
    x * Real.exp (-ε * x) ≤ (1 / ε) := by
  have h1 : ε * x ≤ Real.exp (ε * x) := (Real.add_one_le_exp (ε * x)).trans' (by linarith)
  have h2 : (ε * x) * Real.exp (-ε * x) ≤ 1 := by
    calc (ε * x) * Real.exp (-ε * x)
        ≤ Real.exp (ε * x) * Real.exp (-ε * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((ε * x) + (-ε * x)) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  rw [le_div_iff₀ hε]
  linarith

/-- **Landau's Theorem for Nonnegative Exponential Dirichlet Log-Series on `Re(s) > 1/2`**:
Let `ι` be any countable index set, `a, lam : ι → ℝ` with `a_i ≥ 0` and `lam_i ≥ 0`, and suppose
`∑'_i a_i exp(-lam_i σ)` converges for `σ > σ₁` (`σ₁ ≥ 1/2`). If `U : ℂ → ℂ` is analytic on
`{s : ℂ | 1 / 2 < s.re}` and satisfies `U(s) = exp(∑'_i a_i exp(-lam_i s))` for `s.re > σ₁`, then:
1. `∑'_i a_i exp(-lam_i σ)` and `∑'_i lam_i a_i exp(-lam_i σ)` converge for **every** `σ > 1 / 2`;
2. `D(s) := ∑'_i a_i exp(-lam_i s)` is analytic on `{s : ℂ | 1 / 2 < s.re}` with
   `deriv D s = ∑'_i (-lam_i a_i) exp(-lam_i s)` and `U(s) = exp(D(s))` on all of
   `{s : ℂ | 1 / 2 < s.re}`. -/
theorem landau_nonneg_exp_dirichlet_halfPlane
    {ι : Type*} [Countable ι] (a lam : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hlam : ∀ i, 0 ≤ lam i)
    {σ₁ : ℝ} (hσ₁ : 1 / 2 ≤ σ₁)
    (hsum_init : ∀ σ : ℝ, σ₁ < σ → Summable (fun i : ι => a i * Real.exp (-lam i * σ)))
    (U : ℂ → ℂ) (hU_ana : AnalyticOnNhd ℂ U {s : ℂ | 1 / 2 < s.re})
    (hU_exp : ∀ s : ℂ, σ₁ < s.re →
      U s = Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * s))) :
    (∀ σ : ℝ, 1 / 2 < σ → Summable (fun i : ι => a i * Real.exp (-lam i * σ))) ∧
    (∀ σ : ℝ, 1 / 2 < σ → Summable (fun i : ι => lam i * a i * Real.exp (-lam i * σ))) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      U s = Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * s)) ∧
      HasDerivAt (fun z : ℂ => ∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z))
        (∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) s) := by
  have hsum_half : ∀ σ : ℝ, 1 / 2 < σ → Summable (fun i : ι => a i * Real.exp (-lam i * σ)) := by
    intro σ hσ
    let c_re : ℝ := max σ₁ σ + 2
    let x₀ : ℝ := c_re - 2
    have hx₀_gt : σ₁ ≤ x₀ := by dsimp [x₀, c_re]; linarith [le_max_left σ₁ σ]
    have hσ_lt_c : σ < c_re := by dsimp [c_re]; linarith [le_max_right σ₁ σ]
    refine summable_of_sum_le (c := (U (σ : ℂ)).re)
      (fun i => mul_nonneg (ha i) (Real.exp_pos _).le) fun F => ?_
    let term_c : ι → ℂ → ℂ := fun i z =>
      (a i : ℂ) * Complex.exp (-(lam i : ℂ) * ((x₀ : ℂ) + z))
    let G : ℂ → ℂ := fun z => U ((x₀ : ℂ) + z) - ∑ i ∈ F, term_c i z
    have hterm_ray : ∀ i : ι, (fun w : Landau.Ray => term_c i w) ∈ Landau.cone := by
      intro i
      have hc_nn : (0 : ℂ) ≤ ((a i * Real.exp (-lam i * x₀) : ℝ) : ℂ) := by
        rw [Complex.zero_le_real]
        exact mul_nonneg (ha i) (Real.exp_pos _).le
      have hq_ge : (1 : ℝ) ≤ Real.exp (lam i) := Real.one_le_exp (hlam i)
      convert Landau.term_mem hc_nn hq_ge using 1
      ext w
      dsimp [term_c, Landau.term]
      rw [← Real.exp_mul, ← Complex.ofReal_mul]
      have hexp_r : (((a i * Real.exp (-lam i * x₀) *
          Real.exp (lam i * -(w : ℝ)) : ℝ) : ℂ)) =
          (a i : ℂ) * Complex.exp (-(lam i : ℂ) * ((x₀ : ℂ) + (w : ℂ))) := by
        rw [mul_assoc, ← Real.exp_add]
        push_cast
        congr 2
        ring
      exact hexp_r.symm
    let D_ray : Landau.Ray → ℂ := fun w =>
      ∑' i : ι, term_c i w
    have hD_summable : ∀ w : Landau.Ray, Summable (fun i : ι => term_c i w) := by
      intro w
      have hw1 : (1 : ℝ) < (w : ℝ) := w.2
      have hw_gt : σ₁ < x₀ + (w : ℝ) := by linarith
      refine Summable.of_norm_bounded (hsum_init (x₀ + (w : ℝ)) hw_gt) fun i => ?_
      dsimp [term_c]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i), Complex.norm_exp]
      have hre : (-(lam i : ℂ) * ((x₀ : ℂ) + ((w : ℝ) : ℂ))).re = -lam i * (x₀ + (w : ℝ)) := by
        simp
      rw [hre]
    have hD_ring : D_ray ∈ Landau.ringCone := by
      refine Landau.limit (l := (atTop : Filter (Finset ι)))
        (F := fun S : Finset ι => ∑ i ∈ S, fun w : Landau.Ray => term_c i w) ?_
        (Eventually.of_forall fun S => Landau.ringCone.sum_mem fun i _ => hterm_ray i)
      intro w
      simp only [Finset.sum_apply]
      exact (hD_summable w).hasSum
    have hDrest_cone : (fun w : Landau.Ray => D_ray w - ∑ i ∈ F, term_c i w) ∈ Landau.cone := by
      have hrest_lim : (fun w : Landau.Ray =>
          ∑' i : ι, if i ∈ F then (0 : ℂ) else term_c i w) ∈ Landau.ringCone := by
        refine Landau.limit (l := (atTop : Filter (Finset ι)))
          (F := fun S : Finset ι => ∑ i ∈ S, fun w : Landau.Ray =>
            if i ∈ F then (0 : ℂ) else term_c i w) ?_
          (Eventually.of_forall fun S => Landau.ringCone.sum_mem fun i _ => by
            by_cases hi : i ∈ F
            · simp only [hi, ↓reduceIte]; exact Landau.ringCone.zero_mem
            · simp only [hi, ↓reduceIte]; exact hterm_ray i)
        intro w
        simp only [Finset.sum_apply]
        refine ((hD_summable w).norm.of_norm_bounded (fun i => ?_)).hasSum
        by_cases hi : i ∈ F <;> simp [hi]
      have hfun_eq : (fun w : Landau.Ray => D_ray w - ∑ i ∈ F, term_c i w) =
          (fun w : Landau.Ray => ∑' i : ι, if i ∈ F then (0 : ℂ) else term_c i w) := by
        ext w
        have hsplit : D_ray w = (∑ i ∈ F, term_c i w) +
            ∑' i : ι, if i ∈ F then (0 : ℂ) else term_c i w := by
          have h1 : ∀ i : ι, term_c i w =
              (if i ∈ F then term_c i w else 0) + (if i ∈ F then 0 else term_c i w) := by
            intro i; by_cases hi : i ∈ F <;> simp [hi]
          dsimp [D_ray]
          have hs1 : Summable (fun i : ι => if i ∈ F then term_c i w else 0) :=
            summable_of_ne_finset_zero (s := F) fun i hi => by simp [hi]
          have hs2 : Summable (fun i : ι => if i ∈ F then (0 : ℂ) else term_c i w) :=
            (hD_summable w).norm.of_norm_bounded fun i => by by_cases hi : i ∈ F <;> simp [hi]
          conv_lhs => arg 1; ext i; rw [h1 i]
          rw [Summable.tsum_add hs1 hs2, tsum_eq_sum (s := F) (fun i hi => by simp [hi])]
          congr 1
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hsplit, add_sub_cancel_left]
      rw [hfun_eq]
      exact hrest_lim
    have hG_cone : (fun w : Landau.Ray => G w) ∈ Landau.cone := by
      refine Landau.limit (l := (atTop : Filter (Finset ℕ)))
        (F := fun S : Finset ℕ =>
          (fun w : Landau.Ray => D_ray w - ∑ i ∈ F, term_c i w) +
            ∑ m ∈ S.erase 1, fun w : Landau.Ray =>
              (((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m)) ?_ ?_
      · intro w
        simp only [Pi.add_apply, Finset.sum_apply]
        have hw1 : (1 : ℝ) < (w : ℝ) := w.2
        have hw_gt : σ₁ < (((x₀ : ℂ) + (w : ℂ))).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        have hUw : U ((x₀ : ℂ) + (w : ℂ)) = Complex.exp (D_ray w) := hU_exp _ hw_gt
        dsimp [G]
        rw [hUw]
        have hexp_sum : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m)
            (Complex.exp (D_ray w)) := by
          rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
          have hs : Summable (fun m : ℕ => ((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m) := by
            simpa only [smul_eq_mul] using
              (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (D_ray w)).congr fun m => by
                rw [div_eq_inv_mul]
          simpa only [smul_eq_mul] using hs.hasSum
        have hev : ∀ᶠ S : Finset ℕ in atTop,
            (∑ m ∈ S, (((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m)) - ∑ i ∈ F, term_c i w =
            (D_ray w - ∑ i ∈ F, term_c i w) +
              ∑ m ∈ S.erase 1, (((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m) := by
          filter_upwards [Filter.eventually_ge_atTop ({1} : Finset ℕ)] with S hS
          have h1S : (1 : ℕ) ∈ S := hS (Finset.mem_singleton_self 1)
          have her := Finset.add_sum_erase S
            (fun m : ℕ => ((m.factorial : ℂ)⁻¹) * (D_ray w) ^ m) h1S
          simp only [Nat.factorial_one, Nat.cast_one, inv_one, pow_one, one_mul] at her
          rw [← her]
          ring
        exact (Tendsto.sub hexp_sum tendsto_const_nhds).congr' hev
      · refine Eventually.of_forall fun S => ?_
        refine Landau.ringCone.add_mem hDrest_cone ?_
        refine Landau.ringCone.sum_mem fun m _ => ?_
        have hfac_nn : (0 : ℂ) ≤ ((m.factorial : ℂ)⁻¹) := by
          have hr : (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) = ((m.factorial : ℂ)⁻¹) := by push_cast; rfl
          rw [← hr, Complex.zero_le_real]
          positivity
        exact Landau.cone_mul (Landau.cone_const hfac_nn) (Landau.ringCone.pow_mem hD_ring m)
    have hw₀_lt : 1 / 2 - x₀ < 1 := by
      dsimp [x₀, c_re]
      linarith [hσ₁, le_max_left σ₁ σ]
    have hG_ana : AnalyticOnNhd ℂ G {z : ℂ | 1 / 2 - x₀ < z.re} := by
      refine AnalyticOnNhd.sub ?_ ?_
      · intro z hz
        change 1 / 2 - x₀ < z.re at hz
        have hz' : 1 / 2 < ((x₀ : ℂ) + z).re := by
          simp only [Complex.add_re, Complex.ofReal_re]
          linarith
        exact (hU_ana ((x₀ : ℂ) + z) hz').comp (analyticAt_const.add analyticAt_id)
      · have hsum_ana : ∀ S : Finset ι,
            AnalyticOnNhd ℂ (fun z => ∑ i ∈ S, term_c i z) {z : ℂ | 1 / 2 - x₀ < z.re} := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using analyticOnNhd_const
          | @insert i S hi ih =>
            have hsingle : AnalyticOnNhd ℂ (fun z => term_c i z) {z : ℂ | 1 / 2 - x₀ < z.re} := by
              intro z _
              dsimp [term_c]
              exact analyticAt_const.mul
                ((analyticAt_const.mul (analyticAt_const.add analyticAt_id)).cexp)
            intro z hz
            simp only [Finset.sum_insert hi]
            exact (hsingle z hz).add (ih z hz)
        exact hsum_ana F
    have halt : ∀ n : ℕ, (0 : ℂ) ≤ (-1) ^ n * iteratedDeriv n G (2 : ℂ) := by
      intro n
      let two : Landau.Ray := ⟨2, by norm_num⟩
      simpa [two] using
        Landau.cone_nonneg (landau_cone_alternating_on hw₀_lt hG_cone hG_ana n) two
    let H : ℂ → ℂ := fun z => G ((2 : ℂ) - z)
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) (c_re - 1 / 2)) := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hz_re : z.re < c_re - 1 / 2 := (Complex.re_le_norm z).trans_lt hz
      have h2z_mem : ((2 : ℂ) - z) ∈ {w : ℂ | 1 / 2 - x₀ < w.re} := by
        change 1 / 2 - x₀ < ((2 : ℂ) - z).re
        simp only [Complex.sub_re, Complex.re_ofNat]
        dsimp [x₀]
        linarith
      exact ((hG_ana _ h2z_mem).comp (analyticAt_const.sub analyticAt_id)).differentiableAt.differentiableWithinAt
    have hH_iter : ∀ n : ℕ, (0 : ℂ) ≤ iteratedDeriv n H (0 : ℂ) := by
      intro n
      let G₂ : ℂ → ℂ := fun y => G (y + (2 : ℂ))
      have hH_eq : H = fun z : ℂ => G₂ (-z) := by
        ext z; dsimp [H, G₂]; ring_nf
      rw [hH_eq, iteratedDeriv_comp_neg, neg_zero]
      dsimp [G₂]
      rw [iteratedDeriv_comp_add_const]
      dsimp only
      rw [zero_add]
      exact halt n
    let z₀ : ℂ := ((c_re - σ : ℝ) : ℂ)
    have hz₀_nn : (0 : ℂ) ≤ z₀ := by
      dsimp [z₀]
      rw [Complex.zero_le_real]
      linarith
    have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) (c_re - 1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [z₀]
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hH_nn : (0 : ℂ) ≤ H z₀ :=
      hH_diff.nonneg_of_iteratedDeriv_nonneg hH_iter hz₀_nn hz₀_ball
    have harg : (x₀ : ℂ) + ((2 : ℂ) - z₀) = (σ : ℂ) := by
      dsimp [x₀, z₀]
      push_cast
      ring
    dsimp [H, G, term_c] at hH_nn
    simp_rw [harg] at hH_nn
    have hre_nn : 0 ≤ (U (σ : ℂ) - ∑ i ∈ F, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * (σ : ℂ))).re :=
      (Complex.le_def.mp hH_nn).1
    have hsum_re : (∑ i ∈ F, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * (σ : ℂ))).re =
        ∑ i ∈ F, a i * Real.exp (-lam i * σ) := by
      have hterm_r : ∀ i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * (σ : ℂ)) =
          ((a i * Real.exp (-lam i * σ) : ℝ) : ℂ) := by
        intro i
        push_cast
        congr 2
      simp_rw [hterm_r, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [Complex.sub_re, hsum_re] at hre_nn
    linarith
  have hsum_deriv : ∀ σ : ℝ, 1 / 2 < σ →
      Summable (fun i : ι => lam i * a i * Real.exp (-lam i * σ)) := by
    intro σ hσ
    let ε : ℝ := (σ - 1 / 2) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hσ_mid : 1 / 2 < σ - ε := by dsimp [ε]; linarith
    have hbase := (hsum_half (σ - ε) hσ_mid).mul_left (1 / ε)
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (mul_nonneg (hlam i) (ha i)) (Real.exp_pos _).le)
      (fun i => ?_) hbase
    have hsplit : Real.exp (-lam i * σ) =
        Real.exp (-ε * lam i) * Real.exp (-lam i * (σ - ε)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    have hbound := real_mul_exp_neg_le_inv_mul_exp (hlam i) hε_pos
    calc lam i * a i * (Real.exp (-ε * lam i) * Real.exp (-lam i * (σ - ε)))
        = (lam i * Real.exp (-ε * lam i)) * (a i * Real.exp (-lam i * (σ - ε))) := by ring
      _ ≤ (1 / ε) * (a i * Real.exp (-lam i * (σ - ε))) :=
          mul_le_mul_of_nonneg_right hbound (mul_nonneg (ha i) (Real.exp_pos _).le)
  refine ⟨hsum_half, hsum_deriv, ?_⟩
  have hD_deriv_on : ∀ {σ₀ : ℝ}, 1 / 2 < σ₀ → ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt (fun z : ℂ => ∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z))
        (∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) s := by
    intro σ₀ hσ₀ s hs
    have hu : Summable (fun i : ι => lam i * a i * Real.exp (-lam i * σ₀)) :=
      hsum_deriv σ₀ hσ₀
    have hg : ∀ i : ι, ∀ z ∈ {w : ℂ | σ₀ < w.re},
        HasDerivAt (fun w : ℂ => (a i : ℂ) * Complex.exp (-(lam i : ℂ) * w))
          ((-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * z)) z := by
      intro i z _
      have h1 : HasDerivAt (fun w : ℂ => -(lam i : ℂ) * w) (-(lam i : ℂ) * 1) z :=
        (hasDerivAt_id z).const_mul (-(lam i : ℂ))
      have h2 := h1.cexp.const_mul (a i : ℂ)
      refine h2.congr_deriv ?_
      push_cast
      ring
    have hg_bound : ∀ i : ι, ∀ z ∈ {w : ℂ | σ₀ < w.re},
        ‖(-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * z)‖ ≤
          lam i * a i * Real.exp (-lam i * σ₀) := by
      intro i z hz
      change σ₀ < z.re at hz
      rw [norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hlam i) (ha i)), Complex.norm_exp]
      have hre : (-(lam i : ℂ) * z).re = -lam i * z.re := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (hlam i) (ha i))
      nlinarith [hlam i]
    have hg0 : Summable (fun i : ι => (a i : ℂ) * Complex.exp (-(lam i : ℂ) * s)) := by
      refine Summable.of_norm_bounded (hsum_half s.re (hσ₀.trans hs)) fun i => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i), Complex.norm_exp]
      have hre : (-(lam i : ℂ) * s).re = -lam i * s.re := by simp
      rw [hre]
    have hopen : IsOpen {w : ℂ | σ₀ < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hpre : IsPreconnected {w : ℂ | σ₀ < w.re} :=
      (convex_re_gt σ₀).isPreconnected
    exact hasDerivAt_tsum_of_isPreconnected hu hopen hpre hg hg_bound hs hg0 hs
  have hD_ana : AnalyticOnNhd ℂ
      (fun z : ℂ => Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z)))
      {s : ℂ | 1 / 2 < s.re} := by
    have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ
        (fun z : ℂ => ∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z))
        {s : ℂ | 1 / 2 < s.re} := by
      intro z hz
      change 1 / 2 < z.re at hz
      let σ₀ := (1 / 2 + z.re) / 2
      have h1 : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
      have h2 : σ₀ < z.re := by dsimp [σ₀]; linarith
      exact (hD_deriv_on h1 z h2).differentiableAt.differentiableWithinAt
    exact (hdiff.cexp.analyticOnNhd hopen)
  have heqOn : EqOn U
      (fun z : ℂ => Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z)))
      {s : ℂ | 1 / 2 < s.re} := by
    let z₁ : ℂ := ((σ₁ + 1 : ℝ) : ℂ)
    have hz₁_mem : z₁ ∈ {s : ℂ | 1 / 2 < s.re} := by
      change 1 / 2 < z₁.re
      simp only [z₁, Complex.ofReal_re]
      linarith
    have hev_eq : U =ᶠ[𝓝 z₁]
        (fun z : ℂ => Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z))) := by
      have hopen₁ : IsOpen {s : ℂ | σ₁ < s.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      have hz₁_in : z₁ ∈ {s : ℂ | σ₁ < s.re} := by
        change σ₁ < z₁.re
        simp only [z₁, Complex.ofReal_re]
        linarith
      filter_upwards [hopen₁.mem_nhds hz₁_in] with z hz
      exact hU_exp z hz
    exact hU_ana.eqOn_of_preconnected_of_eventuallyEq hD_ana
      (convex_re_gt (1 / 2)).isPreconnected hz₁_mem hev_eq
  intro s hs
  let σ₀ := (1 / 2 + s.re) / 2
  have h1 : 1 / 2 < σ₀ := by dsimp [σ₀]; linarith
  have h2 : σ₀ < s.re := by dsimp [σ₀]; linarith
  exact ⟨heqOn hs, hD_deriv_on h1 s h2⟩

/-! ## Section 3: Meromorphic Critical-Line Pole Bound & `b_j = O(1/j) ∈ ℓ²` -/

/-- Rescaled Fejér cosine kernel `ψ_δ(ω) = ∫_{-δ}^δ (1 - |t| / δ) cos(ω t) dt`. -/
def fejerCosineKernel (δ ω : ℝ) : ℝ :=
  ∫ t in (-δ)..δ, (1 - |t| / δ) * Real.cos (ω * t)

private lemma fejerUnitCosine_eval (θ : ℝ) :
    (∫ u in (-1 : ℝ)..1, (1 - |u|) * Real.cos (θ * u)) =
      if θ = 0 then 1 else 2 * (1 - Real.cos θ) / θ ^ 2 := by
  by_cases hθ : θ = 0
  · subst hθ
    simp only [↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    have hf_cont : Continuous (fun u : ℝ => 1 - |u|) := continuous_const.sub continuous_abs
    rw [(intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)).symm]
    have hneg : (∫ u in (-1 : ℝ)..0, (1 - |u|)) = ∫ u in (-1 : ℝ)..0, (1 + u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      rw [abs_of_nonpos hu.2, sub_neg_eq_add]
    have hpos : (∫ u in (0 : ℝ)..1, (1 - |u|)) = ∫ u in (0 : ℝ)..1, (1 - u) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      rw [abs_of_nonneg hu.1]
    have hd_neg : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + u) u := by
      intro u
      have h1 := (hasDerivAt_id u).add (((hasDerivAt_pow 2 u).div_const 2))
      exact h1.congr_deriv (by ring)
    have hd_pos : ∀ u : ℝ, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u := by
      intro u
      have h1 := (hasDerivAt_id u).sub (((hasDerivAt_pow 2 u).div_const 2))
      exact h1.congr_deriv (by ring)
    rw [hneg, hpos,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd_neg u)
        ((continuous_const.add continuous_id).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd_pos u)
        ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  · simp only [hθ, ↓reduceIte]
    let z : ℂ := (θ : ℂ) * Complex.I
    have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
    have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz_ne
    let f : ℝ → ℂ := fun u => ((1 - |u| : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)
    have hf_cont : Continuous f :=
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_abs)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hre_eq : ∀ u : ℝ, (1 - |u|) * Real.cos (θ * u) = (f u).re := by
      intro u
      dsimp [f, z]
      have hexp : ((u : ℂ) * ((θ : ℂ) * Complex.I)) = ↑(θ * u) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    simp_rw [hre_eq]
    have hre_int : (∫ u in (-1 : ℝ)..1, (f u).re) = (∫ u in (-1 : ℝ)..1, f u).re := by
      simpa using (Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
        (hf_cont.intervalIntegrable (-1) 1))
    rw [hre_int]
    have hsplit : (∫ u in (-1 : ℝ)..1, f u) =
        (∫ u in (-1 : ℝ)..0, f u) + (∫ u in (0 : ℝ)..1, f u) :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf_cont.intervalIntegrable (-1) 0) (hf_cont.intervalIntegrable 0 1)).symm
    have hneg_congr : (∫ u in (-1 : ℝ)..0, f u) =
        ∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hu
      dsimp [f]
      rw [abs_of_nonpos hu.2, sub_neg_eq_add]
    have hpos_congr : (∫ u in (0 : ℝ)..1, f u) =
        ∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      dsimp [f]
      rw [abs_of_nonneg hu.1]
    let Gneg : ℝ → ℂ := fun u =>
      ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) / z -
        Complex.exp ((u : ℂ) * z) / (z ^ 2)
    let Gpos : ℝ → ℂ := fun u =>
      ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z) / z +
        Complex.exp ((u : ℂ) * z) / (z ^ 2)
    have hderiv_exp : ∀ u : ℝ,
        HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * z))
          (Complex.exp ((u : ℂ) * z) * z) u := by
      intro u
      have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * z) ((1 : ℂ) * z) u :=
        Complex.ofRealCLM.hasDerivAt.mul_const z
      rw [one_mul] at hlin
      exact hlin.cexp
    have hderiv_neg : ∀ u : ℝ,
        HasDerivAt Gneg (((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) u := by
      intro u
      have hp : HasDerivAt (fun x : ℝ => ((1 + x : ℝ) : ℂ)) (1 : ℂ) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).ofReal_comp
      have hsub := ((hp.mul (hderiv_exp u)).div_const z).sub
        ((hderiv_exp u).div_const (z ^ 2))
      exact hsub.congr_deriv (by field_simp [hz_ne, hz2_ne]; ring)
    have hderiv_pos : ∀ u : ℝ,
        HasDerivAt Gpos (((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) u := by
      intro u
      have hp : HasDerivAt (fun x : ℝ => ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).ofReal_comp
      have hadd := ((hp.mul (hderiv_exp u)).div_const z).add
        ((hderiv_exp u).div_const (z ^ 2))
      exact hadd.congr_deriv (by field_simp [hz_ne, hz2_ne]; ring)
    have hint_neg : (∫ u in (-1 : ℝ)..0, ((1 + u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) =
        Gneg 0 - Gneg (-1) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_neg u)
        ((Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.add continuous_id))
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          ).intervalIntegrable _ _)
    have hint_pos : (∫ u in (0 : ℝ)..1, ((1 - u : ℝ) : ℂ) * Complex.exp ((u : ℂ) * z)) =
        Gpos 1 - Gpos 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv_pos u)
        ((Continuous.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
          ).intervalIntegrable _ _)
    have hval : (Gneg 0 - Gneg (-1)) + (Gpos 1 - Gpos 0) =
        (Complex.exp z + Complex.exp (-z) - 2) / (z ^ 2) := by
      dsimp [Gneg, Gpos]
      push_cast
      simp only [zero_mul, Complex.exp_zero, one_mul, neg_one_mul, add_neg_cancel, sub_self]
      field_simp [hz_ne, hz2_ne]
      ring
    rw [hsplit, hneg_congr, hpos_congr, hint_neg, hint_pos, hval]
    have hz_sq : z ^ 2 = ((-(θ ^ 2) : ℝ) : ℂ) := by
      dsimp [z]
      rw [mul_pow, Complex.I_sq]
      push_cast
      ring
    have hnz : -z = ((-θ : ℝ) : ℂ) * Complex.I := by dsimp [z]; push_cast; ring
    rw [hz_sq, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.sub_re, Complex.add_re, Complex.re_ofNat]
    have he1 : (Complex.exp z).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
    have he2 : (Complex.exp (-z)).re = Real.cos θ := by
      rw [hnz, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [he1, he2]
    have hθ2 : θ ^ 2 ≠ 0 := pow_ne_zero 2 hθ
    field_simp [hθ2]
    ring

private lemma fejerCosineKernel_nonneg_and_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∀ ω : ℝ, 0 ≤ fejerCosineKernel δ ω) ∧
      (∀ ω : ℝ, |ω| ≤ 1 → (4 / Real.pi ^ 2) * δ ≤ fejerCosineKernel δ ω) := by
  have hrescale : ∀ ω : ℝ, fejerCosineKernel δ ω =
      δ * ∫ u in (-1 : ℝ)..1, (1 - |u|) * Real.cos ((δ * ω) * u) := by
    intro ω
    unfold fejerCosineKernel
    have hc := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => (1 - |t| / δ) * Real.cos (ω * t)) (a := (-1 : ℝ)) (b := 1) hδ0.ne'
    have ha : δ * (-1 : ℝ) = -δ := by ring
    have hb : δ * (1 : ℝ) = δ := by ring
    rw [ha, hb, smul_eq_mul] at hc
    have hcongr : (∫ u in (-1 : ℝ)..1, (1 - |δ * u| / δ) * Real.cos (ω * (δ * u))) =
        ∫ u in (-1 : ℝ)..1, (1 - |u|) * Real.cos ((δ * ω) * u) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [abs_mul, abs_of_pos hδ0, mul_div_cancel_left₀ _ hδ0.ne', ← mul_assoc, mul_comm ω δ]
    rw [← hcongr, hc]
    field_simp [hδ0.ne']
  constructor
  · intro ω
    rw [hrescale ω, fejerUnitCosine_eval (δ * ω)]
    split_ifs with h0
    · linarith
    · refine mul_nonneg hδ0.le ?_
      have hcos : Real.cos (δ * ω) ≤ 1 := Real.cos_le_one _
      have hden : 0 < (δ * ω) ^ 2 := sq_pos_of_ne_zero h0
      exact div_nonneg (by linarith) hden.le
  · intro ω hω
    rw [hrescale ω, fejerUnitCosine_eval (δ * ω)]
    split_ifs with h0
    · rw [mul_comm δ]
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      rw [div_le_one (by positivity)]
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      nlinarith
    · rw [mul_comm δ]
      refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      have habs : |δ * ω| ≤ Real.pi := by
        rw [abs_mul, abs_of_pos hδ0]
        have h1 : δ * |ω| ≤ 1 * 1 := mul_le_mul hδ1 hω (abs_nonneg _) zero_le_one
        linarith [Real.two_le_pi]
      have hcos_bd := Real.cos_le_one_sub_mul_cos_sq habs
      have hden : 0 < (δ * ω) ^ 2 := sq_pos_of_ne_zero h0
      rw [le_div_iff₀ hden]
      have h4 : 4 / Real.pi ^ 2 * (δ * ω) ^ 2 = 2 * (2 / Real.pi ^ 2 * (δ * ω) ^ 2) := by ring
      linarith

/-- Nonnegative unit-bin norm `b_j = ∑'_{i : ι, ⌊lam i⌋ = j} a_i exp(-lam_i / 2)`. -/
def dirichletHalfLineBin {ι : Type*} (a lam : ι → ℝ) (j : ℕ) : ℝ :=
  ∑' i : ι, if (j : ℝ) ≤ lam i ∧ lam i < (j : ℝ) + 1 then a i * Real.exp (-lam i / 2) else 0

/-- **Meromorphic Critical-Line Pole Bound & `b_j = O(1/j) ∈ ℓ²` Theorem**:
Let `U : ℂ → ℂ` be in meromorphic normal form (`MeromorphicNFOn`) on `{s : ℂ | 1 / 2 - η < s.re}`
(`η > 0`), and suppose on `{s : ℂ | 1 / 2 < s.re}` that `U(s) = exp(D(s))` where
`D(s) = ∑'_{i : ι} a_i exp(-lam_i s)` (`a_i ≥ 0, lam_i ≥ 0`) satisfies the conclusions of
`landau_nonneg_exp_dirichlet_halfPlane`. Then there exists `K ≥ 0` such that
`dirichletHalfLineBin a lam j ≤ K / j` for every `j ≥ 1` (even when `ord_{1/2}(U) < 0`!), and
`Summable (fun j : ℕ => (dirichletHalfLineBin a lam j) ^ 2)`. -/
theorem meromorphic_criticalLine_bin_inv_bound
    {ι : Type*} [Countable ι] (a lam : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hlam : ∀ i, 0 ≤ lam i)
    {η : ℝ} (hη : 0 < η) (U : ℂ → ℂ)
    (hU_mero : MeromorphicNFOn U {s : ℂ | 1 / 2 - η < s.re})
    (_hsum_half : ∀ σ : ℝ, 1 / 2 < σ → Summable (fun i : ι => a i * Real.exp (-lam i * σ)))
    (hsum_deriv : ∀ σ : ℝ, 1 / 2 < σ →
      Summable (fun i : ι => lam i * a i * Real.exp (-lam i * σ)))
    (hU_half : ∀ s : ℂ, 1 / 2 < s.re →
      U s = Complex.exp (∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * s)) ∧
      HasDerivAt (fun z : ℂ => ∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z))
        (∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) s) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, 1 ≤ j → dirichletHalfLineBin a lam j ≤ K / (j : ℝ)) ∧
      Summable (fun j : ℕ => (dirichletHalfLineBin a lam j) ^ 2) := by
  let Ω : Set ℂ := {s : ℂ | 1 / 2 - η < s.re}
  have _hΩ_open : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hz₁_mem : (2 : ℂ) ∈ Ω := by
    change 1 / 2 - η < (2 : ℂ).re
    rw [Complex.re_ofNat]
    linarith
  have hUz₁_ne : U (2 : ℂ) ≠ 0 := by
    rw [(hU_half (2 : ℂ) (by norm_num)).1]
    exact Complex.exp_ne_zero _
  have hord_z₁ : meromorphicOrderAt U (2 : ℂ) = 0 :=
    (hU_mero hz₁_mem).meromorphicOrderAt_eq_zero_iff.mpr hUz₁_ne
  have hΩ_conn : IsConnected Ω := ⟨⟨(2 : ℂ), hz₁_mem⟩, (convex_re_gt _).isPreconnected⟩
  have hord_ne_top : ∀ z : Ω, meromorphicOrderAt U (z : ℂ) ≠ ⊤ :=
    (hU_mero.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall hΩ_conn).mp
      ⟨⟨(2 : ℂ), hz₁_mem⟩, by simp [hord_z₁]⟩
  have hs₀_mem : (1 / 2 : ℂ) ∈ Ω := by
    change 1 / 2 - η < (1 / 2 : ℂ).re
    simp only [Complex.div_ofNat_re, Complex.one_re]
    linarith
  obtain ⟨g, hg_ana, hg_ne, hU_ev⟩ :=
    (meromorphicOrderAt_ne_top_iff (hU_mero hs₀_mem).meromorphicAt).mp
      (hord_ne_top ⟨(1 / 2 : ℂ), hs₀_mem⟩)
  let c₀ : ℤ := (meromorphicOrderAt U (1 / 2 : ℂ)).untop₀
  obtain ⟨r₁, hr₁_pos, hg_ball⟩ := Metric.eventually_nhds_iff_ball.mp hg_ana.eventually_analyticAt
  obtain ⟨r₂, hr₂_pos, hg_nz_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hg_ana.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hg_ne)
  obtain ⟨r₃, hr₃_pos, hU_fac_ball⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_nhdsWithin_iff.mp hU_ev)
  let δ : ℝ := min 1 (min (r₁ / 4) (min (r₂ / 4) (r₃ / 4)))
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    refine lt_min zero_lt_one (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have h2δ_r₁ : 2 * δ < r₁ := by
    have h : δ ≤ r₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have h2δ_r₂ : 2 * δ < r₂ := by
    have h : δ ≤ r₂ / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h2δ_r₃ : 2 * δ < r₃ := by
    have h : δ ≤ r₃ / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hdg_cont : ContinuousOn (fun z : ℂ => deriv g z / g z)
      (Metric.closedBall (1 / 2 : ℂ) (2 * δ)) := by
    have hsub₁ : Metric.closedBall (1 / 2 : ℂ) (2 * δ) ⊆ Metric.ball (1 / 2 : ℂ) r₁ :=
      Metric.closedBall_subset_ball h2δ_r₁
    have hsub₂ : Metric.closedBall (1 / 2 : ℂ) (2 * δ) ⊆ Metric.ball (1 / 2 : ℂ) r₂ :=
      Metric.closedBall_subset_ball h2δ_r₂
    have hana_on : AnalyticOnNhd ℂ g (Metric.ball (1 / 2 : ℂ) r₁) := fun z hz => hg_ball z hz
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((hana_on.deriv).continuousOn).mono hsub₁
    · exact (hana_on.continuousOn).mono hsub₁
    · intro z hz; exact hg_nz_ball z (hsub₂ hz)
  obtain ⟨M_R, hMR_bound⟩ :=
    (isCompact_closedBall (1 / 2 : ℂ) (2 * δ)).exists_bound_of_continuousOn hdg_cont
  let M_R' : ℝ := max 0 M_R
  have hMR'_nn : 0 ≤ M_R' := le_max_left 0 M_R
  have hlogDeriv_id : ∀ {σ t : ℝ}, 0 < σ → σ ≤ δ → t ∈ Set.Icc (-δ) δ →
      (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
          U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) =
        (-(c₀ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I)) -
          (deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
            g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) := by
    intro σ t hσ_pos hσ_le ht
    let s : ℂ := (1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_sub : s - (1 / 2 : ℂ) = (σ : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
    have hs_ne : s - (1 / 2 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hs_sub] at hre
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
      linarith
    have hs_norm : ‖s - (1 / 2 : ℂ)‖ ≤ 2 * δ := by
      rw [hs_sub]
      calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |σ| + |t| := by simp [Complex.norm_real]
        _ ≤ δ + δ := add_le_add (by rw [abs_of_pos hσ_pos]; exact hσ_le)
            (abs_le.mpr ⟨ht.1, ht.2⟩)
        _ = 2 * δ := by ring
    have hs_r₁ : s ∈ Metric.ball (1 / 2 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hs_norm.trans_lt h2δ_r₁
    have hs_r₂ : s ∈ Metric.ball (1 / 2 : ℂ) r₂ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hs_norm.trans_lt h2δ_r₂
    have hs_r₃ : s ∈ Metric.ball (1 / 2 : ℂ) r₃ := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hs_norm.trans_lt h2δ_r₃
    have hev_s : U =ᶠ[𝓝 s] fun z : ℂ => (z - (1 / 2 : ℂ)) ^ c₀ * g z := by
      have hopen_s : IsOpen (Metric.ball (1 / 2 : ℂ) r₃ \ {(1 / 2 : ℂ)}) :=
        Metric.isOpen_ball.sdiff isClosed_singleton
      have hmem_s : s ∈ Metric.ball (1 / 2 : ℂ) r₃ \ {(1 / 2 : ℂ)} :=
        ⟨hs_r₃, fun h => hs_ne (sub_eq_zero.mpr h)⟩
      filter_upwards [hopen_s.mem_nhds hmem_s] with z hz
      simpa only [smul_eq_mul] using hU_fac_ball z hz.1 hz.2
    have hzp : HasDerivAt (fun z : ℂ => (z - (1 / 2 : ℂ)) ^ c₀)
        ((c₀ : ℂ) * (s - (1 / 2 : ℂ)) ^ (c₀ - 1)) s := by
      have h1 : HasDerivAt (fun z : ℂ => z - (1 / 2 : ℂ)) 1 s :=
        (hasDerivAt_id s).sub_const (1 / 2 : ℂ)
      have h2 := (hasDerivAt_zpow c₀ (s - (1 / 2 : ℂ)) (Or.inl hs_ne)).comp s h1
      change HasDerivAt (fun z : ℂ => (z - (1 / 2 : ℂ)) ^ c₀) _ s at h2
      simpa only [mul_one] using h2
    have hgd : HasDerivAt g (deriv g s) s := (hg_ball s hs_r₁).differentiableAt.hasDerivAt
    have hUd : HasDerivAt U
        (((c₀ : ℂ) * (s - (1 / 2 : ℂ)) ^ (c₀ - 1)) * g s +
          (s - (1 / 2 : ℂ)) ^ c₀ * deriv g s) s :=
      (hzp.mul hgd).congr_of_eventuallyEq hev_s
    have hUs : U s = (s - (1 / 2 : ℂ)) ^ c₀ * g s := hev_s.eq_of_nhds
    have hgs_ne : g s ≠ 0 := hg_nz_ball s hs_r₂
    let w : ℂ := s - (1 / 2 : ℂ)
    have hw_ne : w ≠ 0 := hs_ne
    have hzp_split : w ^ c₀ = w ^ (c₀ - 1) * w := by
      rw [← zpow_add_one₀ hw_ne]
      congr 1
      omega
    change -deriv U s / U s = -(c₀ : ℂ) / ((σ : ℂ) + (t : ℂ) * Complex.I) - deriv g s / g s
    rw [hUd.deriv, hUs, ← hs_sub]
    change -(((c₀ : ℂ) * w ^ (c₀ - 1) * g s + w ^ c₀ * deriv g s)) / (w ^ c₀ * g s) =
      -(c₀ : ℂ) / w - deriv g s / g s
    have hzp1_ne : w ^ (c₀ - 1) ≠ 0 := zpow_ne_zero _ hw_ne
    rw [hzp_split]
    field_simp [hw_ne, hgs_ne, hzp1_ne]
    ring
  have hlogDeriv_series : ∀ {σ t : ℝ}, 0 < σ →
      (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
          U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re =
        ∑' i : ι, lam i * a i * Real.exp (-lam i * (1 / 2 + σ)) * Real.cos (lam i * t) := by
    intro σ t _hσ_pos
    let s : ℂ := (1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I
    have hs_re : s.re = 1 / 2 + σ := by
      dsimp [s]
      simp
    have hs_half : 1 / 2 < s.re := by linarith
    obtain ⟨hUs, hDs⟩ := hU_half s hs_half
    let D : ℂ → ℂ := fun z => ∑' i : ι, (a i : ℂ) * Complex.exp (-(lam i : ℂ) * z)
    have hUs_D : U s = Complex.exp (D s) := hUs
    have hev_U : U =ᶠ[𝓝 s] fun z => Complex.exp (D z) := by
      have hop : IsOpen {z : ℂ | 1 / 2 < z.re} :=
        isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hop.mem_nhds hs_half] with z hz
      exact (hU_half z hz).1
    have hUd : HasDerivAt U (Complex.exp (D s) *
        (∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s))) s :=
      (hDs.cexp).congr_of_eventuallyEq hev_U
    change (-deriv U s / U s).re = _
    have hexp_ne : Complex.exp (D s) ≠ 0 := Complex.exp_ne_zero (D s)
    have hquot : -(Complex.exp (D s) *
        (∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s))) /
        Complex.exp (D s) =
        -(∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) := by
      rw [neg_div, mul_comm (Complex.exp (D s)), mul_div_cancel_right₀ _ hexp_ne]
    rw [hUd.deriv, hUs_D, hquot]
    have hneg_tsum :
        -(∑' i : ι, (-(lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) =
          ∑' i : ι, ((lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s) := by
      rw [← tsum_neg]
      congr 1
      ext i
      ring
    rw [hneg_tsum]
    have hsum_c : Summable (fun i : ι =>
        ((lam i * a i : ℝ) : ℂ) * Complex.exp (-(lam i : ℂ) * s)) := by
      refine Summable.of_norm_bounded (hsum_deriv (1 / 2 + σ) (by linarith)) fun i => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hlam i) (ha i)),
        Complex.norm_exp]
      have hre : (-(lam i : ℂ) * s).re = -lam i * (1 / 2 + σ) := by
        simp [hs_re]
      rw [hre]
    rw [Complex.re_tsum hsum_c]
    congr 1
    ext i
    have hexp_split : Complex.exp (-(lam i : ℂ) * s) =
        ((Real.exp (-lam i * (1 / 2 + σ)) : ℝ) : ℂ) *
          Complex.exp (↑(-lam i * t) * Complex.I) := by
      push_cast
      rw [← Complex.exp_add]
      congr 1
      dsimp [s]
      ring
    rw [hexp_split, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
    have hcn : Real.cos (-lam i * t) = Real.cos (lam i * t) := by
      rw [show -lam i * t = -(lam i * t) by ring, Real.cos_neg]
    rw [hcn]
  let K₀ : ℝ := 2 * |(c₀ : ℝ)| * Real.pi + 4 * δ * M_R'
  have hK₀_nn : 0 ≤ K₀ := by
    dsimp [K₀]
    positivity
  let K : ℝ := (Real.pi ^ 2 / (2 * δ)) * K₀
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨hfej_nn, hfej_lo⟩ := fejerCosineKernel_nonneg_and_lower hδ_pos hδ_le1
  have hbin_bd : ∀ j : ℕ, 1 ≤ j → dirichletHalfLineBin a lam j ≤ K / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    unfold dirichletHalfLineBin
    refine (Real.tsum_le_of_sum_le
      (fun i => by
        split_ifs
        · exact mul_nonneg (ha i) (Real.exp_pos _).le
        · exact le_rfl) ?_)
    intro F
    let F' : Finset ι := F.filter (fun i => (j : ℝ) ≤ lam i ∧ lam i < (j : ℝ) + 1)
    have hF_eq : (∑ i ∈ F,
        if (j : ℝ) ≤ lam i ∧ lam i < (j : ℝ) + 1 then a i * Real.exp (-lam i / 2) else 0) =
        ∑ i ∈ F', a i * Real.exp (-lam i / 2) := by
      rw [← Finset.sum_filter]
    rw [hF_eq]
    suffices hlam_sum : (2 * δ / Real.pi ^ 2) *
        (∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2)) ≤ K₀ by
      have hj_mul : (j : ℝ) * (∑ i ∈ F', a i * Real.exp (-lam i / 2)) ≤
          ∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        have hij : (j : ℝ) ≤ lam i := (Finset.mem_filter.mp hi).2.1
        calc (j : ℝ) * (a i * Real.exp (-lam i / 2))
            ≤ lam i * (a i * Real.exp (-lam i / 2)) :=
              mul_le_mul_of_nonneg_right hij (mul_nonneg (ha i) (Real.exp_pos _).le)
          _ = lam i * a i * Real.exp (-lam i / 2) := by ring
      have hc_pos : 0 < 2 * δ / Real.pi ^ 2 := by positivity
      have h1 : (j : ℝ) * (∑ i ∈ F', a i * Real.exp (-lam i / 2)) ≤
          (Real.pi ^ 2 / (2 * δ)) * K₀ := by
        calc (j : ℝ) * (∑ i ∈ F', a i * Real.exp (-lam i / 2))
            ≤ ∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2) := hj_mul
          _ = (Real.pi ^ 2 / (2 * δ)) *
                ((2 * δ / Real.pi ^ 2) * ∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2)) := by
              field_simp [hδ_pos.ne', Real.pi_ne_zero]
          _ ≤ (Real.pi ^ 2 / (2 * δ)) * K₀ :=
              mul_le_mul_of_nonneg_left hlam_sum (by positivity)
      rw [le_div_iff₀ hj_pos, mul_comm]
      exact h1
    let x₀ : ℝ := (j : ℝ) + 1 / 2
    let Wj : ℝ → ℝ := fun t => (1 + Real.cos (x₀ * t)) * (1 - |t| / δ)
    have hWj_cont : Continuous Wj :=
      (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.sub (continuous_abs.div_const δ))
    have hWj_nn : ∀ t ∈ Set.Icc (-δ) δ, 0 ≤ Wj t := by
      intro t ht
      dsimp [Wj]
      have h1 : 0 ≤ 1 + Real.cos (x₀ * t) := by linarith [Real.neg_one_le_cos (x₀ * t)]
      have h2 : |t| / δ ≤ 1 := (div_le_one hδ_pos).mpr (abs_le.mpr ⟨ht.1, ht.2⟩)
      exact mul_nonneg h1 (by linarith)
    have hWj_bd : ∀ t ∈ Set.Icc (-δ) δ, |Wj t| ≤ 2 := by
      intro t ht
      rw [abs_of_nonneg (hWj_nn t ht)]
      dsimp [Wj]
      have h1 : 1 + Real.cos (x₀ * t) ≤ 2 := by linarith [Real.cos_le_one (x₀ * t)]
      have h2 : 1 - |t| / δ ≤ 1 := by
        have hnn : 0 ≤ |t| / δ := by positivity
        linarith
      have h2_nn : 0 ≤ 1 - |t| / δ := by
        have hle : |t| / δ ≤ 1 := (div_le_one hδ_pos).mpr (abs_le.mpr ⟨ht.1, ht.2⟩)
        linarith
      nlinarith
    have hσ_ineq : ∀ σ : ℝ, 0 < σ → σ ≤ δ →
        (2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) ≤ K₀ := by
      intro σ hσ_pos hσ_le
      have hana_side :
          ∫ t in (-δ)..δ,
            (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
              U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re * Wj t ≤ K₀ := by
        have hcongr_int :
            (∫ t in (-δ)..δ,
              (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
                U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re * Wj t) =
            (∫ t in (-δ)..δ, (-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * Wj t) +
              ∫ t in (-δ)..δ,
                (-(deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
                  g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re) * Wj t := by
          have hp_int : IntervalIntegrable
              (fun t : ℝ => (-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * Wj t) volume (-δ) δ := by
            have hden_cont : Continuous (fun t : ℝ => σ ^ 2 + t ^ 2) :=
              continuous_const.add (continuous_id.pow 2)
            exact ((continuous_const.div hden_cont
              (fun t => by nlinarith [sq_nonneg t])).mul hWj_cont).intervalIntegrable _ _
          have hr_cont : ContinuousOn
              (fun t : ℝ =>
                (-(deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
                  g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re) * Wj t)
              (Set.uIcc (-δ) δ) := by
            rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)]
            refine ContinuousOn.mul ?_ hWj_cont.continuousOn
            refine ContinuousOn.neg (Complex.reCLM.continuous.comp_continuousOn ?_)
            have hline_cont : Continuous (fun t : ℝ =>
                (1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) :=
              continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
            refine hdg_cont.comp hline_cont.continuousOn ?_
            intro t ht
            rw [Metric.mem_closedBall, dist_eq_norm]
            have hsub : (1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I - (1 / 2 : ℂ) =
                (σ : ℂ) + (t : ℂ) * Complex.I := by ring
            rw [hsub]
            calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
                ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |σ| + |t| := by simp [Complex.norm_real]
              _ ≤ δ + δ := add_le_add (by rw [abs_of_pos hσ_pos]; exact hσ_le)
                  (abs_le.mpr ⟨ht.1, ht.2⟩)
              _ = 2 * δ := by ring
          rw [← intervalIntegral.integral_add hp_int (hr_cont.intervalIntegrable)]
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)] at ht
          rw [hlogDeriv_id hσ_pos hσ_le ht, Complex.sub_re, re_neg_int_div_add_mul_I]
          ring
        rw [hcongr_int]
        have hpole_bd := criticalLine_pole_bandLimited_integral_bound c₀ hσ_pos hδ_pos.le
          (by norm_num : (0 : ℝ) ≤ 2) Wj hWj_cont.continuousOn hWj_bd
        have hpole_le : (∫ t in (-δ)..δ, (-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * Wj t) ≤
            2 * |(c₀ : ℝ)| * Real.pi := by
          have h1 := le_abs_self (∫ t in (-δ)..δ, (-(c₀ : ℝ) * σ / (σ ^ 2 + t ^ 2)) * Wj t)
          linarith
        have hrem_le : (∫ t in (-δ)..δ,
            (-(deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
              g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re) * Wj t) ≤ 4 * δ * M_R' := by
          have hnorm_rem : ‖∫ t in (-δ)..δ,
              (-(deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
                g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re) * Wj t‖ ≤
              (2 * M_R') * |δ - (-δ)| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
            rw [Set.uIoc_of_le (by linarith : -δ ≤ δ)] at ht
            have ht_cc : t ∈ Set.Icc (-δ) δ := ⟨ht.1.le, ht.2⟩
            let s : ℂ := (1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I
            have hs_cb : s ∈ Metric.closedBall (1 / 2 : ℂ) (2 * δ) := by
              rw [Metric.mem_closedBall, dist_eq_norm]
              have hsub : s - (1 / 2 : ℂ) = (σ : ℂ) + (t : ℂ) * Complex.I := by dsimp [s]; ring
              rw [hsub]
              calc ‖(σ : ℂ) + (t : ℂ) * Complex.I‖
                  ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
                _ = |σ| + |t| := by simp [Complex.norm_real]
                _ ≤ δ + δ := add_le_add (by rw [abs_of_pos hσ_pos]; exact hσ_le)
                    (abs_le.mpr ⟨ht_cc.1, ht_cc.2⟩)
                _ = 2 * δ := by ring
            rw [Real.norm_eq_abs, abs_mul, abs_neg]
            have hre_le : |(deriv g s / g s).re| ≤ M_R' :=
              (Complex.abs_re_le_norm _).trans ((hMR_bound s hs_cb).trans (le_max_right 0 M_R))
            calc |(deriv g s / g s).re| * |Wj t|
                ≤ M_R' * 2 := mul_le_mul hre_le (hWj_bd t ht_cc) (abs_nonneg _) hMR'_nn
              _ = 2 * M_R' := by ring
          rw [Real.norm_eq_abs] at hnorm_rem
          have habs_δ : |δ - (-δ)| = 2 * δ := by
            rw [sub_neg_eq_add, ← two_mul, abs_of_pos (mul_pos two_pos hδ_pos)]
          rw [habs_δ] at hnorm_rem
          linarith [le_abs_self (∫ t in (-δ)..δ,
            (-(deriv g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I) /
              g ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re) * Wj t)]
        dsimp [K₀]
        linarith
      have hdir_side :
          (2 * δ / Real.pi ^ 2) *
            (∑ i ∈ F', lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) ≤
          ∫ t in (-δ)..δ,
            (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
              U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re * Wj t := by
        let μ : Measure ℝ := volume.restrict (Set.Ioc (-δ) δ)
        let termF : ι → ℝ → ℝ := fun i t =>
          lam i * a i * Real.exp (-lam i * (1 / 2 + σ)) * Real.cos (lam i * t) * Wj t
        have htermF_int : ∀ i : ι, Integrable (termF i) μ := fun i =>
          ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).mul hWj_cont).integrableOn_Ioc
        have hμ_len : μ.real Set.univ = 2 * δ := by
          simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
          rw [ENNReal.toReal_ofReal (by linarith)]
          ring
        have htermF_sum : Summable (fun i : ι => ∫ t, ‖termF i t‖ ∂μ) := by
          refine Summable.of_norm_bounded
            ((hsum_deriv (1 / 2 + σ) (by linarith)).mul_left (4 * δ)) fun i => ?_
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
          have hbd_ae : ∀ᵐ t ∂μ, ‖termF i t‖ ≤
              2 * (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            refine Eventually.of_forall fun t ht => ?_
            dsimp [termF]
            rw [abs_mul, abs_mul,
              abs_of_nonneg (mul_nonneg (mul_nonneg (hlam i) (ha i)) (Real.exp_pos _).le)]
            have h1 : |Real.cos (lam i * t)| ≤ 1 := Real.abs_cos_le_one _
            have h2 : |Wj t| ≤ 2 := hWj_bd t ⟨ht.1.le, ht.2⟩
            have hw12 : |Real.cos (lam i * t)| * |Wj t| ≤ 2 := by nlinarith [abs_nonneg (Wj t)]
            calc (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) * |Real.cos (lam i * t)| * |Wj t|
                = (|Real.cos (lam i * t)| * |Wj t|) *
                    (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) := by ring
              _ ≤ 2 * (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) :=
                  mul_le_mul_of_nonneg_right hw12
                    (mul_nonneg (mul_nonneg (hlam i) (ha i)) (Real.exp_pos _).le)
          calc ∫ t, ‖termF i t‖ ∂μ
              ≤ ∫ _t, (2 * (lam i * a i * Real.exp (-lam i * (1 / 2 + σ)))) ∂μ :=
                integral_mono_ae (htermF_int i).norm (integrable_const _) hbd_ae
            _ = 4 * δ * (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) := by
                rw [integral_const, hμ_len, smul_eq_mul]
                ring
        have hhasSum_int := hasSum_integral_of_summable_integral_norm htermF_int htermF_sum
        have htsum_eq :
            (∫ t in (-δ)..δ,
              (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
                U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re * Wj t) =
            ∑' i : ι, ∫ t in (-δ)..δ, termF i t := by
          rw [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
          have hpt : ∀ t : ℝ,
              (-(deriv U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)) /
                U ((1 / 2 : ℂ) + (σ : ℂ) + (t : ℂ) * Complex.I)).re * Wj t =
              ∑' i : ι, termF i t := by
            intro t
            rw [hlogDeriv_series hσ_pos, ← tsum_mul_right]
          simp_rw [hpt]
          have h1 := hhasSum_int.tsum_eq.symm
          simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using h1
        rw [htsum_eq]
        have hsingle_eval : ∀ i : ι,
            (∫ t in (-δ)..δ, termF i t) =
              (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) *
                (fejerCosineKernel δ (lam i) +
                  (1 / 2) * fejerCosineKernel δ (lam i - x₀) +
                  (1 / 2) * fejerCosineKernel δ (lam i + x₀)) := by
          intro i
          have hpull : (∫ t in (-δ)..δ, termF i t) =
              (lam i * a i * Real.exp (-lam i * (1 / 2 + σ))) *
                ∫ t in (-δ)..δ, Real.cos (lam i * t) * Wj t := by
            dsimp [termF]
            simp_rw [mul_assoc (lam i * a i * Real.exp (-lam i * (1 / 2 + σ)))]
            exact intervalIntegral.integral_const_mul _ _
          rw [hpull]
          congr 1
          have htrig : ∀ t : ℝ, Real.cos (lam i * t) * Wj t =
              (1 - |t| / δ) * Real.cos (lam i * t) +
                ((1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i - x₀) * t)) +
                  (1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i + x₀) * t))) := by
            intro t
            dsimp [Wj]
            have hsub : (lam i - x₀) * t = lam i * t - x₀ * t := by ring
            have hadd : (lam i + x₀) * t = lam i * t + x₀ * t := by ring
            rw [hsub, hadd, Real.cos_sub, Real.cos_add]
            ring
          simp_rw [htrig]
          have hc1 : Continuous (fun t : ℝ => (1 - |t| / δ) * Real.cos (lam i * t)) :=
            (continuous_const.sub (continuous_abs.div_const δ)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))
          have hc2 : Continuous (fun t : ℝ => (1 - |t| / δ) * Real.cos ((lam i - x₀) * t)) :=
            (continuous_const.sub (continuous_abs.div_const δ)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))
          have hc3 : Continuous (fun t : ℝ => (1 - |t| / δ) * Real.cos ((lam i + x₀) * t)) :=
            (continuous_const.sub (continuous_abs.div_const δ)).mul
              (Real.continuous_cos.comp (continuous_const.mul continuous_id))
          have hc2' : Continuous (fun t : ℝ =>
              (1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i - x₀) * t))) :=
            continuous_const.mul hc2
          have hc3' : Continuous (fun t : ℝ =>
              (1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i + x₀) * t))) :=
            continuous_const.mul hc3
          have hc23 : Continuous (fun t : ℝ =>
              (1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i - x₀) * t)) +
                (1 / 2) * ((1 - |t| / δ) * Real.cos ((lam i + x₀) * t))) :=
            hc2'.add hc3'
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
              (hc23.intervalIntegrable _ _),
            intervalIntegral.integral_add (hc2'.intervalIntegrable _ _)
              (hc3'.intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          unfold fejerCosineKernel
          ring
        have hterm_nn : ∀ i : ι, 0 ≤ ∫ t in (-δ)..δ, termF i t := by
          intro i
          rw [hsingle_eval i]
          refine mul_nonneg (mul_nonneg (mul_nonneg (hlam i) (ha i)) (Real.exp_pos _).le) ?_
          have h1 := hfej_nn (lam i)
          have h2 := hfej_nn (lam i - x₀)
          have h3 := hfej_nn (lam i + x₀)
          linarith
        have hsum_le_tsum : (∑ i ∈ F', ∫ t in (-δ)..δ, termF i t) ≤
            ∑' i : ι, ∫ t in (-δ)..δ, termF i t := by
          have hs_int : Summable (fun i : ι => ∫ t in (-δ)..δ, termF i t) := by
            simpa only [intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)] using
              hhasSum_int.summable
          exact hs_int.sum_le_tsum F' (fun i _ => hterm_nn i)
        refine le_trans ?_ hsum_le_tsum
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [hsingle_eval i, mul_comm (2 * δ / Real.pi ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (mul_nonneg (hlam i) (ha i)) (Real.exp_pos _).le)
        have hmem := (Finset.mem_filter.mp hi).2
        have habs_x₀ : |lam i - x₀| ≤ 1 := by
          dsimp [x₀]
          rw [abs_le]
          exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have h1 := hfej_nn (lam i)
        have h2 := hfej_lo (lam i - x₀) habs_x₀
        have h3 := hfej_nn (lam i + x₀)
        have h2_eq : 2 * δ / Real.pi ^ 2 = (1 / 2) * (4 / Real.pi ^ 2 * δ) := by ring
        linarith
      exact hdir_side.trans hana_side
    have htend : Tendsto
        (fun σ : ℝ => (2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i * (1 / 2 + σ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2)))) := by
      have hcont : Continuous (fun σ : ℝ => (2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i * (1 / 2 + σ)))) :=
        continuous_const.mul (continuous_finsetSum F' fun i _ =>
          continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.add continuous_id))))
      have hval0 : (2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i * (1 / 2 + (0 : ℝ)))) =
          (2 * δ / Real.pi ^ 2) *
          (∑ i ∈ F', lam i * a i * Real.exp (-lam i / 2)) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 2
        ring
      rw [← hval0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with σ hσ
    exact hσ_ineq σ hσ.1 hσ.2.le
  refine ⟨⟨K, hK_nn, hbin_bd⟩, ?_⟩
  have hsq_sum : Summable (fun j : ℕ => K ^ 2 * ((j : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).congr
      (fun j => by rw [Real.rpow_two]) |>.mul_left (K ^ 2)
  have htail : Summable (fun m : ℕ => (dirichletHalfLineBin a lam (m + 1)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_)
      ((summable_nat_add_iff 1).mpr hsq_sum)
    have hb_nn : 0 ≤ dirichletHalfLineBin a lam (m + 1) := by
      unfold dirichletHalfLineBin
      refine tsum_nonneg fun i => ?_
      split_ifs
      · exact mul_nonneg (ha i) (Real.exp_pos _).le
      · exact le_rfl
    have hbm := hbin_bd (m + 1) (Nat.succ_pos m)
    calc (dirichletHalfLineBin a lam (m + 1)) ^ 2
        ≤ (K / ((m + 1 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ hb_nn hbm 2
      _ = K ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]
  exact (summable_nat_add_iff 1).mp htail

end TruthMines.NonNormalPrimeAutomorphicInduction

end

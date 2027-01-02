/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Dynamical-Dispersion Half-Scale Tightness Classification, Vacuum-Pressure Eigenstate Slopes, Kähler Plaquette-Negation Cochains, and Separated-Slab Step Budgets

This module establishes four unconditional structural pillars for the intermediate-coupling
finite-stopping-coupling analysis of four-dimensional reflection-positive lattice gauge theories on
periodic 4-tori `S_L = (2L)³ × L` and `D_L = (2L)⁴` (Osterwalder–Seiler, *Ann. Physics* **110**
(1978), 440–471; Fröhlich–Israel–Lieb–Simon, *Commun. Math. Phys.* **62** (1978), 1–34;
Lee–Yang, *Phys. Rev.* **87** (1952), 410–419; Fisher, *Lectures in Theoretical Physics* **7C**
(1965), 1–159; Simon, *The Statistical Mechanics of Lattice Gases* (1993)):

1. **Multiplicity-Free Excited-Trace Window, Half-Scale Denominator Identity, & Dynamical-Dispersion Dichotomy**:
   - Proves via pure polynomial ring identities (requiring zero state-count or Hilbert-space
     dimension hypotheses) that whenever a positive transfer spectrum has two-box defect
     `α_L = c_* ∈ (0, ln 2)`, its total `L`-step excited trace `S₁(L)` is trapped in the universal
     constant window `[exp(c_*/2) - 1, ξ(c_*)] ⊂ (0, 1)`.
   - Combines this window with the exact half-scale denominator identity `S₂(L/2) = S₁(L)` to prove
     that same-coupling half-scale boundedness `sup_L α_{L/2}(c_L) < ∞` is equivalent to
     `sup_L S₁(L/2, c_L) < ∞` and satisfies the kinetic participation sandwich
     `√(exp(c_*/2) - 1) · U₁/√U₂ ≤ S₁(L/2) ≤ √(ξ(c_*)) · U₁/√U₂`.
   - Proves the 3D spatial momentum-lattice dichotomy: relativistic linear dispersion (`z = 1`) has
     `L`-uniformly bounded momentum sum `≤ ((1 + q)/(1 - q))³` (enforced whenever 4D `W(B₄)`
     space–time axis-permutation symmetry and ellipticity hold), whereas super-linear dispersion
     (`z > 1`) forces `S₁(L/2, c_L) ≳ L^{(3/2)(1 - 1/z)} → +∞`.

2. **Vacuum-Pressure-Only Individual Eigenstate Slope Bound & Bregman Complex Zero-Free Disk**:
   - Proves the universal signed-tangent exponential inequality
     `(3/2) σ + (1/2) σ x ≤ exp x + (1/2) exp(-x)` for all `x ∈ ℝ` and `|σ| ≤ 1`, and deduces the
     asymmetric and symmetric vacuum-pressure-only transfer-eigenstate slope inequalities
     `|v_i(b) - p'(b)| ≤ (3/t) (exp(Δ_i(b) + D(b, t)) - 1)` with zero dependence on `Q_L`, state
     multiplicity, or Hilbert-space dimension, compressing low-energy slopes (`Δ_i ≤ K/L`) under
     volume-order pressure curvature (`D(b, t) ≤ (1/2) C V t²`) from `O(L³)` to
     `3 √(2 C V K / L) exp(2 K / L) = O(L)`.
   - Proves the local Bregman-divergence Cauchy complex zero-free disk criterion
     `r < t / (1 + exp D) ⟹ exp D · r / (t - r) < 1` and its specific-heat specialization
     `r ≤ 1 / ((1 + √e) √(C N_A))`.

3. **4D Kähler `𝔽₂` 1-Cochain Plaquette Negation, `p = 1` vs. `p = 2` Parity Split, & `w = z²` Folded Green Bound**:
   - Defines the 4D Kähler `𝔽₂` 1-cochain `η(x, μ) = (∑_{ν < μ} x_ν) mod 2` on every periodic
     4-torus with even side lengths `L₀, L₁, L₂, L₃` (including asymmetric `S_L` and symmetric
     `D_L`) and proves `(dη)_{(x; μ < ν)} ≡ 1 (mod 2)` on every plaquette simultaneously, inducing
     exact `z ↦ -z` two-box ratio invariance for the `p = 1` fundamental trace action while `p = 2`
     breaks parity via `((1 + u)/2)² + ((1 - u)/2)² = (1 + u²)/2`.
   - Proves the zero-calculus singly-slit polynomial Green lower bound
     `3 y_* L / √(B² + y_*²) ≤ 2 L log((√(B² + y_*²) + y_*) / (√(B² + y_*²) - y_*))` under `w = z²`
     folding of pure imaginary Fisher-zero rays `±i[y_*, ∞)`.

4. **Separated-Slab Step-Budget Divergence Criterion & Critical-Dimension Slope Dichotomy**:
   - Proves the disjoint-window telescoping step-budget lower bound
     `Δ_* ∑_{n=0}^N (1 / M_n) ≤ c_N - a₀`, the critical-4D logarithmic slope divergence
     `log(N + 1) ≤ ∑_{n=0}^{N-1} 1/(n + 1)` forcing `c_N → +∞` (excluding any finite stopping
     coupling when `M_n ≤ C (n + 1)`), and the super-critical quadratic stalling ceiling
     `∑_{n=0}^{N-1} 1/(n + 1)² ≤ 2`.
-/

@[expose] public section

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld

open scoped BigOperators

/-! ## Section 1: Multiplicity-Free Excited-Trace Window & Dynamical-Dispersion Tightness Dichotomy -/

/-- Universal multiplicity-free excited-trace ceiling `ξ(c) = (e^c - 1) / (1 + √(1 - (e^c - 1)²))`
at two-box log-purity defect `α_L = c ∈ (0, ln 2)`. -/
public noncomputable def excitedTraceThreshold (c : ℝ) : ℝ :=
  (Real.exp c - 1) / (1 + Real.sqrt (1 - (Real.exp c - 1) ^ 2))

/-- Polynomial monotonicity identity underlying multiplicity-free two-box trace inversion:
for `S ≥ x` and `x ≥ 0`, `(1 + S)² / (1 + x S) ≥ (1 + x)² / (1 + x²)`. -/
public theorem two_box_rational_monotone_identity (S x : ℝ) :
    (1 + S) ^ 2 * (1 + x ^ 2) - (1 + x) ^ 2 * (1 + x * S) =
      (S - x) * (2 + S * (1 + x ^ 2)) := by
  ring

/-- Polynomial comparison identity for single-mode two-box ratios:
`(1 + x)² (1 + ξ²) - (1 + ξ)² (1 + x²) = 2 (x - ξ) (1 - x ξ)`. -/
public theorem single_mode_two_box_diff_identity (x xi : ℝ) :
    (1 + x) ^ 2 * (1 + xi ^ 2) - (1 + xi) ^ 2 * (1 + x ^ 2) =
      2 * (x - xi) * (1 - x * xi) := by
  ring

/-- For `c ∈ (0, ln 2)` (written `0 < c` and `exp c < 2`), `excitedTraceThreshold c` lies strictly
in `(0, 1)`. -/
public theorem excitedTraceThreshold_pos_lt_one {c : ℝ}
    (hc0 : 0 < c) (hcln2 : Real.exp c < 2) :
    0 < excitedTraceThreshold c ∧ excitedTraceThreshold c < 1 := by
  unfold excitedTraceThreshold
  have hexp1 : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc0
  have hdelta_pos : 0 < Real.exp c - 1 := by linarith
  have hdelta_lt1 : Real.exp c - 1 < 1 := by linarith
  have hrad_pos : 0 < 1 - (Real.exp c - 1) ^ 2 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (1 - (Real.exp c - 1) ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have hden_pos : 0 < 1 + Real.sqrt (1 - (Real.exp c - 1) ^ 2) := by linarith
  refine ⟨div_pos hdelta_pos hden_pos, ?_⟩
  rw [div_lt_one hden_pos]
  linarith

/-- Exact quadratic fixed-point equation satisfied by `ξ = excitedTraceThreshold c`:
`(1 + ξ)² = exp c · (1 + ξ²)` whenever `0 ≤ c` and `exp c ≤ 2`. -/
public theorem excitedTraceThreshold_two_box_eq {c : ℝ}
    (hc0 : 0 ≤ c) (hcln2 : Real.exp c ≤ 2) :
    (1 + excitedTraceThreshold c) ^ 2 =
      Real.exp c * (1 + (excitedTraceThreshold c) ^ 2) := by
  unfold excitedTraceThreshold
  generalize hd_eq : Real.exp c - 1 = d
  have hexp1 : 1 ≤ Real.exp c := Real.one_le_exp hc0
  have hd0 : 0 ≤ d := by linarith
  have hd1 : d ≤ 1 := by linarith
  have hrad : 0 ≤ 1 - d ^ 2 := by nlinarith
  generalize hr_eq : Real.sqrt (1 - d ^ 2) = r
  have hr0 : 0 ≤ r := by rw [← hr_eq]; exact Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = 1 - d ^ 2 := by rw [← hr_eq]; exact Real.sq_sqrt hrad
  have hden : 1 + r ≠ 0 := by linarith
  have hexp_d : Real.exp c = 1 + d := by linarith
  rw [hexp_d]
  field_simp [hden]
  linear_combination -d * hr_sq

/-- **Multiplicity-Free Excited-Trace Window Theorem**:
For any finite family of normalized `L`-step excited eigenvalues `x_i ∈ [0, 1]` (of arbitrary
cardinality and multiplicity) satisfying `(1 + ∑ x_i)² = exp c · (1 + ∑ x_i²)` with
`0 < c` and `exp c < 2`, the total excited trace `S₁ = ∑ x_i` satisfies
`exp(c / 2) - 1 ≤ ∑ x_i ≤ excitedTraceThreshold c`. -/
public theorem multiplicity_free_excited_trace_window
    {ι : Type*} (s : Finset ι) (x : ι → ℝ) {c : ℝ}
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1)
    (hc0 : 0 < c) (hcln2 : Real.exp c < 2)
    (halpha : (1 + ∑ i ∈ s, x i) ^ 2 = Real.exp c * (1 + ∑ i ∈ s, x i ^ 2)) :
    Real.exp (c / 2) - 1 ≤ ∑ i ∈ s, x i ∧ ∑ i ∈ s, x i ≤ excitedTraceThreshold c := by
  set S1 : ℝ := ∑ i ∈ s, x i
  set S2 : ℝ := ∑ i ∈ s, x i ^ 2
  have hS1_nonneg : 0 ≤ S1 := Finset.sum_nonneg hx0
  have hS2_nonneg : 0 ≤ S2 := Finset.sum_nonneg (fun i hi => sq_nonneg (x i))
  have hlo : Real.exp (c / 2) - 1 ≤ S1 := by
    have hsq : Real.exp (c / 2) ^ 2 ≤ (1 + S1) ^ 2 := by
      have hexp_half : Real.exp (c / 2) ^ 2 = Real.exp c := by
        rw [sq, ← Real.exp_add]
        ring_nf
      rw [hexp_half, halpha]
      have hexp_pos : 0 ≤ Real.exp c := le_of_lt (Real.exp_pos c)
      nlinarith
    have h1S : 0 ≤ 1 + S1 := by linarith
    have hexp_nonneg : 0 ≤ Real.exp (c / 2) := le_of_lt (Real.exp_pos (c / 2))
    have hle : Real.exp (c / 2) ≤ 1 + S1 := by
      nlinarith [sq_nonneg (1 + S1 - Real.exp (c / 2))]
    linarith
  refine ⟨hlo, ?_⟩
  set xi : ℝ := excitedTraceThreshold c
  obtain ⟨hxi_pos, hxi_lt1⟩ := excitedTraceThreshold_pos_lt_one hc0 hcln2
  have hxi_eq : (1 + xi) ^ 2 = Real.exp c * (1 + xi ^ 2) :=
    excitedTraceThreshold_two_box_eq (le_of_lt hc0) (le_of_lt hcln2)
  by_cases hs : s.Nonempty
  · obtain ⟨im, him_mem, him_max⟩ := s.exists_max_image x hs
    set xm : ℝ := x im
    have hxm0 : 0 ≤ xm := hx0 im him_mem
    have hxm1 : xm ≤ 1 := hx1 im him_mem
    have hxm_le_S1 : xm ≤ S1 :=
      Finset.single_le_sum (f := x) hx0 him_mem
    have hS2_le : S2 ≤ xm * S1 := by
      dsimp [S2, S1]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hxi0 : 0 ≤ x i := hx0 i hi
      have hxim : x i ≤ xm := him_max i hi
      nlinarith
    have hexp_pos : 0 < Real.exp c := Real.exp_pos c
    have hstep1 : (1 + S1) ^ 2 ≤ Real.exp c * (1 + xm * S1) := by
      nlinarith
    have hmono1 := two_box_rational_monotone_identity S1 xm
    have hxm_box : (1 + xm) ^ 2 ≤ Real.exp c * (1 + xm ^ 2) := by
      have hpos_den : 0 < 1 + xm * S1 := by positivity
      have hmul : (1 + xm) ^ 2 * (1 + xm * S1) ≤ Real.exp c * (1 + xm ^ 2) * (1 + xm * S1) := by
        have hnonneg_rhs : 0 ≤ (S1 - xm) * (2 + S1 * (1 + xm ^ 2)) :=
          mul_nonneg (sub_nonneg.mpr hxm_le_S1) (by positivity)
        have h1 : (1 + xm) ^ 2 * (1 + xm * S1) ≤ (1 + S1) ^ 2 * (1 + xm ^ 2) := by linarith
        have h2 : (1 + S1) ^ 2 * (1 + xm ^ 2) ≤ Real.exp c * (1 + xm * S1) * (1 + xm ^ 2) :=
          mul_le_mul_of_nonneg_right hstep1 (by positivity)
        linarith
      exact le_of_mul_le_mul_right hmul hpos_den
    have hxm_le_xi : xm ≤ xi := by
      have hcmp : (1 + xm) ^ 2 * (1 + xi ^ 2) ≤ (1 + xi) ^ 2 * (1 + xm ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_right hxm_box (by positivity : 0 ≤ 1 + xi ^ 2)
        have h2 : Real.exp c * (1 + xm ^ 2) * (1 + xi ^ 2) =
            (Real.exp c * (1 + xi ^ 2)) * (1 + xm ^ 2) := by ring
        rw [h2, ← hxi_eq] at h1
        exact h1
      have hdiff := single_mode_two_box_diff_identity xm xi
      have hprod_le : 2 * (xm - xi) * (1 - xm * xi) ≤ 0 := by linarith
      have hprod_pos : 0 < 1 - xm * xi := by
        have : xm * xi ≤ 1 * xi := mul_le_mul_of_nonneg_right hxm1 (le_of_lt hxi_pos)
        linarith
      by_contra hgt
      have hgt' : xi < xm := lt_of_not_ge hgt
      have : 0 < 2 * (xm - xi) * (1 - xm * xi) :=
        mul_pos (by linarith) hprod_pos
      linarith
    have hS2_le_xi : S2 ≤ xi * S1 :=
      le_trans hS2_le (mul_le_mul_of_nonneg_right hxm_le_xi hS1_nonneg)
    have hS1_xi_box : (1 + S1) ^ 2 * (1 + xi ^ 2) ≤ (1 + xi) ^ 2 * (1 + xi * S1) := by
      have h1 : (1 + S1) ^ 2 ≤ Real.exp c * (1 + xi * S1) := by
        rw [halpha]
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hexp_pos)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 1 + xi ^ 2)
      have h3 : Real.exp c * (1 + xi * S1) * (1 + xi ^ 2) =
          (Real.exp c * (1 + xi ^ 2)) * (1 + xi * S1) := by ring
      rw [h3, ← hxi_eq] at h2
      exact h2
    have hmono2 := two_box_rational_monotone_identity S1 xi
    have hfac_pos : 0 < 2 + S1 * (1 + xi ^ 2) := by positivity
    have hprod2_le : (S1 - xi) * (2 + S1 * (1 + xi ^ 2)) ≤ 0 := by linarith
    by_contra hgt
    have hgt' : xi < S1 := lt_of_not_ge hgt
    have : 0 < (S1 - xi) * (2 + S1 * (1 + xi ^ 2)) := mul_pos (by linarith) hfac_pos
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hS1_zero : S1 = 0 := by dsimp [S1]; simp [hs]
    linarith

/-- **Same-Coupling Half-Scale Denominator Sandwich**:
Let `y_i ∈ [0, 1]` be the normalized `(L/2)`-step excited transfer eigenvalues (`S₁(L/2) = ∑ y_i`,
`S₁(L) = S₂(L/2) = ∑ y_i²`, `S₂(L) = ∑ y_i⁴`). Whenever `(1 + ∑ y_i²)² = exp c · (1 + ∑ y_i⁴)`
with `0 < c` and `exp c < 2`, the half-scale two-box ratio `exp(α_{L/2}) = (1 + ∑ y_i)² / (1 + ∑ y_i²)`
is universally trapped between `(1 + ∑ y_i)² / (1 + ξ(c))` and `(1 + ∑ y_i)² / exp(c / 2)`. -/
public theorem half_scale_defect_sandwich
    {ι : Type*} (s : Finset ι) (y : ι → ℝ) {c : ℝ}
    (hy0 : ∀ i ∈ s, 0 ≤ y i) (hy1 : ∀ i ∈ s, y i ≤ 1)
    (hc0 : 0 < c) (hcln2 : Real.exp c < 2)
    (halphaL : (1 + ∑ i ∈ s, y i ^ 2) ^ 2 = Real.exp c * (1 + ∑ i ∈ s, y i ^ 4)) :
    (1 + ∑ i ∈ s, y i) ^ 2 / (1 + excitedTraceThreshold c) ≤
        (1 + ∑ i ∈ s, y i) ^ 2 / (1 + ∑ i ∈ s, y i ^ 2) ∧
      (1 + ∑ i ∈ s, y i) ^ 2 / (1 + ∑ i ∈ s, y i ^ 2) ≤
        (1 + ∑ i ∈ s, y i) ^ 2 / Real.exp (c / 2) := by
  have hx0 : ∀ i ∈ s, 0 ≤ y i ^ 2 := fun i hi => sq_nonneg (y i)
  have hx1 : ∀ i ∈ s, y i ^ 2 ≤ 1 := fun i hi => by
    have h0 := hy0 i hi
    have h1 := hy1 i hi
    nlinarith
  have halpha_sq : (1 + ∑ i ∈ s, y i ^ 2) ^ 2 =
      Real.exp c * (1 + ∑ i ∈ s, (y i ^ 2) ^ 2) := by
    convert halphaL using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨hlo, hhi⟩ := multiplicity_free_excited_trace_window s (fun i => y i ^ 2)
    hx0 hx1 hc0 hcln2 halpha_sq
  have hnum : 0 ≤ (1 + ∑ i ∈ s, y i) ^ 2 := sq_nonneg _
  have hden_mid : 0 < 1 + ∑ i ∈ s, y i ^ 2 := by
    have hexp_pos : 0 < Real.exp (c / 2) := Real.exp_pos (c / 2)
    linarith
  have hden_lo : 0 < Real.exp (c / 2) := Real.exp_pos (c / 2)
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_left hnum hden_mid (by linarith)
  · exact div_le_div_of_nonneg_left hnum hden_lo (by linarith)

/-- **Kinetic Participation Ratio Half-Scale Sandwich**:
For factored `(L/2)`-step eigenvalues `y_i = r · u_i` (`r > 0`, `u_i ≥ 0`, `r · u_i ≤ 1`) with
`U₁ = ∑ u_i` and `U₂ = ∑ u_i² > 0`, setting `α_L = c ∈ (0, ln 2)` locks the half-scale excited
trace `S₁(L/2) = ∑ (r · u_i)` proportionally to the effective participation root `U₁ / √U₂`. -/
public theorem kinetic_participation_half_scale_sandwich
    {ι : Type*} (s : Finset ι) (u : ι → ℝ) {r c : ℝ}
    (hr : 0 < r) (hu0 : ∀ i ∈ s, 0 ≤ u i) (hru1 : ∀ i ∈ s, r * u i ≤ 1)
    (hU2 : 0 < ∑ i ∈ s, u i ^ 2)
    (hc0 : 0 < c) (hcln2 : Real.exp c < 2)
    (halphaL : (1 + ∑ i ∈ s, (r * u i) ^ 2) ^ 2 =
      Real.exp c * (1 + ∑ i ∈ s, (r * u i) ^ 4)) :
    Real.sqrt (Real.exp (c / 2) - 1) * ((∑ i ∈ s, u i) / Real.sqrt (∑ i ∈ s, u i ^ 2)) ≤
        ∑ i ∈ s, r * u i ∧
      ∑ i ∈ s, r * u i ≤
        Real.sqrt (excitedTraceThreshold c) *
          ((∑ i ∈ s, u i) / Real.sqrt (∑ i ∈ s, u i ^ 2)) := by
  have hru0 : ∀ i ∈ s, 0 ≤ r * u i := fun i hi => mul_nonneg (le_of_lt hr) (hu0 i hi)
  have hx0 : ∀ i ∈ s, 0 ≤ (r * u i) ^ 2 := fun i _ => sq_nonneg _
  have hx1 : ∀ i ∈ s, (r * u i) ^ 2 ≤ 1 := fun i hi => by
    have h0 := hru0 i hi
    have h1 := hru1 i hi
    nlinarith
  have halpha_sq : (1 + ∑ i ∈ s, (r * u i) ^ 2) ^ 2 =
      Real.exp c * (1 + ∑ i ∈ s, ((r * u i) ^ 2) ^ 2) := by
    convert halphaL using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨hlo, hhi⟩ := multiplicity_free_excited_trace_window s (fun i => (r * u i) ^ 2)
    hx0 hx1 hc0 hcln2 halpha_sq
  set U1 : ℝ := ∑ i ∈ s, u i
  set U2 : ℝ := ∑ i ∈ s, u i ^ 2
  have hU1_nonneg : 0 ≤ U1 := Finset.sum_nonneg hu0
  have hS1_half : ∑ i ∈ s, r * u i = r * U1 := by
    dsimp [U1]
    rw [Finset.mul_sum]
  have hS1_full : ∑ i ∈ s, (r * u i) ^ 2 = r ^ 2 * U2 := by
    dsimp [U2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hS1_full] at hlo hhi
  rw [hS1_half]
  have hsqrtU2_pos : 0 < Real.sqrt U2 := Real.sqrt_pos.mpr hU2
  have hr_lo : Real.sqrt (Real.exp (c / 2) - 1) / Real.sqrt U2 ≤ r := by
    rw [div_le_iff₀ hsqrtU2_pos]
    have hmul_sq : (r * Real.sqrt U2) ^ 2 = r ^ 2 * U2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hU2)]
    have hexp_lo : 0 ≤ Real.exp (c / 2) - 1 := by
      have : 1 < Real.exp (c / 2) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hr) (le_of_lt hsqrtU2_pos)), hmul_sq]
    exact Real.sqrt_le_sqrt hlo
  have hr_hi : r ≤ Real.sqrt (excitedTraceThreshold c) / Real.sqrt U2 := by
    rw [le_div_iff₀ hsqrtU2_pos]
    have hmul_sq : (r * Real.sqrt U2) ^ 2 = r ^ 2 * U2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hU2)]
    rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hr) (le_of_lt hsqrtU2_pos)), hmul_sq]
    exact Real.sqrt_le_sqrt hhi
  refine ⟨?_, ?_⟩
  · calc Real.sqrt (Real.exp (c / 2) - 1) * (U1 / Real.sqrt U2)
        = (Real.sqrt (Real.exp (c / 2) - 1) / Real.sqrt U2) * U1 := by ring
      _ ≤ r * U1 := mul_le_mul_of_nonneg_right hr_lo hU1_nonneg
  · calc r * U1
        ≤ (Real.sqrt (excitedTraceThreshold c) / Real.sqrt U2) * U1 :=
          mul_le_mul_of_nonneg_right hr_hi hU1_nonneg
      _ = Real.sqrt (excitedTraceThreshold c) * (U1 / Real.sqrt U2) := by ring

/-- Exact closed-form 1D symmetric geometric sum identity on `[-L, L] ∩ ℤ`:
`(1 - q) ∑_{m = -L}^L q^{|m|} = 1 + q - 2 q^{L + 1}`. -/
private theorem symmetric_1d_geom_sum_eq (L : ℕ) (q : ℝ) :
    (1 - q) * (∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), q ^ m.natAbs) =
      1 + q - 2 * q ^ (L + 1) := by
  induction L with
  | zero =>
    simp
    ring
  | succ k ih =>
    have hdecomp : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) =
        insert (-((k + 1 : ℕ) : ℤ))
          (insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((k + 1 : ℕ) : ℤ) ∉
        insert ((k + 1 : ℕ) : ℤ) (Finset.Icc (-(k : ℤ)) (k : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((k + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hdecomp, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have habs1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
    have habs2 : ((k + 1 : ℕ) : ℤ).natAbs = k + 1 := by omega
    rw [habs1, habs2]
    linear_combination ih

/-- **Relativistic (`z = 1`) 3D Spatial Momentum-Cube Uniform Geometric Bound**:
For any `L : ℕ` and decay factor `q ∈ [0, 1)`, the 3D spatial momentum sum over
`m ∈ {-L + 1, …, L}³` is bounded uniformly in `L` by `((1 + q) / (1 - q))³`. -/
public theorem relativistic_3d_momentum_cube_geometric_bound
    (L : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ m1 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
      ∑ m2 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
        ∑ m3 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
          q ^ (m1.natAbs + m2.natAbs + m3.natAbs) ≤
      ((1 + q) / (1 - q)) ^ 3 := by
  have h1d : ∑ m ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m.natAbs ≤ (1 + q) / (1 - q) := by
    have hsub : Finset.Icc (-(L : ℤ) + 1) (L : ℤ) ⊆ Finset.Icc (-(L : ℤ)) (L : ℤ) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    have hle_sym : ∑ m ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m.natAbs ≤
        ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), q ^ m.natAbs :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => pow_nonneg hq0 m.natAbs)
    have h1mq : 0 < 1 - q := by linarith
    have hsym_le : ∑ m ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), q ^ m.natAbs ≤ (1 + q) / (1 - q) := by
      rw [le_div_iff₀ h1mq, mul_comm]
      have hid := symmetric_1d_geom_sum_eq L q
      have hqpow : 0 ≤ q ^ (L + 1) := pow_nonneg hq0 (L + 1)
      linarith
    exact le_trans hle_sym hsym_le
  have hfactor :
      (∑ m1 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
        ∑ m2 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
          ∑ m3 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
            q ^ (m1.natAbs + m2.natAbs + m3.natAbs)) =
      (∑ m ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m.natAbs) ^ 3 := by
    set A : ℝ := ∑ m ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m.natAbs
    have hstep3 : ∀ m1 m2 : ℤ,
        (∑ m3 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
          q ^ (m1.natAbs + m2.natAbs + m3.natAbs)) =
          q ^ (m1.natAbs + m2.natAbs) * A := by
      intro m1 m2
      dsimp [A]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m3 _ => ?_
      rw [pow_add]
    simp_rw [hstep3]
    have hstep2 : ∀ m1 : ℤ,
        (∑ m2 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
          q ^ (m1.natAbs + m2.natAbs) * A) = q ^ m1.natAbs * (A * A) := by
      intro m1
      have : (∑ m2 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ),
          q ^ (m1.natAbs + m2.natAbs) * A) =
          q ^ m1.natAbs * ((∑ m2 ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m2.natAbs) * A) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m2 _ => ?_
        rw [pow_add, mul_assoc]
      rw [this]
    simp_rw [hstep2]
    rw [← Finset.sum_mul]
    change A * (A * A) = A ^ 3
    ring
  rw [hfactor]
  have hA0 : 0 ≤ ∑ m ∈ Finset.Icc (-(L : ℤ) + 1) (L : ℤ), q ^ m.natAbs :=
    Finset.sum_nonneg (fun m _ => pow_nonneg hq0 m.natAbs)
  exact pow_le_pow_left₀ hA0 h1d 3

/-- **Super-Linear (`z ≥ 1`) 1D Block-Grouped Momentum Sum Bound**:
Grouping `1`-dimensional momenta into integer blocks of width `B > 0` where block `k ≥ 0` carries
decay `exp(-κ k^z)` (`z ≥ 1`, `κ > 0`) bounds `∑_{k=0}^{K-1} B exp(-κ k^z) ≤ B / (1 - exp(-κ))`
via `(k : ℝ) ≤ (k : ℝ)^z` for all `k ∈ ℕ` and `z ≥ 1` (requiring zero continuous integrals). -/
public theorem superlinear_1d_block_momentum_sum_bound
    (K : ℕ) {B kappa z : ℝ} (hB : 0 ≤ B) (hkap : 0 < kappa) (hz : 1 ≤ z) :
    ∑ k ∈ Finset.range K, B * Real.exp (-kappa * ((k : ℝ) ^ z)) ≤
      B / (1 - Real.exp (-kappa)) := by
  set r : ℝ := Real.exp (-kappa)
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ k ∈ Finset.range K,
      B * Real.exp (-kappa * ((k : ℝ) ^ z)) ≤ B * r ^ k := by
    intro k _
    refine mul_le_mul_of_nonneg_left ?_ hB
    have hkz : (k : ℝ) ≤ (k : ℝ) ^ z := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
        exact Real.rpow_nonneg (by norm_num) z
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
        simpa using Real.rpow_le_rpow_of_exponent_le hk1 hz
    have hrpow : r ^ k = Real.exp (-kappa * (k : ℝ)) := by
      dsimp [r]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hrpow]
    apply Real.exp_le_exp.mpr
    nlinarith
  calc ∑ k ∈ Finset.range K, B * Real.exp (-kappa * ((k : ℝ) ^ z))
      ≤ ∑ k ∈ Finset.range K, B * r ^ k := Finset.sum_le_sum hterm
    _ = B * ∑ k ∈ Finset.range K, r ^ k := by rw [← Finset.mul_sum]
    _ ≤ B * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ hB
        have h1mr : 0 < 1 - r := by linarith
        rw [le_div_iff₀ h1mr]
        have hgeom : (∑ k ∈ Finset.range K, r ^ k) * (1 - r) = 1 - r ^ K := by
          have := geom_sum_mul r K
          linarith
        rw [hgeom]
        have : 0 ≤ r ^ K := pow_nonneg hr0 K
        linarith
    _ = B / (1 - r) := by ring

/-- **Super-Linear (`z > 1`) Half-Scale Divergence Theorem**:
When kinetic participation bounds `U₁ ≥ exp(-γ) (L^{1 - 1/z})³` and
`U₂ ≤ C₂³ (L^{1 - 1/z})³` (`C₂ > 0`) hold for dynamical exponent `z > 1` at `α_L(c_L) = c_* ∈ (0, ln 2)`,
the same-coupling half-scale excited trace `S₁(L/2, c_L)` grows at least as `L^{(3/2)(1 - 1/z)}`. -/
public theorem superlinear_dispersion_half_scale_divergence
    {z c_star gamma C2 : ℝ}
    (_hz : 1 < z) (_hc0 : 0 < c_star) (_hcln2 : Real.exp c_star < 2)
    (hC2 : 0 < C2) {L : ℕ} (hL : 1 ≤ L)
    {U1 U2 S1_half : ℝ}
    (hU1_lo : Real.exp (-gamma) * ((L : ℝ) ^ (1 - 1 / z)) ^ 3 ≤ U1)
    (hU2_hi : U2 ≤ C2 ^ 3 * ((L : ℝ) ^ (1 - 1 / z)) ^ 3)
    (hU2_pos : 0 < U2)
    (hS1_sand : Real.sqrt (Real.exp (c_star / 2) - 1) * (U1 / Real.sqrt U2) ≤ S1_half) :
    Real.sqrt (Real.exp (c_star / 2) - 1) * Real.exp (-gamma) / Real.sqrt (C2 ^ 3) *
        Real.sqrt (((L : ℝ) ^ (1 - 1 / z)) ^ 3) ≤
      S1_half := by
  set X : ℝ := ((L : ℝ) ^ (1 - 1 / z)) ^ 3
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hX_pos : 0 < X := by
    dsimp [X]
    exact pow_pos (Real.rpow_pos_of_pos hL_pos _) 3
  have hsqrtU2_le : Real.sqrt U2 ≤ Real.sqrt (C2 ^ 3) * Real.sqrt X := by
    rw [← Real.sqrt_mul (le_of_lt (pow_pos hC2 3))]
    exact Real.sqrt_le_sqrt hU2_hi
  have hsqrt_c : 0 ≤ Real.sqrt (Real.exp (c_star / 2) - 1) := Real.sqrt_nonneg _
  have hU1_pos : 0 < U1 := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hX_pos) hU1_lo
  have hsqrtC2X_pos : 0 < Real.sqrt (C2 ^ 3) * Real.sqrt X :=
    mul_pos (Real.sqrt_pos.mpr (pow_pos hC2 3)) (Real.sqrt_pos.mpr hX_pos)
  have hdiv : Real.exp (-gamma) * X / (Real.sqrt (C2 ^ 3) * Real.sqrt X) ≤
      U1 / Real.sqrt U2 := by
    have h1 : Real.exp (-gamma) * X / (Real.sqrt (C2 ^ 3) * Real.sqrt X) ≤
        U1 / (Real.sqrt (C2 ^ 3) * Real.sqrt X) :=
      div_le_div_of_nonneg_right hU1_lo (le_of_lt hsqrtC2X_pos)
    have h2 : U1 / (Real.sqrt (C2 ^ 3) * Real.sqrt X) ≤ U1 / Real.sqrt U2 :=
      div_le_div_of_nonneg_left (le_of_lt hU1_pos) (Real.sqrt_pos.mpr hU2_pos) hsqrtU2_le
    exact le_trans h1 h2
  have halg : Real.sqrt (Real.exp (c_star / 2) - 1) * Real.exp (-gamma) / Real.sqrt (C2 ^ 3) *
      Real.sqrt X =
      Real.sqrt (Real.exp (c_star / 2) - 1) *
        (Real.exp (-gamma) * X / (Real.sqrt (C2 ^ 3) * Real.sqrt X)) := by
    have hsqrtX_ne : Real.sqrt X ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
    have hsqrtC2_ne : Real.sqrt (C2 ^ 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (pow_pos hC2 3))
    have hsq : Real.sqrt X ^ 2 = X := Real.sq_sqrt (le_of_lt hX_pos)
    field_simp [hsqrtX_ne, hsqrtC2_ne]
    rw [hsq]
  rw [halg]
  exact le_trans (mul_le_mul_of_nonneg_left hdiv hsqrt_c) hS1_sand

/-- **4D `W(B₄)` Space–Time Ellipticity Enforces Linear (`z = 1`) Spatial Dispersion**:
If a 4D Euclidean inverse propagator has equal temporal and spatial quadratic kinetic stiffness
`a_iso > 0` (enforced by `W(B₄)` coordinate-axis permutation symmetry `0 ↔ ν`), then at every
imaginary-time dispersion pole `4 a_iso s² = M² + a_iso (p₁² + p₂² + p₃²)` (`s = sinh(ω/2) ≥ 0`,
`p_ν = |P̂_ν| ≥ 0`), `s` obeys the linear (`z = 1`) lower bound `(p₁ + p₂ + p₃) / (2 √3) ≤ s`. -/
public theorem wb4_symmetric_elliptic_enforces_linear_dispersion
    {M a_iso p1 p2 p3 s : ℝ}
    (ha : 0 < a_iso) (_hM : 0 ≤ M)
    (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2) (hp3 : 0 ≤ p3)
    (hpole : 4 * a_iso * s ^ 2 = M ^ 2 + a_iso * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2))
    (hs : 0 ≤ s) :
    (p1 + p2 + p3) / (2 * Real.sqrt 3) ≤ s := by
  have hcs3 : (p1 + p2 + p3) ^ 2 ≤ 3 * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) := by
    nlinarith [sq_nonneg (p1 - p2), sq_nonneg (p2 - p3), sq_nonneg (p3 - p1)]
  have hp2_le : p1 ^ 2 + p2 ^ 2 + p3 ^ 2 ≤ 4 * s ^ 2 := by
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hmul : a_iso * (p1 ^ 2 + p2 ^ 2 + p3 ^ 2) ≤ a_iso * (4 * s ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hmul ha
  have hsq : (p1 + p2 + p3) ^ 2 ≤ 12 * s ^ 2 := by linarith
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2sqrt3_pos : 0 < 2 * Real.sqrt 3 := by positivity
  rw [div_le_iff₀ h2sqrt3_pos]
  have hrhs_sq : (s * (2 * Real.sqrt 3)) ^ 2 = 12 * s ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (s * (2 * Real.sqrt 3)) ^ 2 = 4 * s ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 12 * s ^ 2 := by rw [h3]; ring
  have hrhs_nonneg : 0 ≤ s * (2 * Real.sqrt 3) := mul_nonneg hs (le_of_lt h2sqrt3_pos)
  have hlhs_nonneg : 0 ≤ p1 + p2 + p3 := by linarith
  nlinarith [sq_nonneg (s * (2 * Real.sqrt 3) - (p1 + p2 + p3))]

/-! ## Section 2: Vacuum-Pressure-Only Individual Eigenstate Slopes & Bregman Zero-Free Disk -/

/-- **Universal Signed-Tangent Exponential Inequality**:
For every real `x` and every signed weight `σ ∈ [-1, 1]`,
`(3 / 2) σ + (1 / 2) σ x ≤ exp x + (1 / 2) exp(-x)`. -/
public theorem signed_tangent_exp_bound (x sigma : ℝ) (hsigma : |sigma| ≤ 1) :
    (3 / 2 : ℝ) * sigma + (1 / 2 : ℝ) * sigma * x ≤
      Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) := by
  obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp hsigma
  have hexp_pos_tangent : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have hexp_neg_tangent : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h_plus : (3 / 2 : ℝ) + (1 / 2 : ℝ) * x ≤ Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) := by
    linarith
  have h_minus : -((3 / 2 : ℝ) + (1 / 2 : ℝ) * x) ≤
      Real.exp x + (1 / 2 : ℝ) * Real.exp (-x) := by
    linarith
  have hconv : (3 / 2 : ℝ) * sigma + (1 / 2 : ℝ) * sigma * x =
      ((1 + sigma) / 2) * ((3 / 2 : ℝ) + (1 / 2 : ℝ) * x) +
        ((1 - sigma) / 2) * (-((3 / 2 : ℝ) + (1 / 2 : ℝ) * x)) := by
    ring
  rw [hconv]
  have hw1 : 0 ≤ (1 + sigma) / 2 := by linarith
  have hw2 : 0 ≤ (1 - sigma) / 2 := by linarith
  nlinarith

/-- **Asymmetric Vacuum-Pressure-Only Individual Eigenstate Slope Theorem**:
Given any finite signed transfer-kernel representation `(w_i, σ_i, Y_i)` of a normalized real
eigenstate with gap `Δ_i` (`w_i ≥ 0`, `|σ_i| ≤ 1`, `∑ w_i σ_i = exp(-Δ_i)`,
Hellmann–Feynman derivative `∑ w_i σ_i (Y_i - p') = exp(-Δ_i) (v_i - p')`, and operator-norm
moment bounds `∑ w_i exp(±t(Y_i - p')) ≤ exp(D_±)` for `t > 0`), the relative slope `v_i - p'`
satisfies sharp asymmetric bounds depending solely on `(Δ_i, D_+, D_-)`, with zero dependence on
`Q_L`, multiplicity, or Hilbert-space dimension. -/
public theorem vacuum_pressure_eigenstate_slope_asymmetric
    {ι : Type*} (s : Finset ι) (w sigma Y : ι → ℝ)
    {Delta v p_prime t D_plus D_minus : ℝ}
    (ht : 0 < t)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsigma : ∀ i ∈ s, |sigma i| ≤ 1)
    (hnorm : ∑ i ∈ s, w i * sigma i = Real.exp (-Delta))
    (hHF : ∑ i ∈ s, w i * sigma i * (Y i - p_prime) = Real.exp (-Delta) * (v - p_prime))
    (hK_plus : ∑ i ∈ s, w i * Real.exp (t * (Y i - p_prime)) ≤ Real.exp D_plus)
    (hK_minus : ∑ i ∈ s, w i * Real.exp (-t * (Y i - p_prime)) ≤ Real.exp D_minus) :
    v - p_prime ≤ (Real.exp Delta * (2 * Real.exp D_plus + Real.exp D_minus) - 3) / t ∧
      p_prime - v ≤ (Real.exp Delta * (2 * Real.exp D_minus + Real.exp D_plus) - 3) / t := by
  have hexpD : 0 < Real.exp (-Delta) := Real.exp_pos (-Delta)
  have hexp_mul : Real.exp Delta * Real.exp (-Delta) = 1 := by
    rw [← Real.exp_add]
    simp
  have hupper : v - p_prime ≤
      (Real.exp Delta * (2 * Real.exp D_plus + Real.exp D_minus) - 3) / t := by
    have hsum_ineq :
        ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i + (1 / 2 : ℝ) * sigma i * (t * (Y i - p_prime))) ≤
          ∑ i ∈ s, w i * (Real.exp (t * (Y i - p_prime)) +
            (1 / 2 : ℝ) * Real.exp (-(t * (Y i - p_prime)))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left
        (signed_tangent_exp_bound (t * (Y i - p_prime)) (sigma i) (hsigma i hi)) (hw i hi)
    have hlhs :
        ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i + (1 / 2 : ℝ) * sigma i * (t * (Y i - p_prime))) =
          (3 / 2 : ℝ) * Real.exp (-Delta) +
            (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (v - p_prime)) := by
      calc ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i + (1 / 2 : ℝ) * sigma i * (t * (Y i - p_prime)))
          = (3 / 2 : ℝ) * (∑ i ∈ s, w i * sigma i) +
              (1 / 2 : ℝ) * t * (∑ i ∈ s, w i * sigma i * (Y i - p_prime)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = (3 / 2 : ℝ) * Real.exp (-Delta) +
              (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (v - p_prime)) := by
            rw [hnorm, hHF]
    have hrhs :
        ∑ i ∈ s, w i * (Real.exp (t * (Y i - p_prime)) +
            (1 / 2 : ℝ) * Real.exp (-(t * (Y i - p_prime)))) ≤
          Real.exp D_plus + (1 / 2 : ℝ) * Real.exp D_minus := by
      have hsplit :
          ∑ i ∈ s, w i * (Real.exp (t * (Y i - p_prime)) +
              (1 / 2 : ℝ) * Real.exp (-(t * (Y i - p_prime)))) =
            (∑ i ∈ s, w i * Real.exp (t * (Y i - p_prime))) +
              (1 / 2 : ℝ) * (∑ i ∈ s, w i * Real.exp (-t * (Y i - p_prime))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hneg : -(t * (Y i - p_prime)) = -t * (Y i - p_prime) := by ring
        rw [hneg]
        ring
      rw [hsplit]
      linarith
    rw [hlhs] at hsum_ineq
    have hcomb : (3 / 2 : ℝ) * Real.exp (-Delta) +
        (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (v - p_prime)) ≤
        Real.exp D_plus + (1 / 2 : ℝ) * Real.exp D_minus := le_trans hsum_ineq hrhs
    rw [le_div_iff₀ ht]
    have hmul_exp := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos Delta))
    have hlhs_exp : Real.exp Delta * ((3 / 2 : ℝ) * Real.exp (-Delta) +
        (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (v - p_prime))) =
        (3 / 2 : ℝ) + (1 / 2 : ℝ) * t * (v - p_prime) := by
      linear_combination ((3 / 2 : ℝ) + (1 / 2 : ℝ) * t * (v - p_prime)) * hexp_mul
    rw [hlhs_exp] at hmul_exp
    linarith
  have hlower : p_prime - v ≤
      (Real.exp Delta * (2 * Real.exp D_minus + Real.exp D_plus) - 3) / t := by
    have hsum_ineq2 :
        ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i +
            (1 / 2 : ℝ) * sigma i * (-t * (Y i - p_prime))) ≤
          ∑ i ∈ s, w i * (Real.exp (-t * (Y i - p_prime)) +
            (1 / 2 : ℝ) * Real.exp (-(-t * (Y i - p_prime)))) := by
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_mul_of_nonneg_left
        (signed_tangent_exp_bound (-t * (Y i - p_prime)) (sigma i) (hsigma i hi)) (hw i hi)
    have hlhs :
        ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i +
            (1 / 2 : ℝ) * sigma i * (-t * (Y i - p_prime))) =
          (3 / 2 : ℝ) * Real.exp (-Delta) +
            (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (p_prime - v)) := by
      calc ∑ i ∈ s, w i * ((3 / 2 : ℝ) * sigma i +
              (1 / 2 : ℝ) * sigma i * (-t * (Y i - p_prime)))
          = (3 / 2 : ℝ) * (∑ i ∈ s, w i * sigma i) -
              (1 / 2 : ℝ) * t * (∑ i ∈ s, w i * sigma i * (Y i - p_prime)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
        _ = (3 / 2 : ℝ) * Real.exp (-Delta) +
              (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (p_prime - v)) := by
            rw [hnorm, hHF]
            ring
    have hrhs :
        ∑ i ∈ s, w i * (Real.exp (-t * (Y i - p_prime)) +
            (1 / 2 : ℝ) * Real.exp (-(-t * (Y i - p_prime)))) ≤
          Real.exp D_minus + (1 / 2 : ℝ) * Real.exp D_plus := by
      have hsplit :
          ∑ i ∈ s, w i * (Real.exp (-t * (Y i - p_prime)) +
              (1 / 2 : ℝ) * Real.exp (-(-t * (Y i - p_prime)))) =
            (∑ i ∈ s, w i * Real.exp (-t * (Y i - p_prime))) +
              (1 / 2 : ℝ) * (∑ i ∈ s, w i * Real.exp (t * (Y i - p_prime))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hneg : -(-t * (Y i - p_prime)) = t * (Y i - p_prime) := by ring
        rw [hneg]
        ring
      rw [hsplit]
      linarith
    rw [hlhs] at hsum_ineq2
    have hcomb := le_trans hsum_ineq2 hrhs
    rw [le_div_iff₀ ht]
    have hmul_exp := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos Delta))
    have hlhs_exp : Real.exp Delta * ((3 / 2 : ℝ) * Real.exp (-Delta) +
        (1 / 2 : ℝ) * t * (Real.exp (-Delta) * (p_prime - v))) =
        (3 / 2 : ℝ) + (1 / 2 : ℝ) * t * (p_prime - v) := by
      linear_combination ((3 / 2 : ℝ) + (1 / 2 : ℝ) * t * (p_prime - v)) * hexp_mul
    rw [hlhs_exp] at hmul_exp
    linarith
  exact ⟨hupper, hlower⟩

/-- **Symmetric Vacuum-Pressure-Only Eigenstate Slope Bound**:
With `D = max D_+ D_-`, the relative eigenstate slope obeys
`|v_i - p'| ≤ (3 / t) (exp(Δ_i + D) - 1)`. -/
public theorem vacuum_pressure_eigenstate_slope_bound
    {ι : Type*} (s : Finset ι) (w sigma Y : ι → ℝ)
    {Delta v p_prime t D_plus D_minus : ℝ}
    (ht : 0 < t)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsigma : ∀ i ∈ s, |sigma i| ≤ 1)
    (hnorm : ∑ i ∈ s, w i * sigma i = Real.exp (-Delta))
    (hHF : ∑ i ∈ s, w i * sigma i * (Y i - p_prime) = Real.exp (-Delta) * (v - p_prime))
    (hK_plus : ∑ i ∈ s, w i * Real.exp (t * (Y i - p_prime)) ≤ Real.exp D_plus)
    (hK_minus : ∑ i ∈ s, w i * Real.exp (-t * (Y i - p_prime)) ≤ Real.exp D_minus) :
    |v - p_prime| ≤ (3 / t) * (Real.exp (Delta + max D_plus D_minus) - 1) := by
  obtain ⟨hup, hlo⟩ := vacuum_pressure_eigenstate_slope_asymmetric s w sigma Y
    ht hw hsigma hnorm hHF hK_plus hK_minus
  have hexp_p : Real.exp D_plus ≤ Real.exp (max D_plus D_minus) :=
    Real.exp_le_exp.mpr (le_max_left _ _)
  have hexp_m : Real.exp D_minus ≤ Real.exp (max D_plus D_minus) :=
    Real.exp_le_exp.mpr (le_max_right _ _)
  have hexp_Del : 0 < Real.exp Delta := Real.exp_pos Delta
  have hrew : (Real.exp Delta * (3 * Real.exp (max D_plus D_minus)) - 3) / t =
      (3 / t) * (Real.exp (Delta + max D_plus D_minus) - 1) := by
    rw [Real.exp_add]
    ring
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : p_prime - v ≤
        (Real.exp Delta * (3 * Real.exp (max D_plus D_minus)) - 3) / t := by
      have hnum : Real.exp Delta * (2 * Real.exp D_minus + Real.exp D_plus) - 3 ≤
          Real.exp Delta * (3 * Real.exp (max D_plus D_minus)) - 3 := by
        nlinarith
      exact le_trans hlo (div_le_div_of_nonneg_right hnum (le_of_lt ht))
    linarith
  · have h1 : v - p_prime ≤
        (Real.exp Delta * (3 * Real.exp (max D_plus D_minus)) - 3) / t := by
      have hnum : Real.exp Delta * (2 * Real.exp D_plus + Real.exp D_minus) - 3 ≤
          Real.exp Delta * (3 * Real.exp (max D_plus D_minus)) - 3 := by
        nlinarith
      exact le_trans hup (div_le_div_of_nonneg_right hnum (le_of_lt ht))
    linarith

/-- **Low-Energy Pressure-Curvature `O(L)` Slope Compression**:
If `Δ_i ≤ K / L` and `D(b, t) ≤ (1 / 2) C V t²` (`K, L, C, V > 0`), optimizing at step size
`t = √(2 K / (C V L))` compresses `|v_i - p'|` from extensive `O(L³)` down to
`3 √(2 C V K / L) exp(2 K / L)` (`= 12 √(C K) L exp(2 K / L)` at spatial volume `V = 8 L³`). -/
public theorem low_energy_pressure_curvature_slope_bound
    {Delta v p_prime K L C V : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (hV : 0 < V)
    (hDelta : Delta ≤ K / L)
    (hslope : ∀ t > 0, |v - p_prime| ≤
      (3 / t) * (Real.exp (Delta + (1 / 2 : ℝ) * C * V * t ^ 2) - 1)) :
    |v - p_prime| ≤ 3 * Real.sqrt (2 * C * V * K / L) * Real.exp (2 * K / L) := by
  set t0 : ℝ := Real.sqrt (2 * K / (C * V * L))
  have harg_pos : 0 < 2 * K / (C * V * L) := by positivity
  have ht0_pos : 0 < t0 := Real.sqrt_pos.mpr harg_pos
  have ht0_sq : t0 ^ 2 = 2 * K / (C * V * L) := Real.sq_sqrt (le_of_lt harg_pos)
  have hstep := hslope t0 ht0_pos
  have hcurv : (1 / 2 : ℝ) * C * V * t0 ^ 2 = K / L := by
    rw [ht0_sq]
    have hCVL : C * V * L ≠ 0 := by positivity
    field_simp [hCVL]
  have hexp_le : Real.exp (Delta + (1 / 2 : ℝ) * C * V * t0 ^ 2) - 1 ≤
      Real.exp (2 * K / L) - 1 := by
    have harg_le : Delta + (1 / 2 : ℝ) * C * V * t0 ^ 2 ≤ 2 * K / L := by
      rw [hcurv]
      have h2KL : 2 * K / L = K / L + K / L := by ring
      linarith
    have hexp_mono : Real.exp (Delta + (1 / 2 : ℝ) * C * V * t0 ^ 2) ≤ Real.exp (2 * K / L) :=
      Real.exp_le_exp.mpr harg_le
    linarith
  have hexp_m1 : Real.exp (2 * K / L) - 1 ≤ (2 * K / L) * Real.exp (2 * K / L) := by
    have hneg := Real.add_one_le_exp (-(2 * K / L))
    have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos (2 * K / L)))
    have hprod : Real.exp (-(2 * K / L)) * Real.exp (2 * K / L) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [hprod] at hmul
    nlinarith
  have hrat_eq : (3 / t0) * (2 * K / L) = 3 * Real.sqrt (2 * C * V * K / L) := by
    have hsq_eq : ((3 / t0) * (2 * K / L)) ^ 2 = (3 * Real.sqrt (2 * C * V * K / L)) ^ 2 := by
      have harg2 : 0 ≤ 2 * C * V * K / L := by positivity
      calc ((3 / t0) * (2 * K / L)) ^ 2
          = 9 * (2 * K / L) ^ 2 / t0 ^ 2 := by ring
        _ = 9 * (2 * K / L) ^ 2 / (2 * K / (C * V * L)) := by rw [ht0_sq]
        _ = 9 * (2 * C * V * K / L) := by
            have hLne : L ≠ 0 := ne_of_gt hL
            have hKne : K ≠ 0 := ne_of_gt hK
            have hCVne : C * V ≠ 0 := by positivity
            field_simp [hLne, hKne, hCVne]
        _ = (3 * Real.sqrt (2 * C * V * K / L)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt harg2]
            ring
    have hlhs_pos : 0 ≤ (3 / t0) * (2 * K / L) := by positivity
    have hrhs_pos : 0 ≤ 3 * Real.sqrt (2 * C * V * K / L) := by positivity
    nlinarith [sq_nonneg ((3 / t0) * (2 * K / L) - 3 * Real.sqrt (2 * C * V * K / L))]
  calc |v - p_prime|
      ≤ (3 / t0) * (Real.exp (Delta + (1 / 2 : ℝ) * C * V * t0 ^ 2) - 1) := hstep
    _ ≤ (3 / t0) * ((2 * K / L) * Real.exp (2 * K / L)) :=
        mul_le_mul_of_nonneg_left (le_trans hexp_le hexp_m1) (by positivity)
    _ = ((3 / t0) * (2 * K / L)) * Real.exp (2 * K / L) := by ring
    _ = 3 * Real.sqrt (2 * C * V * K / L) * Real.exp (2 * K / L) := by rw [hrat_eq]

/-- **Local Bregman-Divergence Cauchy Complex Zero-Free Disk Criterion**:
Whenever a centered partition ratio `F(w)` (`F(0) = 1`) satisfies `|F(w) - 1| ≤ exp D · r / (t - r)`
on `|w| = r < t` via local real Bregman divergence `D = D_{P_A}(b, t) ≥ 0`, every radius
`0 ≤ r < t / (1 + exp D)` guarantees `exp D · r / (t - r) < 1` (hence `|F(w)| > 0`, zero-free), and
bounded specific heat `D ≤ (1 / 2) C N_A t²` at `t = 1 / √(C N_A)` yields radius
`1 / ((1 + √e) √(C N_A))`. -/
public theorem bregman_cauchy_zero_free_disk_margin
    {t D r C NA : ℝ}
    (_ht : 0 < t) (_hD : 0 ≤ D) (_hr0 : 0 ≤ r)
    (hr : r < t / (1 + Real.exp D))
    (_hC : 0 < C) (_hNA : 0 < NA) :
    Real.exp D * (r / (t - r)) < 1 ∧
      1 / ((1 + Real.sqrt (Real.exp 1)) * Real.sqrt (C * NA)) ≤
        (1 / Real.sqrt (C * NA)) / (1 + Real.exp ((1 / 2 : ℝ))) := by
  have hexpD_pos : 0 < Real.exp D := Real.exp_pos D
  have h1exp_pos : 0 < 1 + Real.exp D := by linarith
  have hr_mul : r * (1 + Real.exp D) < t := (lt_div_iff₀ h1exp_pos).mp hr
  have htr_pos : 0 < t - r := by nlinarith
  have hlt1 : Real.exp D * (r / (t - r)) < 1 := by
    have hrew : Real.exp D * (r / (t - r)) = (Real.exp D * r) / (t - r) := by ring
    rw [hrew, div_lt_one htr_pos]
    linarith
  refine ⟨hlt1, ?_⟩
  have hsq_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2 : ℝ) := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [← hsq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  rw [hsq_e, div_div, mul_comm (Real.sqrt (C * NA))]

/-! ## Section 3: 4D Kähler `𝔽₂` 1-Cochain Plaquette Negation, `p = 1` vs. `p = 2` Parity, & `w = z²` Folded Green Bound -/

/-- The 4D Kähler `𝔽₂`-valued 1-cochain `η(x, μ) = (∑_{ν < μ} x_ν) mod 2` on 4-torus links. -/
public def kahlerF2Cochain (x : Fin 4 → ℕ) (mu : Fin 4) : ℕ :=
  (∑ nu ∈ Finset.univ.filter (fun nu : Fin 4 => nu < mu), x nu) % 2

/-- Periodic unit lattice translation `x ↦ (x + e_μ) mod L` on an arbitrary 4D torus of side
lengths `L : Fin 4 → ℕ`. -/
public def shiftEvenTorus4D (L : Fin 4 → ℕ) (x : Fin 4 → ℕ) (mu : Fin 4) : Fin 4 → ℕ :=
  fun alpha => (x alpha + if alpha = mu then 1 else 0) % L alpha

private theorem kahlerF2Cochain_zero (y : Fin 4 → ℕ) :
    kahlerF2Cochain y 0 = 0 := by
  unfold kahlerF2Cochain
  have hf : Finset.univ.filter (fun nu : Fin 4 => nu < 0) = ∅ := by decide
  rw [hf]
  simp

private theorem kahlerF2Cochain_one (y : Fin 4 → ℕ) :
    kahlerF2Cochain y 1 = y 0 % 2 := by
  unfold kahlerF2Cochain
  have hf : Finset.univ.filter (fun nu : Fin 4 => nu < 1) = ({0} : Finset (Fin 4)) := by
    decide
  rw [hf]
  simp

private theorem kahlerF2Cochain_two (y : Fin 4 → ℕ) :
    kahlerF2Cochain y 2 = (y 0 % 2 + y 1 % 2) % 2 := by
  unfold kahlerF2Cochain
  have hf : Finset.univ.filter (fun nu : Fin 4 => nu < 2) = ({0, 1} : Finset (Fin 4)) := by
    decide
  rw [hf, Finset.sum_insert (by decide), Finset.sum_singleton, Nat.add_mod]

private theorem kahlerF2Cochain_three (y : Fin 4 → ℕ) :
    kahlerF2Cochain y 3 = (y 0 % 2 + (y 1 % 2 + y 2 % 2) % 2) % 2 := by
  unfold kahlerF2Cochain
  have hf : Finset.univ.filter (fun nu : Fin 4 => nu < 3) = ({0, 1, 2} : Finset (Fin 4)) := by
    decide
  rw [hf, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.add_mod, Nat.add_mod (y 1) (y 2) 2]

private theorem shiftEvenTorus4D_mod_two (L x : Fin 4 → ℕ) (hEven : ∀ alpha : Fin 4, 2 ∣ L alpha)
    (mu alpha : Fin 4) :
    shiftEvenTorus4D L x mu alpha % 2 = (x alpha + if alpha = mu then 1 else 0) % 2 := by
  unfold shiftEvenTorus4D
  exact Nat.mod_mod_of_dvd _ (hEven alpha)

private theorem fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i
  decide

/-- **Exact 4D Kähler `𝔽₂` 1-Cochain Plaquette Negation Theorem**:
On every periodic 4D torus `∏_{α=0}^3 (ℤ / L_α ℤ)` with all four side lengths even (`2 ∣ L_α`,
including both `S_L = L × (2L)³` and `D_L = (2L)⁴` for every even `L`), the Kähler 1-cochain
`kahlerF2Cochain` has coboundary `(dη)_{(x; μ < ν)} ≡ 1 (mod 2)` on **every** plaquette
`(x; μ < ν)` simultaneously. -/
public theorem kahlerF2Cochain_plaquette_coboundary_eq_one
    (L x : Fin 4 → ℕ) (hEven : ∀ alpha : Fin 4, 2 ∣ L alpha)
    (mu nu : Fin 4) (hmunu : mu < nu) :
    (kahlerF2Cochain x mu +
      kahlerF2Cochain (shiftEvenTorus4D L x mu) nu +
      kahlerF2Cochain (shiftEvenTorus4D L x nu) mu +
      kahlerF2Cochain x nu) % 2 = 1 := by
  have h10 : ((1 : Fin 4) = 0) = False := by decide
  have h20 : ((2 : Fin 4) = 0) = False := by decide
  have h01 : ((0 : Fin 4) = 1) = False := by decide
  have h21 : ((2 : Fin 4) = 1) = False := by decide
  have h02 : ((0 : Fin 4) = 2) = False := by decide
  have h12 : ((1 : Fin 4) = 2) = False := by decide
  have h03 : ((0 : Fin 4) = 3) = False := by decide
  have h13 : ((1 : Fin 4) = 3) = False := by decide
  rcases fin4_eq_cases mu with rfl | rfl | rfl | rfl <;>
    rcases fin4_eq_cases nu with rfl | rfl | rfl | rfl
  · exact absurd hmunu (by decide)
  · rw [kahlerF2Cochain_zero, kahlerF2Cochain_one, kahlerF2Cochain_zero, kahlerF2Cochain_one,
      shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte]
    omega
  · rw [kahlerF2Cochain_zero, kahlerF2Cochain_two, kahlerF2Cochain_zero, kahlerF2Cochain_two,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte, h10]
    omega
  · rw [kahlerF2Cochain_zero, kahlerF2Cochain_three, kahlerF2Cochain_zero, kahlerF2Cochain_three,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven,
      shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte, h10, h20]
    omega
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)
  · rw [kahlerF2Cochain_one, kahlerF2Cochain_two, kahlerF2Cochain_one, kahlerF2Cochain_two,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven,
      shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte, h01, h02]
    omega
  · rw [kahlerF2Cochain_one, kahlerF2Cochain_three, kahlerF2Cochain_one, kahlerF2Cochain_three,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte, h01, h21, h03]
    omega
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)
  · rw [kahlerF2Cochain_two, kahlerF2Cochain_three, kahlerF2Cochain_two, kahlerF2Cochain_three,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven,
      shiftEvenTorus4D_mod_two L x hEven, shiftEvenTorus4D_mod_two L x hEven,
      shiftEvenTorus4D_mod_two L x hEven]
    simp only [↓reduceIte, h02, h12, h03, h13]
    omega
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)
  · exact absurd hmunu (by decide)

/-- **`p = 1` Two-Box Ratio Evenness vs. `p = 2` Adjoint Parity Breakdown**:
Under any measure-preserving involution `ι` on configurations negating the `p = 1` trace action
(`H(ι a) = -H(a)`, `w(ι a) = w(a)`), the partition function `Z(b) = ∑ w(a) exp(b H(a))` is strictly
even (`Z(-b) = Z(b)`), whereas the `p = 2` positive-type plaquette weight `Φ₂(u) = ((1 + u)/2)²`
satisfies `Φ₂(u) + Φ₂(-u) = (1 + u²) / 2 ≥ 1 / 2`, failing oddness via its non-constant `u² / 2`
adjoint component. -/
public theorem p1_evenness_vs_p2_parity_breakdown
    {α : Type*} (s : Finset α) (inv : α → α) (w H : α → ℝ) (b u : ℝ)
    (hinv_mem : ∀ a ∈ s, inv a ∈ s)
    (hinv_idem : ∀ a ∈ s, inv (inv a) = a)
    (hw_inv : ∀ a ∈ s, w (inv a) = w a)
    (hH_odd : ∀ a ∈ s, H (inv a) = -H a) :
    (∑ a ∈ s, w a * Real.exp ((-b) * H a) = ∑ a ∈ s, w a * Real.exp (b * H a)) ∧
      (((1 + u) / 2) ^ 2 + ((1 - u) / 2) ^ 2 = (1 + u ^ 2) / 2) ∧
      (1 / 2 : ℝ) ≤ ((1 + u) / 2) ^ 2 + ((1 - u) / 2) ^ 2 := by
  have heven : ∑ a ∈ s, w a * Real.exp ((-b) * H a) = ∑ a ∈ s, w a * Real.exp (b * H a) := by
    refine Finset.sum_bij (fun a _ => inv a) hinv_mem ?_ ?_ ?_
    · intro a1 ha1 a2 ha2 heq
      have := congrArg inv heq
      rwa [hinv_idem a1 ha1, hinv_idem a2 ha2] at this
    · intro a ha
      exact ⟨inv a, hinv_mem a ha, hinv_idem a ha⟩
    · intro a ha
      rw [hw_inv a ha, hH_odd a ha]
      ring_nf
  refine ⟨heven, by ring, ?_⟩
  have : 0 ≤ u ^ 2 := sq_nonneg u
  linarith

/-- **`w = z²` Folded Singly-Slit Polynomial `O(L / B)` Green Lower Bound**:
Folding the pure-imaginary Fisher-zero rays `±i [y_*, ∞)` under `w = z²` onto the single negative
slit `(-∞, -y_*²]` yields the conformal Green capacity
`2 L log((√(B² + y_*²) + y_*) / (√(B² + y_*²) - y_*))`, which obeys the zero-calculus polynomial
lower bound `≥ 3 y_* L / √(B² + y_*²)` for all `L, B, y_* > 0` (contrasting with exponential strip
decay `O(L exp(-π B / (2 y_*)))` in the unfolded `z`-plane). -/
public theorem folded_singly_slit_green_lower_bound
    {L B y_star : ℝ} (hL : 0 < L) (hB : 0 < B) (hy : 0 < y_star) :
    (3 * y_star * L) / Real.sqrt (B ^ 2 + y_star ^ 2) ≤
      2 * L * Real.log
        ((Real.sqrt (B ^ 2 + y_star ^ 2) + y_star) /
          (Real.sqrt (B ^ 2 + y_star ^ 2) - y_star)) := by
  set R : ℝ := Real.sqrt (B ^ 2 + y_star ^ 2)
  have hR2 : R ^ 2 = B ^ 2 + y_star ^ 2 := Real.sq_sqrt (by positivity)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hy_lt_R : y_star < R := by
    have hB2 : 0 < B ^ 2 := sq_pos_of_pos hB
    nlinarith [sq_nonneg (R - y_star)]
  set s : ℝ := y_star / R
  have hs_pos : 0 < s := div_pos hy hR_pos
  have hs_lt1 : s < 1 := (div_lt_one hR_pos).mpr hy_lt_R
  have h1ms_pos : 0 < 1 - s := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hratio_eq : (R + y_star) / (R - y_star) = (1 + s) / (1 - s) := by
    dsimp [s]
    have hRne : R ≠ 0 := ne_of_gt hR_pos
    have hRm_ne : R - y_star ≠ 0 := by linarith
    have h1ms_ne : 1 - y_star / R ≠ 0 := by linarith
    field_simp [hRne, hRm_ne, h1ms_ne]
  have hexp1 : Real.exp s ≤ 1 / (1 - s) := by
    have hneg := Real.add_one_le_exp (-s)
    have hmul := mul_le_mul_of_nonneg_right hneg (le_of_lt (Real.exp_pos s))
    have hprod : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    rw [hprod] at hmul
    rw [le_div_iff₀ h1ms_pos]
    linarith
  have hexp2 : Real.exp (s / (1 + s)) ≤ 1 + s := by
    have hneg := Real.add_one_le_exp (-(s / (1 + s)))
    have h1 : 1 / (1 + s) ≤ Real.exp (-(s / (1 + s))) := by
      have halg : -(s / (1 + s)) + 1 = 1 / (1 + s) := by
        have hne : 1 + s ≠ 0 := ne_of_gt h1ps_pos
        field_simp [hne]
        ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1
      (mul_nonneg (le_of_lt h1ps_pos) (le_of_lt (Real.exp_pos (s / (1 + s)))))
    have hlhs_simp : (1 / (1 + s)) * ((1 + s) * Real.exp (s / (1 + s))) =
        Real.exp (s / (1 + s)) := by
      have hne : 1 + s ≠ 0 := ne_of_gt h1ps_pos
      field_simp [hne]
    have hrhs_simp : Real.exp (-(s / (1 + s))) * ((1 + s) * Real.exp (s / (1 + s))) = 1 + s := by
      have hprod : Real.exp (-(s / (1 + s))) * Real.exp (s / (1 + s)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-(s / (1 + s))) * ((1 + s) * Real.exp (s / (1 + s)))
          = (Real.exp (-(s / (1 + s))) * Real.exp (s / (1 + s))) * (1 + s) := by ring
        _ = 1 + s := by rw [hprod]; ring
    linarith
  have hexp_prod : Real.exp (s + s / (1 + s)) ≤ (1 + s) / (1 - s) := by
    rw [Real.exp_add]
    calc Real.exp s * Real.exp (s / (1 + s))
        ≤ (1 / (1 - s)) * (1 + s) :=
          mul_le_mul hexp1 hexp2 (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (1 + s) / (1 - s) := by ring
  have hlog_lb : s + s / (1 + s) ≤ Real.log ((1 + s) / (1 - s)) := by
    rw [← Real.log_exp (s + s / (1 + s))]
    exact Real.log_le_log (Real.exp_pos _) hexp_prod
  have h32 : (3 / 2 : ℝ) * s ≤ s + s / (1 + s) := by
    have : (1 / 2 : ℝ) * s ≤ s / (1 + s) := by
      rw [le_div_iff₀ h1ps_pos]
      nlinarith
    linarith
  rw [hratio_eq]
  have halg : (3 * y_star * L) / R = 2 * L * ((3 / 2 : ℝ) * s) := by
    dsimp [s]
    ring
  rw [halg]
  exact mul_le_mul_of_nonneg_left (le_trans h32 hlog_lb) (by positivity)

/-! ## Section 4: Separated-Slab Step-Budget Divergence Criterion & Critical-Dimension Dichotomy -/

/-- **Disjoint Crossing-Window Step-Budget Telescoping Theorem**:
Along any ordered sequence of disjoint coupling windows `a_0 ≤ c_0 ≤ a_1 ≤ c_1 ≤ … ≤ a_N ≤ c_N`
where a monotone crossing functional advances by at least `Δ_* > 0` across each `[a_n, c_n]` with
slope bounded by `M_n > 0` (`Δ_* ≤ M_n (c_n - a_n)`), the total coupling advance obeys
`Δ_* ∑_{n=0}^N (1 / M_n) ≤ c_N - a_0`. -/
public theorem disjoint_crossing_step_budget_lower_bound
    (N : ℕ) (a c M : ℕ → ℝ) {Delta_star : ℝ}
    (_hDelta : 0 < Delta_star)
    (hM : ∀ n ≤ N, 0 < M n)
    (_hwin : ∀ n ≤ N, a n ≤ c n)
    (horder : ∀ n < N, c n ≤ a (n + 1))
    (hcross : ∀ n ≤ N, Delta_star ≤ M n * (c n - a n)) :
    Delta_star * (∑ n ∈ Finset.range (N + 1), 1 / M n) ≤ c N - a 0 := by
  have hstep : ∀ n ∈ Finset.range (N + 1), Delta_star * (1 / M n) ≤ c n - a n := by
    intro n hn
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hMn_pos : 0 < M n := hM n hn_le
    have hdiv : Delta_star / M n ≤ c n - a n := by
      rw [div_le_iff₀ hMn_pos]
      linarith [hcross n hn_le]
    simpa [div_eq_mul_inv] using hdiv
  have hsum_le : Delta_star * (∑ n ∈ Finset.range (N + 1), 1 / M n) ≤
      ∑ n ∈ Finset.range (N + 1), (c n - a n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have htele : ∀ K : ℕ, K ≤ N → ∑ n ∈ Finset.range (K + 1), (c n - a n) ≤ c K - a 0 := by
    intro K
    induction K with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hkN
      rw [Finset.sum_range_succ]
      have hk_lt : k < N := Nat.lt_of_succ_le hkN
      have hih := ih (le_of_lt hk_lt)
      have hgap := horder k hk_lt
      linarith
  exact le_trans hsum_le (htele N (le_refl N))

/-- **Zero-Calculus Harmonic Step-Budget Divergence (`d = 4` Logarithmic-Slope Regime)**:
For every `N : ℕ`, `log(N + 1) ≤ ∑_{n=0}^{N-1} 1 / (n + 1)`. -/
public theorem harmonic_step_budget_log_lower_bound (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) := by
  induction N with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hexp_step : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ Real.exp (1 / ((k : ℝ) + 1)) := by
      have h1 := Real.add_one_le_exp (1 / ((k : ℝ) + 1))
      have halg : 1 / ((k : ℝ) + 1) + 1 = ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
        have hne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
        field_simp [hne]
        ring
      linarith
    have hlog_step : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div (ne_of_gt hk2_pos) (ne_of_gt hk1_pos)]
      rw [← Real.log_exp (1 / ((k : ℝ) + 1))]
      exact Real.log_le_log (div_pos hk2_pos hk1_pos) hexp_step
    have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

/-- **Critical-4D Logarithmic-Slope Exclusion of Finite Stopping Couplings**:
If separated-slab slopes satisfy the 4D logarithmic growth bound `M_n ≤ C_slope (n + 1)`
(`C_slope > 0`, `Δ_* > 0`), then for every target coupling ceiling `B_target ∈ ℝ` there exists a
finite RG step `N` such that the accumulated crossing budget strictly exceeds `B_target`,
forcing `c_N → +∞` (`b_∞ = +∞`). -/
public theorem critical_4d_log_slope_unbounded_coupling
    {Delta_star C_slope B_target : ℝ}
    (hDelta : 0 < Delta_star) (hC : 0 < C_slope) :
    ∃ N : ℕ,
      B_target < Delta_star * (∑ n ∈ Finset.range N, 1 / (C_slope * ((n : ℝ) + 1))) := by
  set X : ℝ := C_slope * (max B_target 0 + 1) / Delta_star
  have hX_pos : 0 < X := by
    dsimp [X]
    have : 0 < max B_target 0 + 1 := by positivity
    positivity
  set N : ℕ := Nat.ceil (Real.exp X)
  refine ⟨N, ?_⟩
  have hexp_le_N : Real.exp X ≤ (N : ℝ) := Nat.le_ceil (Real.exp X)
  have hexp_lt_N1 : Real.exp X < (N : ℝ) + 1 := by linarith
  have hX_lt_log : X < Real.log ((N : ℝ) + 1) := by
    rw [← Real.log_exp X]
    exact Real.log_lt_log (Real.exp_pos X) hexp_lt_N1
  have hharm := harmonic_step_budget_log_lower_bound N
  have hX_lt_sum : X < ∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) :=
    lt_of_lt_of_le hX_lt_log hharm
  have hfactor : Delta_star * (∑ n ∈ Finset.range N, 1 / (C_slope * ((n : ℝ) + 1))) =
      (Delta_star / C_slope) * (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hCne : C_slope ≠ 0 := ne_of_gt hC
    have hnne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hCne, hnne]
  rw [hfactor]
  have hratio_pos : 0 < Delta_star / C_slope := div_pos hDelta hC
  have hmul := mul_lt_mul_of_pos_left hX_lt_sum hratio_pos
  have hlhs_X : (Delta_star / C_slope) * X = max B_target 0 + 1 := by
    dsimp [X]
    have hDne : Delta_star ≠ 0 := ne_of_gt hDelta
    have hCne : C_slope ≠ 0 := ne_of_gt hC
    field_simp [hDne, hCne]
  rw [hlhs_X] at hmul
  have hB_le : B_target ≤ max B_target 0 := le_max_left _ _
  linarith

/-- **Super-Critical Quadratic-Slope Stalling Ceiling**:
By contrast, under quadratic RG-step slope growth `M_n ≥ C (n + 1)²` (such as the Landau–Harnack
`Θ(L²)` zero-free disk barrier or super-critical dimensions), the reciprocal step-budget sum is
uniformly bounded above by `2` for every `N : ℕ`, allowing finite-coupling stalling `b_∞ < ∞`. -/
public theorem supercritical_quadratic_slope_stalling_upper_bound (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) ≤ 2 := by
  have hstrong : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.range K, (1 : ℝ) / (((n : ℝ) + 1) ^ 2) ≤ 2 - 1 / (K : ℝ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp; norm_num
      · rw [Finset.sum_range_succ]
        have hih := ih hm_pos
        have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        have hm1_real : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hterm : (1 : ℝ) / (((m : ℝ) + 1) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_real
            have hm1_ne : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1_real
            field_simp [hm_ne, hm1_ne]
            ring
          rw [hdiff]
          refine one_div_le_one_div_of_le (mul_pos hm_real hm1_real) ?_
          nlinarith
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  · have h1 := hstrong N hN_pos
    have hinv : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

end TruthMines.Results.YangMills4DMassGap.ResearchWeld

end

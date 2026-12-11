import TruthMines.MertensChebyshevRhAndLehmerBarriers.MertensAndChebyshevToDirichletGrh
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.LSeries.HardyZ

/-!
# Analytic Critical-Line Barriers Against Bounded Mertens Ratios: Simple-Zero Forcing, Inverse-Derivative Lower Bounds, and `hardyZ` Close-Zero Blowup

Proves unconditionally in pure-kernel Lean 4 — directly on Mathlib's `riemannZeta`, `deriv riemannZeta`,
`hardyZ` (`Mathlib.NumberTheory.LSeries.HardyZ`), and `@[wikidata Q205966] RiemannHypothesis` —
the exact analytic obstructions governing any square-root Mertens bound `|M(n)| ≤ A * √n`
(Odlyzko–te Riele 1985; Ingham 1942; Titchmarsh §14.29):

1. **Global Right-Half-Plane Linear Lower Bound on `‖ζ(s)‖` (`mertens_sqrt_implies_rh_and_zeta_lower_bound`)**:
   If `|(mertensSum n : ℝ)| ≤ A * √n` for all `n ≥ 1`, then:
   - `1 ≤ A` (evaluated at `n = 1`),
   - Mathlib's `RiemannHypothesis` holds unconditionally, and
   - for every `s ∈ ℂ` with `1 / 2 < s.re` and `s ≠ 1`, `riemannZeta s ≠ 0`,
     `‖(riemannZeta s)⁻¹‖ ≤ A * ‖s‖ / (s.re - 1 / 2)`, and
     `s.re - 1 / 2 ≤ A * ‖s‖ * ‖riemannZeta s‖`.
2. **Unconditional Exclusion of Multiple Zeros & Sharp Inverse-Derivative Lower Bound
   (`mertens_sqrt_forces_simple_zeros_and_deriv_bound`,
   `unbounded_mertens_ratio_of_multiple_zero`,
   `unbounded_mertens_ratio_of_small_hardyZ_deriv`)**:
   - Under `|M(n)| ≤ A * √n` (`n ≥ 1`), **every** nontrivial zero `ρ` of `riemannZeta` lies on
     `Re ρ = 1 / 2`, is a **simple zero** (`deriv riemannZeta ρ ≠ 0` and
     `analyticOrderAt riemannZeta ρ = 1`), and satisfies the sharp quantitative lower bound
     `1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A` (in particular, the classical Mertens conjecture `A = 1`
     requires `1 ≤ √(1 / 4 + γ ^ 2) * ‖deriv riemannZeta (1 / 2 + γ * I)‖` at every zero `hardyZ γ = 0`).
   - Contrapositively, the existence of even a **single** multiple nontrivial zero of `riemannZeta`,
     or a sequence of `hardyZ` zeros `hardyZ γ_k = 0` with
     `√(1 / 4 + γ_k ^ 2) * ‖deriv riemannZeta (1 / 2 + γ_k * I)‖ → 0`, forces
     `sup_{n ≥ 1} |M(n)| / √n = +∞` (`∀ A : ℝ, ∃ n ≥ 1, A * √n < |M(n)|`).
3. **Close `hardyZ` Zero Pairs (Lehmer Pairs) Force Small `ζ'(ρ)` and Blow Up the Mertens Constant
   (`hardyZ_close_zeros_bound_zeta_deriv`, `hardyZ_close_zeros_mertens_constant_lower_bound`)**:
   - For any pair of distinct critical-line zeros `γ₁ < γ₂` (`hardyZ γ₁ = 0`, `hardyZ γ₂ = 0`), if
     `‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ M₂` on `[γ₁, γ₂]`, second-order vector fencing
     (`image_norm_le_of_norm_deriv_right_le_deriv_boundary`) proves the sharp factor-`1 / 2` bound
     `‖deriv riemannZeta (1 / 2 + γ₁ * I)‖ ≤ (M₂ / 2) * (γ₂ - γ₁)`.
   - Combining this with Theorem 2 yields the explicit close-pair Mertens blowup inequality
     `2 / (√(1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁)) ≤ A`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MertensChebyshevRhAndLehmerBarriers

open scoped Real Topology
open Complex Finset Filter

/-! ## Section 1: Square-root Mertens bound → `RiemannHypothesis` & linear `‖ζ(s)‖` lower bound -/

/-- At `n = 1`, `mertensSum 1 = 1`. -/
theorem mertensSum_one : mertensSum 1 = 1 := by
  simp [mertensSum]

/-- **Square-Root Mertens Bound Implies `1 ≤ A`, `RiemannHypothesis`, and Linear `‖ζ(s)‖` Lower Bound**:
Suppose `|(mertensSum n : ℝ)| ≤ A * √n` for all `n ≥ 1`. Then `1 ≤ A`, `RiemannHypothesis` holds,
and for every `s ∈ ℂ` with `1 / 2 < s.re` and `s ≠ 1`,
`riemannZeta s ≠ 0`, `‖(riemannZeta s)⁻¹‖ ≤ A * ‖s‖ / (s.re - 1 / 2)`, and
`s.re - 1 / 2 ≤ A * ‖s‖ * ‖riemannZeta s‖`. -/
theorem mertens_sqrt_implies_rh_and_zeta_lower_bound
    {A : ℝ} (hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ)) :
    1 ≤ A ∧
    RiemannHypothesis ∧
    (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 →
      riemannZeta s ≠ 0 ∧
      ‖(riemannZeta s)⁻¹‖ ≤ A * ‖s‖ / (s.re - 1 / 2) ∧
      s.re - 1 / 2 ≤ A * ‖s‖ * ‖riemannZeta s‖) := by
  have hA1 : 1 ≤ A := by
    have h1 := hM 1 le_rfl
    rw [mertensSum_one] at h1
    simpa using h1
  have hA0 : 0 ≤ A := le_trans zero_le_one hA1
  have hM_rpow : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * (n : ℝ) ^ (1 / 2 : ℝ) := by
    intro n hn
    rw [← Real.sqrt_eq_rpow]
    exact hM n hn
  have hRH : RiemannHypothesis := by
    refine littlewood_mertens_implies_riemannHypothesis fun ε hε => ⟨A, hA0, fun n hn => ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    calc |(mertensSum n : ℝ)| ≤ A * (n : ℝ) ^ (1 / 2 : ℝ) := hM_rpow n hn
      _ ≤ A * (n : ℝ) ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hA0
  have hhalf :=
    mertens_bound_implies_zeta_zero_free_and_inv_bound
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hA0 hM_rpow
  refine ⟨hA1, hRH, fun s hs hs_ne1 => ?_⟩
  obtain ⟨_, hne0, hinv_le⟩ := hhalf s hs hs_ne1
  refine ⟨hne0, hinv_le, ?_⟩
  have hdiff_pos : 0 < s.re - 1 / 2 := sub_pos.mpr hs
  have hζ_norm_pos : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hne0
  rw [norm_inv] at hinv_le
  have h1 : (‖riemannZeta s‖)⁻¹ * (s.re - 1 / 2) ≤ A * ‖s‖ :=
    (le_div_iff₀ hdiff_pos).mp hinv_le
  have h2 := mul_le_mul_of_nonneg_right h1 hζ_norm_pos.le
  have hlhs :
      ((‖riemannZeta s‖)⁻¹ * (s.re - 1 / 2)) * ‖riemannZeta s‖ = s.re - 1 / 2 := by
    field_simp [hζ_norm_pos.ne']
  rw [hlhs] at h2
  linarith

/-! ## Section 2: Simple-zero forcing and sharp inverse-derivative lower bound -/

/-- Norm of a point `1 / 2 + γ * I` on the critical line equals `√(1 / 4 + γ ^ 2)`. -/
theorem norm_half_add_mul_I (γ : ℝ) :
    ‖(1 / 2 : ℂ) + (γ : ℂ) * Complex.I‖ = Real.sqrt (1 / 4 + γ ^ 2) := by
  have hre : ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I).im = γ := by simp
  rw [Complex.norm_eq_sqrt_sq_add_sq, hre, him]
  congr 1
  ring

/-- **Bounded Mertens Ratio Forces Simple Critical-Line Zeros & Sharp Derivative Lower Bound**:
If `|(mertensSum n : ℝ)| ≤ A * √n` for all `n ≥ 1`, then for **every** nontrivial zero `ρ` of
`riemannZeta` (`riemannZeta ρ = 0`, `¬∃ k : ℕ, ρ = -2 * (k + 1)`, `ρ ≠ 1`):
1. `ρ.re = 1 / 2`,
2. `deriv riemannZeta ρ ≠ 0` and `analyticOrderAt riemannZeta ρ = 1` (all zeros are simple), and
3. `1 ≤ A * ‖ρ‖ * ‖deriv riemannZeta ρ‖` and `1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A`. -/
theorem mertens_sqrt_forces_simple_zeros_and_deriv_bound
    {A : ℝ} (hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ))
    {ρ : ℂ} (hζ0 : riemannZeta ρ = 0)
    (hnot_triv : ¬∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1)) (hρ_ne1 : ρ ≠ 1) :
    ρ.re = 1 / 2 ∧
    deriv riemannZeta ρ ≠ 0 ∧
    analyticOrderAt riemannZeta ρ = 1 ∧
    1 ≤ A * ‖ρ‖ * ‖deriv riemannZeta ρ‖ ∧
    1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A := by
  obtain ⟨hA1, hRH, hzeta_lb⟩ := mertens_sqrt_implies_rh_and_zeta_lower_bound hM
  have hre_half : ρ.re = 1 / 2 := hRH ρ hζ0 (by simpa using hnot_triv) hρ_ne1
  have hρ_ne0 : ρ ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hre_half; norm_num at hre_half
  have hρ_norm_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ_ne0
  have hhasDeriv : HasDerivAt riemannZeta (deriv riemannZeta ρ) ρ :=
    (differentiableAt_riemannZeta hρ_ne1).hasDerivAt
  let uSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 4)
  have hu_pos : ∀ m : ℕ, 0 < uSeq m := by
    intro m; dsimp [uSeq]; positivity
  have hu_lt_quarter : ∀ m : ℕ, uSeq m ≤ 1 / 4 := by
    intro m
    dsimp [uSeq]
    have hm : (4 : ℝ) ≤ (m : ℝ) + 4 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
  have hu_tendsto : Tendsto uSeq atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3) |>.congr fun m => by
      dsimp [uSeq, Function.comp]
      push_cast
      ring_nf
  have huc_tendsto : Tendsto (fun m : ℕ => ((uSeq m : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hu_tendsto).congr fun _ => rfl
  have huc_tendsto_ne : Tendsto (fun m : ℕ => ((uSeq m : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨huc_tendsto, Filter.Eventually.of_forall fun m => ?_⟩
    exact Complex.ofReal_ne_zero.mpr (hu_pos m).ne'
  have hslope_c :
      Tendsto (fun m : ℕ => (((uSeq m : ℝ) : ℂ))⁻¹ * (riemannZeta (ρ + (uSeq m : ℂ)) - riemannZeta ρ))
        atTop (𝓝 (deriv riemannZeta ρ)) :=
    (hhasDeriv.tendsto_slope_zero.comp huc_tendsto_ne).congr fun m => by
      dsimp [Function.comp]
  have hslope_norm :
      Tendsto (fun m : ℕ => ‖riemannZeta (ρ + (uSeq m : ℂ))‖ / uSeq m)
        atTop (𝓝 ‖deriv riemannZeta ρ‖) := by
    have h1 := hslope_c.norm
    refine h1.congr fun m => ?_
    rw [hζ0, sub_zero, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hu_pos m), inv_mul_eq_div]
  have hnorm_ρu :
      Tendsto (fun m : ℕ => ‖ρ + (uSeq m : ℂ)‖) atTop (𝓝 ‖ρ‖) := by
    have hadd : Tendsto (fun m : ℕ => ρ + (uSeq m : ℂ)) atTop (𝓝 (ρ + (0 : ℂ))) :=
      tendsto_const_nhds.add huc_tendsto
    rw [add_zero] at hadd
    exact hadd.norm
  have hrhs_tendsto :
      Tendsto (fun m : ℕ => A * ‖ρ + (uSeq m : ℂ)‖ * (‖riemannZeta (ρ + (uSeq m : ℂ))‖ / uSeq m))
        atTop (𝓝 (A * ‖ρ‖ * ‖deriv riemannZeta ρ‖)) :=
    (tendsto_const_nhds.mul hnorm_ρu).mul hslope_norm
  have hstep_ge1 :
      ∀ m : ℕ, 1 ≤ A * ‖ρ + (uSeq m : ℂ)‖ * (‖riemannZeta (ρ + (uSeq m : ℂ))‖ / uSeq m) := by
    intro m
    let s : ℂ := ρ + (uSeq m : ℂ)
    have hs_re : s.re = 1 / 2 + uSeq m := by
      change ρ.re + ((uSeq m : ℝ) : ℂ).re = 1 / 2 + uSeq m
      rw [hre_half, Complex.ofReal_re]
    have hs_gt : 1 / 2 < s.re := by
      rw [hs_re]; have := hu_pos m; linarith
    have hs_ne1 : s ≠ 1 := by
      intro h1
      have h1re : s.re = 1 := by rw [h1, Complex.one_re]
      have hle := hu_lt_quarter m
      linarith
    have ⟨_, _, hlb⟩ := hzeta_lb s hs_gt hs_ne1
    have hsub : s.re - 1 / 2 = uSeq m := by rw [hs_re]; ring
    rw [hsub] at hlb
    have hdiv := (div_le_div_iff_of_pos_right (hu_pos m)).mpr hlb
    rw [div_self (hu_pos m).ne'] at hdiv
    simpa [s, mul_div_assoc] using hdiv
  have hprod_ge1 : 1 ≤ A * ‖ρ‖ * ‖deriv riemannZeta ρ‖ :=
    ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall hstep_ge1)
  have hd_ne0 : deriv riemannZeta ρ ≠ 0 := by
    intro hd0
    rw [hd0, norm_zero, mul_zero] at hprod_ge1
    linarith
  have hd_pos : 0 < ‖ρ‖ * ‖deriv riemannZeta ρ‖ :=
    mul_pos hρ_norm_pos (norm_pos_iff.mpr hd_ne0)
  have hA_lb : 1 / (‖ρ‖ * ‖deriv riemannZeta ρ‖) ≤ A := by
    rw [div_le_iff₀ hd_pos]
    linarith
  have han_ρ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ_ne1
  have hord1 : analyticOrderAt riemannZeta ρ = 1 :=
    han_ρ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hζ0 hd_ne0
  exact ⟨hre_half, hd_ne0, hord1, hprod_ge1, hA_lb⟩

/-- **Specialization to `hardyZ` Critical-Line Zeros**:
Under `|(mertensSum n : ℝ)| ≤ A * √n` (`n ≥ 1`), every real zero `γ` of Mathlib's `hardyZ`
(`hardyZ γ = 0`) satisfies `deriv riemannZeta (1 / 2 + γ * I) ≠ 0` and
`1 / (√(1 / 4 + γ ^ 2) * ‖deriv riemannZeta (1 / 2 + γ * I)‖) ≤ A`. -/
theorem mertens_sqrt_hardyZ_zero_deriv_bound
    {A : ℝ} (hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ))
    {γ : ℝ} (hZ : hardyZ γ = 0) :
    deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) ≠ 0 ∧
    1 / (Real.sqrt (1 / 4 + γ ^ 2) *
      ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖) ≤ A := by
  let ρ : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  have hζ0 : riemannZeta ρ = 0 := (hardyZ_eq_zero_iff γ).mp hZ
  have hre : ρ.re = 1 / 2 := by dsimp [ρ]; simp
  have hρ_ne1 : ρ ≠ 1 := by
    intro h1; rw [h1, Complex.one_re] at hre; norm_num at hre
  have hnot_triv : ¬∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1) := by
    rintro ⟨k, hk⟩
    have hk_re : (-2 * ((k : ℂ) + 1)).re = -2 * ((k : ℝ) + 1) := by
      norm_num [Complex.mul_re, Complex.add_re]
    have hre_eq : ρ.re = (-2 * ((k : ℂ) + 1)).re := congrArg Complex.re hk
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  obtain ⟨_, hd_ne0, _, _, hA_lb⟩ :=
    mertens_sqrt_forces_simple_zeros_and_deriv_bound hM hζ0 hnot_triv hρ_ne1
  rw [norm_half_add_mul_I γ] at hA_lb
  exact ⟨hd_ne0, hA_lb⟩

/-- **Multiple-Zero Blowup Obstruction**:
If `riemannZeta` possesses even a single multiple nontrivial zero (`riemannZeta ρ = 0` and
`deriv riemannZeta ρ = 0`), then `|M(n)| / √n` is unconditionally unbounded: for every `A : ℝ`,
there exists `n ≥ 1` with `A * √n < |(mertensSum n : ℝ)|`. -/
theorem unbounded_mertens_ratio_of_multiple_zero
    {ρ : ℂ} (hζ0 : riemannZeta ρ = 0)
    (hnot_triv : ¬∃ k : ℕ, ρ = -2 * ((k : ℂ) + 1)) (hρ_ne1 : ρ ≠ 1)
    (hmult : deriv riemannZeta ρ = 0) :
    ∀ A : ℝ, ∃ n : ℕ, 1 ≤ n ∧ A * Real.sqrt (n : ℝ) < |(mertensSum n : ℝ)| := by
  intro A
  by_contra hall
  have hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ) := fun n hn =>
    not_lt.mp fun hlt => hall ⟨n, hn, hlt⟩
  have ⟨_, hd_ne0, _, _, _⟩ :=
    mertens_sqrt_forces_simple_zeros_and_deriv_bound hM hζ0 hnot_triv hρ_ne1
  exact hd_ne0 hmult

/-- **Small-Derivative `hardyZ` Sequence Blowup Obstruction**:
If for every `ε > 0` there exists a critical-line zero `hardyZ γ = 0` with
`√(1 / 4 + γ ^ 2) * ‖deriv riemannZeta (1 / 2 + γ * I)‖ < ε`, then `|M(n)| / √n` is unconditionally
unbounded (`∀ A : ℝ, ∃ n ≥ 1, A * √n < |(mertensSum n : ℝ)|`). -/
theorem unbounded_mertens_ratio_of_small_hardyZ_deriv
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∃ γ : ℝ, hardyZ γ = 0 ∧
        Real.sqrt (1 / 4 + γ ^ 2) *
          ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ < ε) :
    ∀ A : ℝ, ∃ n : ℕ, 1 ≤ n ∧ A * Real.sqrt (n : ℝ) < |(mertensSum n : ℝ)| := by
  intro A
  by_contra hall
  have hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ) := fun n hn =>
    not_lt.mp fun hlt => hall ⟨n, hn, hlt⟩
  have ⟨hA1, _, _⟩ := mertens_sqrt_implies_rh_and_zeta_lower_bound hM
  have hA_pos : 0 < A + 1 := by linarith
  obtain ⟨γ, hZ, hlt⟩ := hsmall (1 / (A + 1)) (div_pos one_pos hA_pos)
  obtain ⟨hd_ne0, hA_lb⟩ := mertens_sqrt_hardyZ_zero_deriv_bound hM hZ
  have hden_pos :
      0 < Real.sqrt (1 / 4 + γ ^ 2) *
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖ := by
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (norm_pos_iff.mpr hd_ne0)
  have hgt :
      A + 1 < 1 / (Real.sqrt (1 / 4 + γ ^ 2) *
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)‖) :=
    (lt_div_iff₀ hden_pos).mpr (by
      have := (lt_div_iff₀ hA_pos).mp hlt
      linarith)
  linarith

/-! ## Section 3: Close `hardyZ` zero pairs (Lehmer pairs) force small `ζ'(ρ)` and large Mertens constant -/

private theorem hasDerivAt_ofReal_complex (t : ℝ) :
    HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_const_nhds.congr fun x => ?_
  have hzero : ((x : ℂ) - (t : ℂ) - (x - t) • (1 : ℂ)) = 0 := by
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  rw [hzero, norm_zero, mul_zero]

private theorem hasDerivAt_comp_ofReal {F : ℂ → ℂ} {F' : ℂ} {t : ℝ}
    (hF : HasDerivAt F F' (t : ℂ)) :
    HasDerivAt (fun x : ℝ => F (x : ℂ)) F' t := by
  have h := hF.scomp t (hasDerivAt_ofReal_complex t)
  rw [one_smul] at h
  exact h

/-- **Sharp Factor-`1 / 2` Derivative Bound Between Close `hardyZ` Zeros**:
Let `γ₁ < γ₂` be two zeros of `hardyZ` (`hardyZ γ₁ = 0`, `hardyZ γ₂ = 0`), and suppose
`‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ M₂` for all `t ∈ [γ₁, γ₂]`. Then
`‖deriv riemannZeta (1 / 2 + γ₁ * I)‖ ≤ (M₂ / 2) * (γ₂ - γ₁)`. -/
theorem hardyZ_close_zeros_bound_zeta_deriv
    {γ₁ γ₂ M₂ : ℝ} (hlt : γ₁ < γ₂)
    (hZ₁ : hardyZ γ₁ = 0) (hZ₂ : hardyZ γ₂ = 0)
    (hM₂_bd : ∀ t ∈ Set.Icc γ₁ γ₂,
      ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂) :
    ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ ≤ (M₂ / 2) * (γ₂ - γ₁) := by
  let ϕ_c : ℂ → ℂ := fun z => (1 / 2 : ℂ) + z * Complex.I
  let ϕ : ℝ → ℂ := fun t => ϕ_c (t : ℂ)
  have hϕ_ne1 : ∀ t : ℝ, ϕ t ≠ 1 := by
    intro t h1
    have hre : (ϕ t).re = 1 := by rw [h1, Complex.one_re]
    have hre2 : (ϕ t).re = 1 / 2 := by dsimp [ϕ, ϕ_c]; simp
    linarith
  have hϕ_c_deriv : ∀ z : ℂ, HasDerivAt ϕ_c Complex.I z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => w * Complex.I) ((1 : ℂ) * Complex.I) z :=
      (hasDerivAt_id z).mul_const Complex.I
    have h2 := h1.const_add (1 / 2 : ℂ)
    rw [one_mul] at h2
    exact h2
  let G : ℂ → ℂ := fun z => riemannZeta (ϕ_c z)
  let G' : ℂ → ℂ := fun z => deriv riemannZeta (ϕ_c z) * Complex.I
  let G'' : ℂ → ℂ := fun z => (deriv (deriv riemannZeta) (ϕ_c z) * Complex.I) * Complex.I
  let g' : ℝ → ℂ := fun t => G' (t : ℂ)
  let g'' : ℝ → ℂ := fun t => G'' (t : ℂ)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' (t : ℂ)) (t : ℂ) := by
    intro t
    have hζ : HasDerivAt riemannZeta (deriv riemannZeta (ϕ t)) (ϕ t) :=
      (differentiableAt_riemannZeta (hϕ_ne1 t)).hasDerivAt
    exact hζ.comp (t : ℂ) (hϕ_c_deriv (t : ℂ))
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := by
    intro t
    have han : AnalyticAt ℂ riemannZeta (ϕ t) := analyticOn_riemannZeta (ϕ t) (hϕ_ne1 t)
    have hdζ : HasDerivAt (deriv riemannZeta) (deriv (deriv riemannZeta) (ϕ t)) (ϕ t) :=
      han.deriv.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt ((deriv riemannZeta) ∘ ϕ_c)
        (deriv (deriv riemannZeta) (ϕ t) * Complex.I) (t : ℂ) :=
      HasDerivAt.comp (t : ℂ) hdζ (hϕ_c_deriv (t : ℂ))
    exact hasDerivAt_comp_ofReal (hcomp.mul_const Complex.I)
  have hg''_norm : ∀ t ∈ Set.Icc γ₁ γ₂, ‖g'' t‖ ≤ M₂ := by
    intro t ht
    dsimp [g'', G'', ϕ_c]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one]
    exact hM₂_bd t ht
  have hg'_lip : ∀ t ∈ Set.Icc γ₁ γ₂, ‖g' t - g' γ₁‖ ≤ M₂ * (t - γ₁) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hg'_deriv t).hasDerivWithinAt)
      (fun t ht => hg''_norm t (Set.Ico_subset_Icc_self ht))
  let F_c : ℂ → ℂ := fun z => G z - G (γ₁ : ℂ) - (z - (γ₁ : ℂ)) * G' (γ₁ : ℂ)
  let f : ℝ → ℂ := fun t => F_c (t : ℂ)
  let f' : ℝ → ℂ := fun t => g' t - g' γ₁
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := by
    intro t
    have hlin : HasDerivAt (fun z : ℂ => (z - (γ₁ : ℂ)) * G' (γ₁ : ℂ))
        ((1 : ℂ) * G' (γ₁ : ℂ)) (t : ℂ) :=
      ((hasDerivAt_id (t : ℂ)).sub_const (γ₁ : ℂ)).mul_const (G' (γ₁ : ℂ))
    rw [one_mul] at hlin
    exact hasDerivAt_comp_ofReal (((hG_deriv t).sub_const (G (γ₁ : ℂ))).sub hlin)
  let B : ℝ → ℝ := fun t => (M₂ / 2) * (t - γ₁) ^ 2
  let B' : ℝ → ℝ := fun t => M₂ * (t - γ₁)
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x - γ₁) 1 t := (hasDerivAt_id t).sub_const γ₁
    have h2 : HasDerivAt (fun x : ℝ => (x - γ₁) ^ 2) (2 * (t - γ₁) ^ 1 * 1) t := h1.pow 2
    have h3 := h2.const_mul (M₂ / 2)
    convert h3 using 1
    dsimp [B']
    ring
  have hf_γ₁ : ‖f γ₁‖ ≤ B γ₁ := by
    simp [f, F_c, B]
  have hfence : ∀ ⦃t : ℝ⦄, t ∈ Set.Icc γ₁ γ₂ → ‖f t‖ ≤ B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => (hf_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hf_deriv t).hasDerivWithinAt)
      hf_γ₁ hB_deriv
      (fun t ht => hg'_lip t (Set.Ico_subset_Icc_self ht))
  have hγ₂_bd : ‖f γ₂‖ ≤ B γ₂ := hfence ⟨hlt.le, le_rfl⟩
  have hg₁_0 : G (γ₁ : ℂ) = 0 := (hardyZ_eq_zero_iff γ₁).mp hZ₁
  have hg₂_0 : G (γ₂ : ℂ) = 0 := (hardyZ_eq_zero_iff γ₂).mp hZ₂
  have hΔ_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
  have hf_γ₂_norm :
      ‖f γ₂‖ = (γ₂ - γ₁) * ‖deriv riemannZeta (ϕ γ₁)‖ := by
    dsimp [f, F_c, G']
    have hsub_cast : ((γ₂ : ℂ) - (γ₁ : ℂ)) = ((γ₂ - γ₁ : ℝ) : ℂ) := by push_cast; rfl
    rw [hg₁_0, hg₂_0, sub_self, zero_sub, hsub_cast, norm_neg, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ_pos, Complex.norm_I, mul_one]
  rw [hf_γ₂_norm] at hγ₂_bd
  dsimp [B] at hγ₂_bd
  have hrew : (M₂ / 2) * (γ₂ - γ₁) ^ 2 = ((M₂ / 2) * (γ₂ - γ₁)) * (γ₂ - γ₁) := by ring
  rw [mul_comm (γ₂ - γ₁), hrew] at hγ₂_bd
  exact le_of_mul_le_mul_right hγ₂_bd hΔ_pos

/-- **Close `hardyZ` Zero Pairs Blow Up the Mertens Constant Inversely With Zero Gap `γ₂ - γ₁`**:
If `|(mertensSum n : ℝ)| ≤ A * √n` (`n ≥ 1`), `γ₁ < γ₂` satisfy `hardyZ γ₁ = 0` and
`hardyZ γ₂ = 0`, and `‖deriv (deriv riemannZeta) (1 / 2 + t * I)‖ ≤ M₂` on `[γ₁, γ₂]` (`0 < M₂`),
then `2 / (√(1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁)) ≤ A`. -/
theorem hardyZ_close_zeros_mertens_constant_lower_bound
    {A γ₁ γ₂ M₂ : ℝ} (hM : ∀ n : ℕ, 1 ≤ n → |(mertensSum n : ℝ)| ≤ A * Real.sqrt (n : ℝ))
    (hlt : γ₁ < γ₂) (hM₂_pos : 0 < M₂)
    (hZ₁ : hardyZ γ₁ = 0) (hZ₂ : hardyZ γ₂ = 0)
    (hM₂_bd : ∀ t ∈ Set.Icc γ₁ γ₂,
      ‖deriv (deriv riemannZeta) ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M₂) :
    2 / (Real.sqrt (1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁)) ≤ A := by
  obtain ⟨hd_ne0, hA_lb⟩ := mertens_sqrt_hardyZ_zero_deriv_bound hM hZ₁
  have hd_ub := hardyZ_close_zeros_bound_zeta_deriv hlt hZ₁ hZ₂ hM₂_bd
  have hsqrt_pos : 0 < Real.sqrt (1 / 4 + γ₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hd_pos : 0 < ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ :=
    norm_pos_iff.mpr hd_ne0
  have hΔ_pos : 0 < γ₂ - γ₁ := sub_pos.mpr hlt
  have hden1_pos :
      0 < Real.sqrt (1 / 4 + γ₁ ^ 2) *
        ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖ :=
    mul_pos hsqrt_pos hd_pos
  calc 2 / (Real.sqrt (1 / 4 + γ₁ ^ 2) * M₂ * (γ₂ - γ₁))
      = 1 / (Real.sqrt (1 / 4 + γ₁ ^ 2) * ((M₂ / 2) * (γ₂ - γ₁))) := by
          field_simp [hsqrt_pos.ne', hM₂_pos.ne', hΔ_pos.ne']
    _ ≤ 1 / (Real.sqrt (1 / 4 + γ₁ ^ 2) *
          ‖deriv riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I)‖) :=
          div_le_div_of_nonneg_left zero_le_one hden1_pos
            (mul_le_mul_of_nonneg_left hd_ub hsqrt_pos.le)
    _ ≤ A := hA_lb

end TruthMines.MertensChebyshevRhAndLehmerBarriers

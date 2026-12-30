module

public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hadamard Three-Lines Theorem and Finite-Dimensional Weighted Riesz–Thorin Interpolation

Shared analytic interpolation helpers:
- `hadamard_three_lines`: Hadamard's three-lines theorem on the closed strip `0 ≤ re z ≤ 1`,
  delegating to Mathlib's `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`.
- `weightedLpNorm` and `weightedLinfNorm`: weighted `ℓ_p` and `ℓ_∞` norms on finite index sets.
- Weighted discrete Hölder inequalities and dual-norm attainment.
- `riesz_thorin_weighted_complex_ge_two` and `riesz_thorin_weighted_complex_le_two`:
  finite-dimensional weighted complex Riesz–Thorin interpolation between `(2, ∞)` and `(1, 2)`.
- `riesz_thorin_weighted_complex_all_p`: unified bound `M ^ |1 - 2 / p|` for all `1 ≤ p` when
  `‖T‖_{2, w} ≤ 1` and `‖T‖_{1, w}, ‖T‖_{∞, w} ≤ M`.
-/

set_option autoImplicit false

open scoped BigOperators NNReal
open Complex Filter Set

@[expose] public section

namespace TruthMines.Results.FiniteDimensionalRotationStability

/-! ## Hadamard's three-lines theorem -/

/-- Hadamard's three-lines theorem on the closed vertical strip `{z : ℂ | 0 ≤ z.re ≤ 1}`:
if `F` is holomorphic on `0 < re z < 1`, continuous and bounded on `0 ≤ re z ≤ 1`, and satisfies
`‖F z‖ ≤ M₀` on `re z = 0` and `‖F z‖ ≤ M₁` on `re z = 1`, then
`‖F θ‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ` for every `θ ∈ [0, 1]`. -/
theorem hadamard_three_lines {F : ℂ → ℂ} {M₀ M₁ K : ℝ}
    (hdiff : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo (0 : ℝ) 1))
    (hbound : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ K)
    (h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₀)
    (h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖F (θ : ℂ)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  have hmem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, hθ0, hθ1]
  have hbdd : BddAbove (norm ∘ F '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound z hz.1 hz.2
  have hres := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' F hmem hdiff
    hbdd (fun z hz => h0 z hz) (fun z hz => h1 z hz)
  simpa using hres

/-! ## Finite-dimensional weighted `ℓ_p` norms -/

section WeightedLp

variable {ι 𝕂 : Type*} [Fintype ι] [RCLike 𝕂]

/-- Weighted finite `ℓ_p` norm `(∑ i, w i * ‖x i‖ ^ p) ^ (1 / p)` for `1 ≤ p < ∞`. -/
noncomputable def weightedLpNorm (w : ι → ℝ) (p : ℝ) (x : ι → 𝕂) : ℝ :=
  (∑ i : ι, w i * ‖x i‖ ^ p) ^ (1 / p)

/-- Unweighted `ℓ_∞` norm `sup_i ‖x i‖` on a finite index set (valid even on empty `ι`). -/
noncomputable def weightedLinfNorm (x : ι → 𝕂) : ℝ :=
  ((Finset.univ.sup fun i : ι => ‖x i‖₊ : ℝ≥0) : ℝ)

theorem weightedLpNorm_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (p : ℝ) (x : ι → 𝕂) :
    0 ≤ weightedLpNorm w p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _)) _

theorem weightedLinfNorm_nonneg (x : ι → 𝕂) : 0 ≤ weightedLinfNorm x :=
  NNReal.coe_nonneg _

theorem norm_le_weightedLinfNorm (x : ι → 𝕂) (i : ι) : ‖x i‖ ≤ weightedLinfNorm x := by
  change (‖x i‖₊ : ℝ) ≤ ((Finset.univ.sup fun j : ι => ‖x j‖₊ : ℝ≥0) : ℝ)
  exact_mod_cast Finset.le_sup (f := fun j : ι => ‖x j‖₊) (Finset.mem_univ i)

theorem weightedLinfNorm_le_iff {x : ι → 𝕂} {C : ℝ} (hC : 0 ≤ C) :
    weightedLinfNorm x ≤ C ↔ ∀ i : ι, ‖x i‖ ≤ C := by
  constructor
  · intro h i
    exact (norm_le_weightedLinfNorm x i).trans h
  · intro h
    change ((Finset.univ.sup fun j : ι => ‖x j‖₊ : ℝ≥0) : ℝ) ≤ (⟨C, hC⟩ : ℝ≥0)
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => NNReal.coe_le_coe.mp (h i))

theorem weightedLpNorm_rpow {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℝ} (hp : 0 < p) (x : ι → 𝕂) :
    (weightedLpNorm w p x) ^ p = ∑ i : ι, w i * ‖x i‖ ^ p := by
  unfold weightedLpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _))]
  simp [hp.ne']

theorem weightedLpNorm_one {w : ι → ℝ} (x : ι → 𝕂) :
    weightedLpNorm w 1 x = ∑ i : ι, w i * ‖x i‖ := by
  simp [weightedLpNorm]

theorem weightedLpNorm_two_sq {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → 𝕂) :
    (weightedLpNorm w 2 x) ^ 2 = ∑ i : ι, w i * ‖x i‖ ^ 2 := by
  have h := weightedLpNorm_rpow hw (by norm_num : (0 : ℝ) < 2) x
  simpa [Real.rpow_two] using h

theorem weightedLpNorm_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {p : ℝ} (hp : 0 < p)
    (x : ι → 𝕂) :
    weightedLpNorm w p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hpow : ∑ i : ι, w i * ‖x i‖ ^ p = 0 := by
      rw [← weightedLpNorm_rpow (fun i => (hw i).le) hp x, h, Real.zero_rpow hp.ne']
    ext i
    have hi : w i * ‖x i‖ ^ p = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw j).le (Real.rpow_nonneg (norm_nonneg _) _)).mp hpow i (Finset.mem_univ i)
    have hnr : ‖x i‖ ^ p = 0 := (mul_eq_zero.mp hi).resolve_left (hw i).ne'
    have hn : ‖x i‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖x i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hnr
    exact norm_eq_zero.mp hn
  · rintro rfl
    simp [weightedLpNorm, Real.zero_rpow hp.ne', Real.zero_rpow (inv_ne_zero hp.ne')]

theorem weightedLpNorm_smul {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {p : ℝ} (hp : 0 < p)
    (c : 𝕂) (x : ι → 𝕂) :
    weightedLpNorm w p (c • x) = ‖c‖ * weightedLpNorm w p x := by
  unfold weightedLpNorm
  have hsum : ∑ i : ι, w i * ‖(c • x) i‖ ^ p = ‖c‖ ^ p * ∑ i : ι, w i * ‖x i‖ ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
      Real.mul_rpow (norm_nonneg c) (norm_nonneg (x i))]
    ring
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) _)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (norm_nonneg _) _))]
  rw [← Real.rpow_mul (norm_nonneg c)]
  simp [hp.ne']

theorem weightedLpNorm_ofReal {w : ι → ℝ} (p : ℝ) (x : ι → ℝ) :
    weightedLpNorm w p (fun i => (x i : ℂ)) = weightedLpNorm w p x := by
  simp [weightedLpNorm]

theorem weightedLinfNorm_ofReal (x : ι → ℝ) :
    weightedLinfNorm (fun i => (x i : ℂ)) = weightedLinfNorm x := by
  unfold weightedLinfNorm
  congr 1
  refine Finset.sup_congr rfl fun i _ => ?_
  ext
  simp

/-! ### Weighted Hölder inequalities -/

theorem weighted_holder_two {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ι → ℂ) :
    ‖∑ i : ι, (w i : ℂ) * x i * y i‖ ≤ weightedLpNorm w 2 x * weightedLpNorm w 2 y := by
  calc ‖∑ i : ι, (w i : ℂ) * x i * y i‖
      ≤ ∑ i : ι, ‖(w i : ℂ) * x i * y i‖ := norm_sum_le _ _
    _ = ∑ i : ι, (Real.sqrt (w i) * ‖x i‖) * (Real.sqrt (w i) * ‖y i‖) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
        calc w i * ‖x i‖ * ‖y i‖
            = (Real.sqrt (w i) * Real.sqrt (w i)) * ‖x i‖ * ‖y i‖ := by rw [Real.mul_self_sqrt (hw i)]
          _ = (Real.sqrt (w i) * ‖x i‖) * (Real.sqrt (w i) * ‖y i‖) := by ring
    _ ≤ (∑ i : ι, (Real.sqrt (w i) * ‖x i‖) ^ 2) ^ (1 / 2 : ℝ) *
          (∑ i : ι, (Real.sqrt (w i) * ‖y i‖) ^ 2) ^ (1 / 2 : ℝ) := by
        have h := Real.inner_le_Lp_mul_Lq Finset.univ
          (fun i => Real.sqrt (w i) * ‖x i‖) (fun i => Real.sqrt (w i) * ‖y i‖)
          (Real.HolderConjugate.two_two)
        simpa [Real.rpow_two, abs_of_nonneg (Real.sqrt_nonneg _)] using h
    _ = weightedLpNorm w 2 x * weightedLpNorm w 2 y := by
        congr 1 <;>
        · unfold weightedLpNorm
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, Real.sq_sqrt (hw i), Real.rpow_two]

theorem weighted_holder_one_inf {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ι → ℂ) :
    ‖∑ i : ι, (w i : ℂ) * x i * y i‖ ≤ weightedLpNorm w 1 x * weightedLinfNorm y := by
  calc ‖∑ i : ι, (w i : ℂ) * x i * y i‖
      ≤ ∑ i : ι, ‖(w i : ℂ) * x i * y i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, (w i * ‖x i‖) * weightedLinfNorm y := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (norm_le_weightedLinfNorm y i)
          (mul_nonneg (hw i) (norm_nonneg _))
    _ = (∑ i : ι, w i * ‖x i‖) * weightedLinfNorm y := (Finset.sum_mul ..).symm
    _ = weightedLpNorm w 1 x * weightedLinfNorm y := by rw [weightedLpNorm_one]

theorem weighted_holder_inf_one {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ι → ℂ) :
    ‖∑ i : ι, (w i : ℂ) * x i * y i‖ ≤ weightedLinfNorm x * weightedLpNorm w 1 y := by
  have h := weighted_holder_one_inf hw y x
  have heq : (∑ i : ι, (w i : ℂ) * x i * y i) = ∑ i : ι, (w i : ℂ) * y i * x i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [heq, mul_comm]
  exact h

/-- Dualizing vector for `weightedLpNorm`: for `1 < p`, `q = p / (p - 1)`, and `u ≠ 0`, there is
`y : ι → ℂ` with `weightedLpNorm w q y = 1` and
`∑ i, (w i : ℂ) * u i * y i = (weightedLpNorm w p u : ℂ)`. -/
theorem exists_dual_vector_weightedLp {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {p : ℝ} (hp : 1 < p) {u : ι → ℂ} (hu : u ≠ 0) :
    ∃ y : ι → ℂ,
      weightedLpNorm w (p / (p - 1)) y = 1 ∧
      ∑ i : ι, (w i : ℂ) * u i * y i = (weightedLpNorm w p u : ℂ) := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 hp1
  set N : ℝ := weightedLpNorm w p u
  have hNpos : 0 < N := lt_of_le_of_ne (weightedLpNorm_nonneg (fun i => (hw i).le) p u)
    (Ne.symm (by rwa [ne_eq, weightedLpNorm_eq_zero_iff hw hp0]))
  let y : ι → ℂ := fun i =>
    if u i = 0 then 0
    else (((‖u i‖ / N) ^ (p - 1) : ℝ) : ℂ) * (star (u i) / ((‖u i‖ : ℝ) : ℂ))
  refine ⟨y, ?_, ?_⟩
  · have hnorm_y : ∀ i : ι, ‖y i‖ = (‖u i‖ / N) ^ (p - 1) := by
      intro i
      dsimp only [y]
      split_ifs with h0
      · simp [h0, Real.zero_rpow hp1.ne']
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg
          (div_nonneg (norm_nonneg _) hNpos.le) _), norm_div, norm_star,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0), mul_one]
    unfold weightedLpNorm
    have hsum : ∑ i : ι, w i * ‖y i‖ ^ q = 1 := by
      have hterm : ∀ i : ι, w i * ‖y i‖ ^ q = (w i * ‖u i‖ ^ p) / N ^ p := by
        intro i
        rw [hnorm_y i, ← Real.rpow_mul (div_nonneg (norm_nonneg _) hNpos.le)]
        have hmul : (p - 1) * q = p := by
          dsimp only [q]
          field_simp [hp1.ne']
        rw [hmul, Real.div_rpow (norm_nonneg _) hNpos.le, mul_div_assoc]
      simp_rw [hterm, ← Finset.sum_div]
      rw [← weightedLpNorm_rpow (fun i => (hw i).le) hp0 u]
      exact div_self (Real.rpow_pos_of_pos hNpos p).ne'
    rw [hsum, Real.one_rpow]
  · have hterm : ∀ i : ι, (w i : ℂ) * u i * y i = ((w i * ‖u i‖ ^ p / N ^ (p - 1) : ℝ) : ℂ) := by
      intro i
      dsimp only [y]
      split_ifs with h0
      · simp [h0, Real.zero_rpow hp0.ne']
      · have hnr : (‖u i‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h0
        have hnc : ((‖u i‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnr
        have hmul_star : u i * (star (u i) / ((‖u i‖ : ℝ) : ℂ)) = ((‖u i‖ : ℝ) : ℂ) := by
          rw [mul_div_assoc', Complex.star_def, Complex.mul_conj',
            show ((‖u i‖ : ℝ) : ℂ) ^ 2 = ((‖u i‖ : ℝ) : ℂ) * ((‖u i‖ : ℝ) : ℂ) by ring,
            mul_div_cancel_right₀ _ hnc]
        calc (w i : ℂ) * u i * ((((‖u i‖ / N) ^ (p - 1) : ℝ) : ℂ) * (star (u i) / ((‖u i‖ : ℝ) : ℂ)))
            = (w i : ℂ) * (((‖u i‖ / N) ^ (p - 1) : ℝ) : ℂ) * (u i * (star (u i) / ((‖u i‖ : ℝ) : ℂ))) := by ring
          _ = (w i : ℂ) * (((‖u i‖ / N) ^ (p - 1) : ℝ) : ℂ) * ((‖u i‖ : ℝ) : ℂ) := by rw [hmul_star]
          _ = ((w i * ((‖u i‖ / N) ^ (p - 1) * ‖u i‖) : ℝ) : ℂ) := by push_cast; ring
          _ = ((w i * ‖u i‖ ^ p / N ^ (p - 1) : ℝ) : ℂ) := by
              congr 1
              rw [Real.div_rpow (norm_nonneg _) hNpos.le, div_mul_eq_mul_div,
                ← Real.rpow_add_one (norm_pos_iff.mpr h0).ne', sub_add_cancel, mul_div_assoc]
    simp_rw [hterm, ← Complex.ofReal_sum]
    congr 1
    rw [← Finset.sum_div, ← weightedLpNorm_rpow (fun i => (hw i).le) hp0 u]
    have hdiv : N ^ p / N ^ (p - 1) = N := by
      rw [← Real.rpow_sub hNpos, sub_sub_cancel, Real.rpow_one]
    exact hdiv

/-! ### Finite-dimensional weighted complex Riesz–Thorin interpolation -/

private lemma norm_cexp_rpow_factor {r : ℝ} (hr : 0 < r) (α : ℂ) :
    ‖Complex.exp (α * (Real.log r : ℂ))‖ = r ^ α.re := by
  rw [Complex.norm_exp, show (α * (Real.log r : ℂ)).re = α.re * Real.log r by simp [Complex.mul_re]]
  rw [Real.rpow_def_of_pos hr, mul_comm]

private lemma cexp_rpow_factor_one {c : ℂ} (hc : c ≠ 0) :
    Complex.exp ((1 : ℂ) * (Real.log ‖c‖ : ℂ)) * (c / ((‖c‖ : ℝ) : ℂ)) = c := by
  rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hc)]
  have hnc : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hc
  exact mul_div_cancel₀ c hnc

/-- Weighted complex Riesz–Thorin interpolation for `2 < p < ∞` between `L_2(w)` and `L_∞`. -/
theorem riesz_thorin_weighted_complex_gt_two {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) {M₂ M_inf : ℝ} (hM₂ : 0 < M₂) (hM_inf : 0 < M_inf)
    (h2 : ∀ x, weightedLpNorm w 2 (T x) ≤ M₂ * weightedLpNorm w 2 x)
    (hinf : ∀ x, weightedLinfNorm (T x) ≤ M_inf * weightedLinfNorm x)
    {p : ℝ} (hp : 2 < p) (x : ι → ℂ) :
    weightedLpNorm w p (T x) ≤ M₂ ^ (2 / p) * M_inf ^ (1 - 2 / p) * weightedLpNorm w p x := by
  classical
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp [weightedLpNorm, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  by_cases hTx0 : T x = 0
  · rw [hTx0, (weightedLpNorm_eq_zero_iff hw hp0 0).mpr rfl]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂.le _) (Real.rpow_nonneg hM_inf.le _))
      (weightedLpNorm_nonneg (fun i => (hw i).le) p x)
  set Nx : ℝ := weightedLpNorm w p x
  have hNx_pos : 0 < Nx := lt_of_le_of_ne (weightedLpNorm_nonneg (fun i => (hw i).le) p x)
    (Ne.symm (by rwa [ne_eq, weightedLpNorm_eq_zero_iff hw hp0]))
  -- Normalize `x` to unit `L_p(w)` norm
  let u : ι → ℂ := ((Nx⁻¹ : ℝ) : ℂ) • x
  have hu_norm : weightedLpNorm w p u = 1 := by
    rw [weightedLpNorm_smul (fun i => (hw i).le) hp0, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hNx_pos.le), inv_mul_cancel₀ hNx_pos.ne']
  have hTu_ne : T u ≠ 0 := by
    intro h0
    apply hTx0
    have : T x = ((Nx : ℝ) : ℂ) • T u := by
      rw [← map_smul]
      congr 1
      ext i
      have hNx_c : ((Nx : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNx_pos.ne'
      simp [u, hNx_c]
    rw [this, h0, smul_zero]
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  obtain ⟨y, hy_norm, hy_pair⟩ := exists_dual_vector_weightedLp hw hp1 hTu_ne
  -- Define the holomorphic family on the strip `0 ≤ re z ≤ 1`
  let xz : ℂ → ι → ℂ := fun z i =>
    if u i = 0 then 0
    else Complex.exp (((p : ℂ) * (1 - z) / 2) * (Real.log ‖u i‖ : ℂ)) * (u i / ((‖u i‖ : ℝ) : ℂ))
  let yz : ℂ → ι → ℂ := fun z i =>
    if y i = 0 then 0
    else Complex.exp (((q : ℂ) * (1 + z) / 2) * (Real.log ‖y i‖ : ℂ)) * (y i / ((‖y i‖ : ℝ) : ℂ))
  let F : ℂ → ℂ := fun z => ∑ i : ι, (w i : ℂ) * (T (xz z) i) * (yz z i)
  -- Express `T (xz z) i` as a finite linear combination of `xz z j` for differentiability and bounds
  have hT_coord : ∀ z i, T (xz z) i = ∑ j : ι, xz z j * (T (Pi.single j 1) i) := by
    intro z i
    have hxz_eq : xz z = ∑ j : ι, xz z j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxz_eq, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  have hxz_diff : ∀ j, Differentiable ℂ (fun z => xz z j) := by
    intro j
    dsimp only [xz]
    split_ifs
    · exact differentiable_const 0
    · fun_prop
  have hyz_diff : ∀ i, Differentiable ℂ (fun z => yz z i) := by
    intro i
    dsimp only [yz]
    split_ifs
    · exact differentiable_const 0
    · fun_prop
  have hF_diff : Differentiable ℂ F := by
    unfold F
    refine Differentiable.fun_sum fun i _ => ?_
    have hTi : Differentiable ℂ (fun z => T (xz z) i) := by
      simp_rw [hT_coord]
      exact Differentiable.fun_sum fun j _ => (hxz_diff j).mul (differentiable_const _)
    exact ((differentiable_const _).mul hTi).mul (hyz_diff i)
  -- Uniform boundedness on the closed strip `0 ≤ z.re ≤ 1`
  have hF_bound : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ K := by
    let Bx : ι → ℝ := fun j => if u j = 0 then 0 else max 1 (‖u j‖ ^ (p / 2))
    let By : ι → ℝ := fun i => if y i = 0 then 0 else max (‖y i‖ ^ (q / 2)) (‖y i‖ ^ q)
    have hxz_le : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ j, ‖xz z j‖ ≤ Bx j := by
      intro z hz0 hz1 j
      dsimp only [xz, Bx]
      split_ifs with h0
      · simp
      · have hpos : 0 < ‖u j‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((p : ℂ) * (1 - z) / 2).re = p * (1 - z.re) / 2 := by
          simp [Complex.mul_re]
        rw [hre]
        rcases le_or_gt 1 ‖u j‖ with hge | hlt
        · exact (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_one hpos.le hlt.le (by nlinarith)).trans (le_max_left _ _)
    have hyz_le : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ i, ‖yz z i‖ ≤ By i := by
      intro z hz0 hz1 i
      dsimp only [yz, By]
      split_ifs with h0
      · simp
      · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((q : ℂ) * (1 + z) / 2).re = q * (1 + z.re) / 2 := by
          simp [Complex.mul_re]
        rw [hre]
        rcases le_or_gt 1 ‖y i‖ with hge | hlt
        · exact (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos hlt.le (by nlinarith)).trans (le_max_left _ _)
    refine ⟨∑ i : ι, w i * (∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖) * By i, fun z hz0 hz1 => ?_⟩
    calc ‖F z‖ ≤ ∑ i : ι, ‖(w i : ℂ) * T (xz z) i * yz z i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, w i * (∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖) * By i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le]
          have hTle : ‖T (xz z) i‖ ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ := by
            rw [hT_coord]
            calc ‖∑ j : ι, xz z j * T (Pi.single j 1) i‖
                ≤ ∑ j : ι, ‖xz z j * T (Pi.single j 1) i‖ := norm_sum_le _ _
              _ ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ :=
                  Finset.sum_le_sum fun j _ => by
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_right (hxz_le z hz0 hz1 j) (norm_nonneg _)
          have hBx_nn : 0 ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ :=
            Finset.sum_nonneg fun j _ =>
              mul_nonneg (by dsimp [Bx]; split_ifs <;> positivity) (norm_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTle (hw i).le) (hyz_le z hz0 hz1 i)
            (norm_nonneg _) (mul_nonneg (hw i).le hBx_nn)
  -- Boundary estimate on `re z = 0` (`L_2` norm)
  have h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₂ := by
    intro z hz
    have hxz2 : weightedLpNorm w 2 (xz z) = 1 := by
      unfold weightedLpNorm
      have hsum : ∑ i : ι, w i * ‖xz z i‖ ^ (2 : ℝ) = 1 := by
        have hterm : ∀ i : ι, w i * ‖xz z i‖ ^ (2 : ℝ) = w i * ‖u i‖ ^ p := by
          intro i
          dsimp only [xz]
          split_ifs with h0
          · simp [h0, Real.zero_rpow hp0.ne']
          · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr h0
            rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
            have hre : ((p : ℂ) * (1 - z) / 2).re = p / 2 := by
              simp [Complex.mul_re, hz]
            rw [hre, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        simp_rw [hterm]
        rw [← weightedLpNorm_rpow (fun i => (hw i).le) hp0 u, hu_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    have hyz2 : weightedLpNorm w 2 (yz z) = 1 := by
      unfold weightedLpNorm
      have hsum : ∑ i : ι, w i * ‖yz z i‖ ^ (2 : ℝ) = 1 := by
        have hterm : ∀ i : ι, w i * ‖yz z i‖ ^ (2 : ℝ) = w i * ‖y i‖ ^ q := by
          intro i
          dsimp only [yz]
          split_ifs with h0
          · simp [h0, Real.zero_rpow hq0.ne']
          · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
            rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
            have hre : ((q : ℂ) * (1 + z) / 2).re = q / 2 := by
              simp [Complex.mul_re, hz]
            rw [hre, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        simp_rw [hterm]
        rw [← weightedLpNorm_rpow (fun i => (hw i).le) hq0 y, hy_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    calc ‖F z‖ ≤ weightedLpNorm w 2 (T (xz z)) * weightedLpNorm w 2 (yz z) :=
            weighted_holder_two (fun i => (hw i).le) _ _
      _ ≤ (M₂ * weightedLpNorm w 2 (xz z)) * weightedLpNorm w 2 (yz z) :=
            mul_le_mul_of_nonneg_right (h2 (xz z)) (weightedLpNorm_nonneg (fun i => (hw i).le) 2 _)
      _ = M₂ := by rw [hxz2, hyz2]; ring
  -- Boundary estimate on `re z = 1` (`L_∞` / `L_1`)
  have h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M_inf := by
    intro z hz
    have hxz_inf : weightedLinfNorm (xz z) ≤ 1 := by
      rw [weightedLinfNorm_le_iff zero_le_one]
      intro i
      dsimp only [xz]
      split_ifs with h0
      · simp
      · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((p : ℂ) * (1 - z) / 2).re = 0 := by
          simp [Complex.mul_re, hz]
        rw [hre, Real.rpow_zero]
    have hyz1 : weightedLpNorm w 1 (yz z) = 1 := by
      rw [weightedLpNorm_one]
      have hterm : ∀ i : ι, w i * ‖yz z i‖ = w i * ‖y i‖ ^ q := by
        intro i
        dsimp only [yz]
        split_ifs with h0
        · simp [h0, Real.zero_rpow hq0.ne']
        · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
          rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
          have hre : ((q : ℂ) * (1 + z) / 2).re = q := by
            simp [Complex.mul_re, hz]
            ring
          rw [hre]
      simp_rw [hterm]
      rw [← weightedLpNorm_rpow (fun i => (hw i).le) hq0 y, hy_norm, Real.one_rpow]
    calc ‖F z‖ ≤ weightedLinfNorm (T (xz z)) * weightedLpNorm w 1 (yz z) :=
            weighted_holder_inf_one (fun i => (hw i).le) _ _
      _ ≤ (M_inf * weightedLinfNorm (xz z)) * weightedLpNorm w 1 (yz z) :=
            mul_le_mul_of_nonneg_right (hinf (xz z)) (weightedLpNorm_nonneg (fun i => (hw i).le) 1 _)
      _ ≤ (M_inf * 1) * 1 := by
            rw [hyz1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxz_inf hM_inf.le) zero_le_one
      _ = M_inf := by ring
  -- Evaluate at `θ = 1 - 2 / p`
  set θ : ℝ := 1 - 2 / p
  have hθ0 : 0 ≤ θ := by
    have : 2 / p ≤ 1 := (div_le_one hp0).mpr hp.le
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ 2 / p := div_nonneg (by norm_num) hp0.le
    linarith
  rcases hF_bound with ⟨K, hK⟩
  have h3l := hadamard_three_lines hF_diff.diffContOnCl hK h0 h1 hθ0 hθ1
  have hxz_θ : xz (θ : ℂ) = u := by
    ext i
    dsimp only [xz]
    split_ifs with h0
    · exact h0.symm
    · have hexp : (p : ℂ) * (1 - (θ : ℂ)) / 2 = 1 := by
        have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
        push_cast [θ]
        field_simp [hp_c]
        ring
      rw [hexp]
      exact cexp_rpow_factor_one h0
  have hyz_θ : yz (θ : ℂ) = y := by
    ext i
    dsimp only [yz]
    split_ifs with h0
    · exact h0.symm
    · have hexp : (q : ℂ) * (1 + (θ : ℂ)) / 2 = 1 := by
        have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
        have hp1_c : (p : ℂ) - 1 ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by linarith)
        push_cast [q, θ]
        field_simp [hp_c, hp1_c]
        ring
      rw [hexp]
      exact cexp_rpow_factor_one h0
  have hF_θ : ‖F (θ : ℂ)‖ = weightedLpNorm w p (T u) := by
    dsimp only [F]
    rw [hxz_θ, hyz_θ, hy_pair, Complex.norm_real,
      Real.norm_of_nonneg (weightedLpNorm_nonneg (fun i => (hw i).le) p _)]
  rw [hF_θ, show 1 - θ = 2 / p by ring] at h3l
  -- Rescale back from `u` to `x`
  have hTu_scale : weightedLpNorm w p (T u) = Nx⁻¹ * weightedLpNorm w p (T x) := by
    have : T u = ((Nx⁻¹ : ℝ) : ℂ) • T x := map_smul T _ _
    rw [this, weightedLpNorm_smul (fun i => (hw i).le) hp0, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hNx_pos.le)]
  rw [hTu_scale, inv_mul_le_iff₀ hNx_pos] at h3l
  simpa [Nx, mul_comm] using h3l

/-- Weighted complex Riesz–Thorin interpolation for `1 < p < 2` between `L_2(w)` and `L_1(w)`. -/
theorem riesz_thorin_weighted_complex_lt_two {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) {M₂ M₁ : ℝ} (hM₂ : 0 < M₂) (hM₁ : 0 < M₁)
    (h2 : ∀ x, weightedLpNorm w 2 (T x) ≤ M₂ * weightedLpNorm w 2 x)
    (h1b : ∀ x, weightedLpNorm w 1 (T x) ≤ M₁ * weightedLpNorm w 1 x)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ι → ℂ) :
    weightedLpNorm w p (T x) ≤ M₂ ^ (2 - 2 / p) * M₁ ^ (2 / p - 1) * weightedLpNorm w p x := by
  classical
  have hp0 : 0 < p := by linarith
  by_cases hx0 : x = 0
  · subst hx0
    simp [weightedLpNorm, Real.zero_rpow hp0.ne', Real.zero_rpow (inv_ne_zero hp0.ne')]
  by_cases hTx0 : T x = 0
  · rw [hTx0, (weightedLpNorm_eq_zero_iff hw hp0 0).mpr rfl]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hM₂.le _) (Real.rpow_nonneg hM₁.le _))
      (weightedLpNorm_nonneg (fun i => (hw i).le) p x)
  set Nx : ℝ := weightedLpNorm w p x
  have hNx_pos : 0 < Nx := lt_of_le_of_ne (weightedLpNorm_nonneg (fun i => (hw i).le) p x)
    (Ne.symm (by rwa [ne_eq, weightedLpNorm_eq_zero_iff hw hp0]))
  let u : ι → ℂ := ((Nx⁻¹ : ℝ) : ℂ) • x
  have hu_norm : weightedLpNorm w p u = 1 := by
    rw [weightedLpNorm_smul (fun i => (hw i).le) hp0, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hNx_pos.le), inv_mul_cancel₀ hNx_pos.ne']
  have hTu_ne : T u ≠ 0 := by
    intro h0
    apply hTx0
    have : T x = ((Nx : ℝ) : ℂ) • T u := by
      rw [← map_smul]
      congr 1
      ext i
      have hNx_c : ((Nx : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNx_pos.ne'
      simp [u, hNx_c]
    rw [this, h0, smul_zero]
  set q : ℝ := p / (p - 1)
  have hq0 : 0 < q := div_pos hp0 (by linarith)
  obtain ⟨y, hy_norm, hy_pair⟩ := exists_dual_vector_weightedLp hw hp1 hTu_ne
  let xz : ℂ → ι → ℂ := fun z i =>
    if u i = 0 then 0
    else Complex.exp (((p : ℂ) * (1 + z) / 2) * (Real.log ‖u i‖ : ℂ)) * (u i / ((‖u i‖ : ℝ) : ℂ))
  let yz : ℂ → ι → ℂ := fun z i =>
    if y i = 0 then 0
    else Complex.exp (((q : ℂ) * (1 - z) / 2) * (Real.log ‖y i‖ : ℂ)) * (y i / ((‖y i‖ : ℝ) : ℂ))
  let F : ℂ → ℂ := fun z => ∑ i : ι, (w i : ℂ) * (T (xz z) i) * (yz z i)
  have hT_coord : ∀ z i, T (xz z) i = ∑ j : ι, xz z j * (T (Pi.single j 1) i) := by
    intro z i
    have hxz_eq : xz z = ∑ j : ι, xz z j • (Pi.single j (1 : ℂ) : ι → ℂ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hxz_eq, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  have hxz_diff : ∀ j, Differentiable ℂ (fun z => xz z j) := by
    intro j; dsimp only [xz]; split_ifs
    · exact differentiable_const 0
    · fun_prop
  have hyz_diff : ∀ i, Differentiable ℂ (fun z => yz z i) := by
    intro i; dsimp only [yz]; split_ifs
    · exact differentiable_const 0
    · fun_prop
  have hF_diff : Differentiable ℂ F := by
    unfold F
    refine Differentiable.fun_sum fun i _ => ?_
    have hTi : Differentiable ℂ (fun z => T (xz z) i) := by
      simp_rw [hT_coord]
      exact Differentiable.fun_sum fun j _ => (hxz_diff j).mul (differentiable_const _)
    exact ((differentiable_const _).mul hTi).mul (hyz_diff i)
  have hF_bound : ∃ K : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖F z‖ ≤ K := by
    let Bx : ι → ℝ := fun j => if u j = 0 then 0 else max (‖u j‖ ^ (p / 2)) (‖u j‖ ^ p)
    let By : ι → ℝ := fun i => if y i = 0 then 0 else max 1 (‖y i‖ ^ (q / 2))
    have hxz_le : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ j, ‖xz z j‖ ≤ Bx j := by
      intro z hz0 hz1 j
      dsimp only [xz, Bx]
      split_ifs with h0
      · simp
      · have hpos : 0 < ‖u j‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((p : ℂ) * (1 + z) / 2).re = p * (1 + z.re) / 2 := by
          simp [Complex.mul_re]
        rw [hre]
        rcases le_or_gt 1 ‖u j‖ with hge | hlt
        · exact (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos hlt.le (by nlinarith)).trans (le_max_left _ _)
    have hyz_le : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ∀ i, ‖yz z i‖ ≤ By i := by
      intro z hz0 hz1 i
      dsimp only [yz, By]
      split_ifs with h0
      · simp
      · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((q : ℂ) * (1 - z) / 2).re = q * (1 - z.re) / 2 := by
          simp [Complex.mul_re]
        rw [hre]
        rcases le_or_gt 1 ‖y i‖ with hge | hlt
        · exact (Real.rpow_le_rpow_of_exponent_le hge (by nlinarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_one hpos.le hlt.le (by nlinarith)).trans (le_max_left _ _)
    refine ⟨∑ i : ι, w i * (∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖) * By i, fun z hz0 hz1 => ?_⟩
    calc ‖F z‖ ≤ ∑ i : ι, ‖(w i : ℂ) * T (xz z) i * yz z i‖ := norm_sum_le _ _
      _ ≤ ∑ i : ι, w i * (∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖) * By i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i).le]
          have hTle : ‖T (xz z) i‖ ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ := by
            rw [hT_coord]
            calc ‖∑ j : ι, xz z j * T (Pi.single j 1) i‖
                ≤ ∑ j : ι, ‖xz z j * T (Pi.single j 1) i‖ := norm_sum_le _ _
              _ ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ :=
                  Finset.sum_le_sum fun j _ => by
                    rw [norm_mul]
                    exact mul_le_mul_of_nonneg_right (hxz_le z hz0 hz1 j) (norm_nonneg _)
          have hBx_nn : 0 ≤ ∑ j : ι, Bx j * ‖T (Pi.single j 1) i‖ :=
            Finset.sum_nonneg fun j _ =>
              mul_nonneg (by dsimp [Bx]; split_ifs <;> positivity) (norm_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hTle (hw i).le) (hyz_le z hz0 hz1 i)
            (norm_nonneg _) (mul_nonneg (hw i).le hBx_nn)
  have h0 : ∀ z : ℂ, z.re = 0 → ‖F z‖ ≤ M₂ := by
    intro z hz
    have hxz2 : weightedLpNorm w 2 (xz z) = 1 := by
      unfold weightedLpNorm
      have hsum : ∑ i : ι, w i * ‖xz z i‖ ^ (2 : ℝ) = 1 := by
        have hterm : ∀ i : ι, w i * ‖xz z i‖ ^ (2 : ℝ) = w i * ‖u i‖ ^ p := by
          intro i; dsimp only [xz]; split_ifs with h0
          · simp [h0, Real.zero_rpow hp0.ne']
          · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr h0
            rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
            have hre : ((p : ℂ) * (1 + z) / 2).re = p / 2 := by simp [Complex.mul_re, hz]
            rw [hre, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        simp_rw [hterm]
        rw [← weightedLpNorm_rpow (fun i => (hw i).le) hp0 u, hu_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    have hyz2 : weightedLpNorm w 2 (yz z) = 1 := by
      unfold weightedLpNorm
      have hsum : ∑ i : ι, w i * ‖yz z i‖ ^ (2 : ℝ) = 1 := by
        have hterm : ∀ i : ι, w i * ‖yz z i‖ ^ (2 : ℝ) = w i * ‖y i‖ ^ q := by
          intro i; dsimp only [yz]; split_ifs with h0
          · simp [h0, Real.zero_rpow hq0.ne']
          · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
            rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
            have hre : ((q : ℂ) * (1 - z) / 2).re = q / 2 := by simp [Complex.mul_re, hz]
            rw [hre, ← Real.rpow_mul hpos.le, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        simp_rw [hterm]
        rw [← weightedLpNorm_rpow (fun i => (hw i).le) hq0 y, hy_norm, Real.one_rpow]
      rw [hsum, Real.one_rpow]
    calc ‖F z‖ ≤ weightedLpNorm w 2 (T (xz z)) * weightedLpNorm w 2 (yz z) :=
            weighted_holder_two (fun i => (hw i).le) _ _
      _ ≤ (M₂ * weightedLpNorm w 2 (xz z)) * weightedLpNorm w 2 (yz z) :=
            mul_le_mul_of_nonneg_right (h2 (xz z)) (weightedLpNorm_nonneg (fun i => (hw i).le) 2 _)
      _ = M₂ := by rw [hxz2, hyz2]; ring
  have h1 : ∀ z : ℂ, z.re = 1 → ‖F z‖ ≤ M₁ := by
    intro z hz
    have hxz1 : weightedLpNorm w 1 (xz z) = 1 := by
      rw [weightedLpNorm_one]
      have hterm : ∀ i : ι, w i * ‖xz z i‖ = w i * ‖u i‖ ^ p := by
        intro i; dsimp only [xz]; split_ifs with h0
        · simp [h0, Real.zero_rpow hp0.ne']
        · have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr h0
          rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
          have hre : ((p : ℂ) * (1 + z) / 2).re = p := by simp [Complex.mul_re, hz]; ring
          rw [hre]
      simp_rw [hterm]
      rw [← weightedLpNorm_rpow (fun i => (hw i).le) hp0 u, hu_norm, Real.one_rpow]
    have hyz_inf : weightedLinfNorm (yz z) ≤ 1 := by
      rw [weightedLinfNorm_le_iff zero_le_one]
      intro i; dsimp only [yz]; split_ifs with h0
      · simp
      · have hpos : 0 < ‖y i‖ := norm_pos_iff.mpr h0
        rw [norm_mul, norm_cexp_rpow_factor hpos, norm_div, Complex.norm_real,
          Real.norm_of_nonneg hpos.le, div_self hpos.ne', mul_one]
        have hre : ((q : ℂ) * (1 - z) / 2).re = 0 := by simp [Complex.mul_re, hz]
        rw [hre, Real.rpow_zero]
    calc ‖F z‖ ≤ weightedLpNorm w 1 (T (xz z)) * weightedLinfNorm (yz z) :=
            weighted_holder_one_inf (fun i => (hw i).le) _ _
      _ ≤ (M₁ * weightedLpNorm w 1 (xz z)) * weightedLinfNorm (yz z) :=
            mul_le_mul_of_nonneg_right (h1b (xz z)) (weightedLinfNorm_nonneg _)
      _ ≤ (M₁ * 1) * 1 := by
            rw [hxz1]
            exact mul_le_mul_of_nonneg_left hyz_inf (mul_nonneg hM₁.le zero_le_one)
      _ = M₁ := by ring
  set θ : ℝ := 2 / p - 1
  have hθ0 : 0 ≤ θ := by
    have : 1 ≤ 2 / p := (one_le_div hp0).mpr hp2.le
    linarith
  have hθ1 : θ ≤ 1 := by
    have : 2 / p ≤ 2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  rcases hF_bound with ⟨K, hK⟩
  have h3l := hadamard_three_lines hF_diff.diffContOnCl hK h0 h1 hθ0 hθ1
  have hxz_θ : xz (θ : ℂ) = u := by
    ext i; dsimp only [xz]; split_ifs with h0
    · exact h0.symm
    · have hexp : (p : ℂ) * (1 + (θ : ℂ)) / 2 = 1 := by
        have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
        push_cast [θ]; field_simp [hp_c]; ring
      rw [hexp]
      exact cexp_rpow_factor_one h0
  have hyz_θ : yz (θ : ℂ) = y := by
    ext i; dsimp only [yz]; split_ifs with h0
    · exact h0.symm
    · have hexp : (q : ℂ) * (1 - (θ : ℂ)) / 2 = 1 := by
        have hp_c : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
        have hp1_c : (p : ℂ) - 1 ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by linarith)
        push_cast [q, θ]; field_simp [hp_c, hp1_c]; ring
      rw [hexp]
      exact cexp_rpow_factor_one h0
  have hF_θ : ‖F (θ : ℂ)‖ = weightedLpNorm w p (T u) := by
    dsimp only [F]
    rw [hxz_θ, hyz_θ, hy_pair, Complex.norm_real,
      Real.norm_of_nonneg (weightedLpNorm_nonneg (fun i => (hw i).le) p _)]
  rw [hF_θ, show 1 - θ = 2 - 2 / p by ring] at h3l
  have hTu_scale : weightedLpNorm w p (T u) = Nx⁻¹ * weightedLpNorm w p (T x) := by
    have : T u = ((Nx⁻¹ : ℝ) : ℂ) • T x := map_smul T _ _
    rw [this, weightedLpNorm_smul (fun i => (hw i).le) hp0, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hNx_pos.le)]
  rw [hTu_scale, inv_mul_le_iff₀ hNx_pos] at h3l
  simpa [Nx, mul_comm] using h3l

/-- Unified weighted Riesz–Thorin bound for all `1 ≤ p < ∞`: if a complex linear operator `T`
is contractive in `L_2(w)` and bounded by `M > 0` in both `L_1(w)` and `L_∞`, then
`‖T x‖_{p, w} ≤ M ^ |1 - 2 / p| * ‖x‖_{p, w}`. -/
theorem riesz_thorin_weighted_complex_all_p {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)) {M : ℝ} (hM : 0 < M)
    (h2 : ∀ x, weightedLpNorm w 2 (T x) ≤ weightedLpNorm w 2 x)
    (h1 : ∀ x, weightedLpNorm w 1 (T x) ≤ M * weightedLpNorm w 1 x)
    (hinf : ∀ x, weightedLinfNorm (T x) ≤ M * weightedLinfNorm x)
    {p : ℝ} (hp : 1 ≤ p) (x : ι → ℂ) :
    weightedLpNorm w p (T x) ≤ M ^ |1 - 2 / p| * weightedLpNorm w p x := by
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · rcases eq_or_lt_of_le hp with rfl | hp1
    · have habs : |1 - 2 / (1 : ℝ)| = 1 := by norm_num
      rw [habs, Real.rpow_one]
      exact h1 x
    · have h := riesz_thorin_weighted_complex_lt_two hw T zero_lt_one hM
        (fun y => by simpa using h2 y) h1 hp1 hlt x
      have habs : |1 - 2 / p| = 2 / p - 1 := by
        rw [abs_of_neg]
        · ring
        · have : 1 < 2 / p := (one_lt_div (by linarith)).mpr hlt
          linarith
      simpa [Real.one_rpow, habs] using h
  · have habs : |1 - 2 / (2 : ℝ)| = 0 := by norm_num
    rw [habs, Real.rpow_zero, one_mul]
    exact h2 x
  · have h := riesz_thorin_weighted_complex_gt_two hw T zero_lt_one hM
      (fun y => by simpa using h2 y) hinf hgt x
    have habs : |1 - 2 / p| = 1 - 2 / p := by
      rw [abs_of_pos]
      have : 2 / p < 1 := (div_lt_one (by linarith)).mpr hgt
      linarith
    simpa [Real.one_rpow, habs] using h

end WeightedLp

end TruthMines.Results.FiniteDimensionalRotationStability

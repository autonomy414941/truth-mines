/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import TruthMines.GapMeasureUniqueness.ComplexGaussian

/-!
# Analytical Properties of `gapMeasure` and Lipschitz Measure Extensionality

This module proves:

1. **Diagonal density matrices and spectral reduction** (`DensityMatrix.diag`,
   `DensityMatrix.exists_unitary_conj_diag`): every `ρ : DensityMatrix d` is unitarily conjugate to
   a diagonal density matrix `diag p` (`p_a ≥ 0`, `∑_a p_a = 1`).
2. **2-homogeneous extension** (`homogExt f`) of functions `f : UnitSphere d → ℝ` to `ℂ^d`,
   together with its exact quadratic-Lipschitz perturbation inequality (`abs_homogExt_sub_le`):
   `|homogExt f u - homogExt f v| ≤ (‖u‖ + 3 ‖v‖) ‖u - v‖` for `|f| ≤ 1`, `LipschitzWith 1 f`.
3. **Existence & Non-Vacuity (`gapMeasure_isHereditaryCovariantFamily`)**: `gapMeasure` is a Borel
   probability measure satisfying all three Goldstein–Lebowitz–Tumulka–Zanghì axioms (first moment,
   unitary covariance, and Born-rule conditional wave-function heredity) for all `d ≥ 1` and all
   `ρ : DensityMatrix d` (including rank-deficient and pure states).
4. **Dimension-Free Powers–Størmer / Hilbert–Schmidt GAP Continuity**
   (`abs_integral_gapMeasure_sub_le`, `abs_integral_gapMeasure_diag_sub_le`,
   `abs_integral_gapMeasure_diag_sub_le_l1`):
   `|∫ f ∂GAP(σ) - ∫ f ∂GAP(ρ)| ≤ 4 √(∑_{i,j} ‖(CFC.sqrt σ - CFC.sqrt ρ)_{i,j}‖²)` for every
   `1`-Lipschitz `[-1, 1]`-valued `f`.
5. **Lipschitz Measure Extensionality** (`measure_ext_of_bounded_lipschitz`,
   `unitSphere_measure_ext_of_lipschitz`): two probability measures agreeing on all `1`-Lipschitz
   `[-1, 1]`-valued test functions are equal.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset Filter
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal Topology

namespace TruthMines.GapMeasureUniqueness

/-! ## Diagonal density matrices and spectral decomposition -/

/-- Complex diagonal matrix `diag(p_0, …, p_{d-1})` from a real vector `p : Fin d → ℝ`. -/
def diagMat {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun a => (p a : ℂ)

theorem posSemidef_diagMat {d : ℕ} {p : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a) :
    (diagMat p).PosSemidef := by
  let S : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a => (Real.sqrt (p a) : ℂ)
  have hS : Sᴴ * S = diagMat p := by
    ext i j
    simp only [S, diagMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        norm_cast
        rw [← sq, Real.sq_sqrt (hp i)]
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]
  rw [← hS]
  exact Matrix.posSemidef_conjTranspose_mul_self S

theorem trace_diagMat {d : ℕ} (p : Fin d → ℝ) :
    (diagMat p).trace = ((∑ a : Fin d, p a : ℝ) : ℂ) := by
  simp [diagMat, Matrix.trace, Matrix.diag_apply]

/-- Diagonal density matrix `diag(p)` associated with a probability vector `p : Fin d → ℝ`. -/
def DensityMatrix.diag {d : ℕ} (p : Fin d → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a : Fin d, p a = 1) : DensityMatrix d where
  mat := diagMat p
  posSemidef := posSemidef_diagMat hp_nonneg
  trace_one := by rw [trace_diagMat, hp_sum, Complex.ofReal_one]

/-- Every density matrix `ρ : DensityMatrix d` is unitarily conjugate to a diagonal density matrix
`DensityMatrix.diag p`. -/
theorem DensityMatrix.exists_unitary_conj_diag {d : ℕ} (ρ : DensityMatrix d) :
    ∃ (U : UnitaryMat d) (p : Fin d → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a)
      (hp_sum : ∑ a : Fin d, p a = 1),
      ρ = (DensityMatrix.diag p hp_nonneg hp_sum).conj U := by
  have hH : ρ.mat.IsHermitian := ρ.posSemidef.isHermitian
  let U : UnitaryMat d := hH.eigenvectorUnitary
  let p : Fin d → ℝ := hH.eigenvalues
  have hp_nonneg : ∀ a : Fin d, 0 ≤ p a := fun a => ρ.posSemidef.eigenvalues_nonneg a
  have hspec : ρ.mat = U.1 * diagMat p * U.1ᴴ := by
    have h1 := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = diagMat p := rfl
    rw [hdiag] at h1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h1
  have hp_sum : ∑ a : Fin d, p a = 1 := by
    have hU : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
    have htr : ρ.mat.trace = (diagMat p).trace := by
      rw [hspec, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [ρ.trace_one, trace_diagMat] at htr
    exact_mod_cast htr.symm
  refine ⟨U, p, hp_nonneg, hp_sum, ?_⟩
  ext1
  exact hspec

/-! ## 2-homogeneous extension `homogExt` and its quadratic-Lipschitz bound -/

/-- The `2`-homogeneous extension `F(v) = ‖v‖² f(projSphere v)` of `f : UnitSphere d → ℝ` to all
of `ℂ^d` (`F(0) = 0`). -/
noncomputable def homogExt {d : ℕ} [NeZero d] (f : UnitSphere d → ℝ) (v : CHilbert d) : ℝ :=
  ‖v‖ ^ 2 * f (projSphere v)

@[simp]
theorem homogExt_zero {d : ℕ} [NeZero d] (f : UnitSphere d → ℝ) :
    homogExt f 0 = 0 := by
  simp [homogExt]

@[simp]
theorem homogExt_unit {d : ℕ} [NeZero d] (f : UnitSphere d → ℝ) (ψ : UnitSphere d) :
    homogExt f ψ.1 = f ψ := by
  simp [homogExt, mem_sphere_zero_iff_norm.mp ψ.2]

theorem homogExt_smul_nonneg {d : ℕ} [NeZero d] (f : UnitSphere d → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (v : CHilbert d) :
    homogExt f (r • v) = r ^ 2 * homogExt f v := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [homogExt]
  · simp only [homogExt, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      projSphere_smul_pos hr_pos, mul_pow, mul_assoc]

@[fun_prop]
theorem measurable_homogExt {d : ℕ} [NeZero d] {f : UnitSphere d → ℝ} (hf : Measurable f) :
    Measurable (homogExt f) :=
  ((continuous_norm (E := CHilbert d)).pow 2).measurable.mul (hf.comp measurable_projSphere)

/-- **Global Quadratic-Lipschitz Perturbation Inequality for `homogExt`**:
If `|f ψ| ≤ 1` for all `ψ ∈ 𝕊(ℂ^d)` and `f` is `1`-Lipschitz on `𝕊(ℂ^d)`, then for **all** vectors
`u, v ∈ ℂ^d` (including `u = 0` or `v = 0`),
`|homogExt f u - homogExt f v| ≤ (‖u‖ + 3 * ‖v‖) * ‖u - v‖`. -/
theorem abs_homogExt_sub_le {d : ℕ} [NeZero d] {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ : UnitSphere d, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f)
    (u v : CHilbert d) :
    |homogExt f u - homogExt f v| ≤ (‖u‖ + 3 * ‖v‖) * ‖u - v‖ := by
  by_cases hu : u = 0
  · subst hu
    rw [homogExt_zero, zero_sub, abs_neg, norm_zero, zero_add, zero_sub, norm_neg]
    calc
      |homogExt f v| = ‖v‖ ^ 2 * |f (projSphere v)| := by
        rw [homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ‖v‖ ^ 2 * 1 := by gcongr; exact hf_bdd _
      _ ≤ (3 * ‖v‖) * ‖v‖ := by nlinarith [sq_nonneg ‖v‖]
  · by_cases hv : v = 0
    · subst hv
      rw [homogExt_zero, sub_zero, norm_zero, mul_zero, add_zero, sub_zero]
      calc
        |homogExt f u| = ‖u‖ ^ 2 * |f (projSphere u)| := by
          rw [homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ‖u‖ ^ 2 * 1 := by gcongr; exact hf_bdd _
        _ = ‖u‖ * ‖u‖ := by ring
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hsplit : homogExt f u - homogExt f v =
          (‖u‖ ^ 2 - ‖v‖ ^ 2) * f (projSphere u) +
            ‖v‖ ^ 2 * (f (projSphere u) - f (projSphere v)) := by
        dsimp only [homogExt]; ring
      have h1 : |(‖u‖ ^ 2 - ‖v‖ ^ 2) * f (projSphere u)| ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
        rw [abs_mul]
        have hdiff : |‖u‖ ^ 2 - ‖v‖ ^ 2| = |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) := by
          have : ‖u‖ ^ 2 - ‖v‖ ^ 2 = (‖u‖ - ‖v‖) * (‖u‖ + ‖v‖) := by ring
          rw [this, abs_mul, abs_of_nonneg (add_nonneg hun.le hvn.le)]
        rw [hdiff]
        calc
          |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) * |f (projSphere u)|
              ≤ |‖u‖ - ‖v‖| * (‖u‖ + ‖v‖) * 1 := by
                gcongr; exact hf_bdd _
          _ = (‖u‖ + ‖v‖) * |‖u‖ - ‖v‖| := by ring
          _ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
                gcongr; exact abs_norm_sub_norm_le u v
      have h2 : |‖v‖ ^ 2 * (f (projSphere u) - f (projSphere v))| ≤ 2 * ‖v‖ * ‖u - v‖ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v‖)]
        have hfl : |f (projSphere u) - f (projSphere v)| ≤
            ‖(projSphere u : CHilbert d) - (projSphere v : CHilbert d)‖ := by
          have hd := hf_lip.dist_le_mul (projSphere u) (projSphere v)
          rwa [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm] at hd
        have hproj : ‖v‖ * ‖(projSphere u : CHilbert d) - (projSphere v : CHilbert d)‖ ≤
            2 * ‖u - v‖ := by
          rw [projSphere_coe_of_ne_zero hu, projSphere_coe_of_ne_zero hv]
          have hvec : ‖v‖ • ((‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v) =
              ((‖v‖ - ‖u‖) * ‖u‖⁻¹ : ℝ) • u + (u - v) := by
            rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
            rw [sub_mul, sub_smul, mul_inv_cancel₀ hun.ne', one_smul]
            abel
          have hnorm_smul : ‖v‖ * ‖(‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v‖ =
              ‖‖v‖ • ((‖u‖⁻¹ : ℝ) • u - (‖v‖⁻¹ : ℝ) • v)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hvn]
          rw [hnorm_smul, hvec]
          calc
            ‖((‖v‖ - ‖u‖) * ‖u‖⁻¹ : ℝ) • u + (u - v)‖
                ≤ ‖((‖v‖ - ‖u‖) * ‖u‖⁻¹ : ℝ) • u‖ + ‖u - v‖ := norm_add_le _ _
            _ = |‖v‖ - ‖u‖| + ‖u - v‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hun,
                    mul_assoc, inv_mul_cancel₀ hun.ne', mul_one]
            _ ≤ ‖u - v‖ + ‖u - v‖ := by
                  gcongr
                  rw [abs_sub_comm]
                  exact abs_norm_sub_norm_le u v
            _ = 2 * ‖u - v‖ := by ring
        calc
          ‖v‖ ^ 2 * |f (projSphere u) - f (projSphere v)|
              ≤ ‖v‖ ^ 2 * ‖(projSphere u : CHilbert d) - (projSphere v : CHilbert d)‖ := by
                gcongr
          _ = ‖v‖ * (‖v‖ * ‖(projSphere u : CHilbert d) - (projSphere v : CHilbert d)‖) := by
                ring
          _ ≤ ‖v‖ * (2 * ‖u - v‖) := by gcongr
          _ = 2 * ‖v‖ * ‖u - v‖ := by ring
      rw [hsplit]
      calc
        |(‖u‖ ^ 2 - ‖v‖ ^ 2) * f (projSphere u) +
            ‖v‖ ^ 2 * (f (projSphere u) - f (projSphere v))|
            ≤ |(‖u‖ ^ 2 - ‖v‖ ^ 2) * f (projSphere u)| +
                |‖v‖ ^ 2 * (f (projSphere u) - f (projSphere v))| := abs_add_le _ _
        _ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ + 2 * ‖v‖ * ‖u - v‖ := add_le_add h1 h2
        _ = (‖u‖ + 3 * ‖v‖) * ‖u - v‖ := by ring

theorem continuous_homogExt_of_lipschitz {d : ℕ} [NeZero d] {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ : UnitSphere d, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    Continuous (homogExt f) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let M : ℝ := 4 * ‖v‖ + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨min 1 (ε / M), lt_min zero_lt_one (div_pos hε hM), fun u hu => ?_⟩
  rw [dist_eq_norm] at hu
  have hu1 : ‖u - v‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have huM : ‖u - v‖ < ε / M := lt_of_lt_of_le hu (min_le_right _ _)
  have hun : ‖u‖ ≤ ‖v‖ + 1 := by
    have := norm_sub_norm_le u v
    linarith
  rw [Real.dist_eq]
  calc
    |homogExt f u - homogExt f v| ≤ (‖u‖ + 3 * ‖v‖) * ‖u - v‖ :=
      abs_homogExt_sub_le hf_bdd hf_lip u v
    _ ≤ M * ‖u - v‖ := by
      gcongr
      dsimp only [M]; linarith
    _ < M * (ε / M) := mul_lt_mul_of_pos_left huM hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-! ## Second moments, `gaMeasure` / `gapMeasure` normalization, and integral identities -/

/-- Frobenius (Hilbert–Schmidt) squared norm `∑_{i,j} ‖M_{i,j}‖²` of a matrix. -/
noncomputable def frobeniusNormSq {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℂ) : ℝ :=
  ∑ i : Fin d₁, ∑ j : Fin d₂, ‖M i j‖ ^ 2

theorem frobeniusNormSq_nonneg {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_matApply_le {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℂ) (z : CHilbert d₂) :
    ‖matApply M z‖ ^ 2 ≤ frobeniusNormSq M * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, frobeniusNormSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [matApply_ofLp, Matrix.mulVec, dotProduct]
  calc
    ‖∑ j : Fin d₂, M i j * z.ofLp j‖ ^ 2
        ≤ (∑ j : Fin d₂, ‖M i j * z.ofLp j‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
    _ = (∑ j : Fin d₂, ‖M i j‖ * ‖z.ofLp j‖) ^ 2 := by simp_rw [norm_mul]
    _ ≤ (∑ j : Fin d₂, ‖M i j‖ ^ 2) * (∑ j : Fin d₂, ‖z.ofLp j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = (∑ j : Fin d₂, ‖M i j‖ ^ 2) * ‖z‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

theorem integrable_norm_matApply_sq_stdComplexGaussian {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    Integrable (fun z : CHilbert d₂ => ‖matApply M z‖ ^ 2) (stdComplexGaussian d₂) := by
  rw [stdComplexGaussian_eq_I]
  refine (integrable_norm_sq_stdComplexGaussianI.const_mul (frobeniusNormSq M)).mono'
    (((continuous_norm (E := CHilbert d₁)).comp (continuous_matApply M)).pow 2).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_matApply_le M z

theorem integral_norm_matApply_sq_stdComplexGaussian {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    ∫ z : CHilbert d₂, ‖matApply M z‖ ^ 2 ∂(stdComplexGaussian d₂) = frobeniusNormSq M := by
  have hexp : ∀ z : CHilbert d₂, ‖matApply M z‖ ^ 2 =
      ∑ i : Fin d₁, ((matApply M z).ofLp i * star ((matApply M z).ofLp i)).re := by
    intro z
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint_c : ∀ (a b : Fin d₂),
      Integrable (fun z : CHilbert d₂ => z.ofLp a * star (z.ofLp b)) (stdComplexGaussian d₂) := by
    intro a b
    rw [stdComplexGaussian_eq_I]
    refine integrable_norm_sq_stdComplexGaussianI.mono'
      (((PiLp.continuous_apply 2 _ a).mul
        (continuous_star.comp (PiLp.continuous_apply 2 _ b))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_star]
    have hcs : ‖z.ofLp a‖ * ‖z.ofLp b‖ ≤ (‖z.ofLp a‖ ^ 2 + ‖z.ofLp b‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖z.ofLp a‖ - ‖z.ofLp b‖)]
    have ha : (‖z.ofLp a‖ ^ 2 : ℝ) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k : Fin d₂ => ‖z.ofLp k‖ ^ 2)
        (fun k _ => sq_nonneg ‖z.ofLp k‖) (Finset.mem_univ a)
    have hb : (‖z.ofLp b‖ ^ 2 : ℝ) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k : Fin d₂ => ‖z.ofLp k‖ ^ 2)
        (fun k _ => sq_nonneg ‖z.ofLp k‖) (Finset.mem_univ b)
    linarith
  have hrow : ∀ i : Fin d₁,
      ∫ z : CHilbert d₂, ((matApply M z).ofLp i * star ((matApply M z).ofLp i)).re
        ∂(stdComplexGaussian d₂) = ∑ j : Fin d₂, ‖M i j‖ ^ 2 := by
    intro i
    have hi_int : Integrable (fun z : CHilbert d₂ =>
        (matApply M z).ofLp i * star ((matApply M z).ofLp i)) (stdComplexGaussian d₂) := by
      have hterm : (fun z : CHilbert d₂ =>
          (matApply M z).ofLp i * star ((matApply M z).ofLp i)) =
          fun z => ∑ a : Fin d₂, ∑ b : Fin d₂,
            (M i a * star (M i b)) * (z.ofLp a * star (z.ofLp b)) := by
        ext1 z
        simp only [matApply_ofLp, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hterm]
      exact integrable_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hint_c a b).const_mul _
    have hre := Complex.reCLM.integral_comp_comm hi_int
    simp only [Complex.reCLM_apply] at hre
    rw [hre]
    have hval : ∫ z : CHilbert d₂, (matApply M z).ofLp i * star ((matApply M z).ofLp i)
        ∂(stdComplexGaussian d₂) = ∑ j : Fin d₂, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      have hterm : ∀ z : CHilbert d₂,
          (matApply M z).ofLp i * star ((matApply M z).ofLp i) =
          ∑ a : Fin d₂, ∑ b : Fin d₂,
            (M i a * star (M i b)) * (z.ofLp a * star (z.ofLp b)) := by
        intro z
        simp only [matApply_ofLp, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hterm]
      rw [integral_finsetSum _ fun a _ =>
        integrable_finsetSum _ fun b _ => (hint_c a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun b _ => (hint_c a b).const_mul _]
      simp_rw [integral_const_mul, stdComplexGaussian_eq_I,
        integral_coord_mul_star_stdComplexGaussianI]
      rw [Finset.sum_eq_single a]
      · simp [Complex.mul_conj', ← Complex.ofReal_pow]
      · intro b _ hba; simp [hba.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    rw [hval, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
  simp_rw [hexp]
  rw [integral_finsetSum]
  · simp_rw [hrow]; rfl
  · intro i _
    refine (integrable_norm_matApply_sq_stdComplexGaussian M).mono'
      (Complex.continuous_re.comp (((PiLp.continuous_apply 2 _ i).comp (continuous_matApply M)).mul
        (continuous_star.comp ((PiLp.continuous_apply 2 _ i).comp
          (continuous_matApply M))))).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have h1 : ((matApply M z).ofLp i * star ((matApply M z).ofLp i)).re =
        ‖(matApply M z).ofLp i‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h1, Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun k : Fin d₁ => ‖(matApply M z).ofLp k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)

theorem integrable_norm_sq_complexGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Integrable (fun φ : CHilbert d => ‖φ‖ ^ 2) (complexGaussian A) := by
  have hcont : Continuous (fun φ : CHilbert d => ‖φ‖ ^ 2) := by fun_prop
  rw [complexGaussian, integrable_map_measure hcont.aestronglyMeasurable
    (measurable_matApply (CFC.sqrt A)).aemeasurable]
  exact integrable_norm_matApply_sq_stdComplexGaussian (CFC.sqrt A)

theorem frobeniusNormSq_cfc_sqrt_eq_trace_re {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) :
    frobeniusNormSq (CFC.sqrt A) = (A.trace).re := by
  set S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [frobeniusNormSq, ← hS_sq, Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hji : S j i = star (S i j) := by
    conv_lhs => rw [← hS_herm]
    rfl
  rw [hji, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem integral_norm_sq_complexGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) :
    ∫ φ : CHilbert d, ‖φ‖ ^ 2 ∂(complexGaussian A) = (A.trace).re := by
  have hcont : Continuous (fun φ : CHilbert d => ‖φ‖ ^ 2) := by fun_prop
  rw [complexGaussian, integral_map (measurable_matApply (CFC.sqrt A)).aemeasurable
    hcont.aestronglyMeasurable, integral_norm_matApply_sq_stdComplexGaussian,
    frobeniusNormSq_cfc_sqrt_eq_trace_re hA]

instance instIsProbabilityMeasureGaMeasure {d : ℕ} (ρ : DensityMatrix d) :
    IsProbabilityMeasure (gaMeasure ρ) := by
  constructor
  rw [gaMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq_complexGaussian ρ.mat)
      (ae_of_all _ fun _ => sq_nonneg _),
    integral_norm_sq_complexGaussian ρ.posSemidef, ρ.trace_one, Complex.one_re, ENNReal.ofReal_one]

instance instIsProbabilityMeasureGapMeasure {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    IsProbabilityMeasure (gapMeasure ρ) :=
  ⟨by rw [gapMeasure, Measure.map_apply measurable_projSphere MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Integral against `gapMeasure ρ` expressed via `homogExt f` against `complexGaussian ρ.mat`. -/
theorem integral_gapMeasure_eq_homogExt {d : ℕ} [NeZero d] (ρ : DensityMatrix d)
    {f : UnitSphere d → ℝ} (hf : Measurable f) :
    ∫ ψ : UnitSphere d, f ψ ∂(gapMeasure ρ) =
      ∫ φ : CHilbert d, homogExt f φ ∂(complexGaussian ρ.mat) := by
  have hmeas_w : Measurable (fun φ : CHilbert d => ENNReal.ofReal (‖φ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm (E := CHilbert d)).pow 2).measurable
  rw [gapMeasure, integral_map measurable_projSphere.aemeasurable
    (hf.aestronglyMeasurable)]
  · rw [gaMeasure, integral_withDensity_eq_integral_toReal_smul₀ hmeas_w.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun φ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rfl

/-! ## Parseval identity for `partialInnerRight` and `bornConditionalMeasure` integrals -/

/-- Parseval identity for `partialInnerRight` over an `OrthonormalFrame` on the second factor:
`∑ j : Fin d₂, ‖partialInnerRight (B j) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2`. -/
theorem sum_norm_sq_partialInnerRight {d₁ d₂ : ℕ}
    (B : OrthonormalFrame d₂) (Ψ : CHilbert (d₁ * d₂)) :
    ∑ j : Fin d₂, ‖partialInnerRight (B j) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq (x := partialInnerRight _ Ψ)]
  rw [Finset.sum_comm]
  have hslice : ∀ i : Fin d₁,
      ∑ j : Fin d₂, ‖(partialInnerRight (B j) Ψ).ofLp i‖ ^ 2 =
        ∑ k : Fin d₂, ‖Ψ.ofLp (finProdFinEquiv (i, k))‖ ^ 2 := by
    intro i
    let w : CHilbert d₂ := WithLp.toLp 2 (fun k : Fin d₂ => Ψ.ofLp (finProdFinEquiv (i, k)))
    have hinner : ∀ j : Fin d₂, (partialInnerRight (B j) Ψ).ofLp i = inner ℂ (B j) w := by
      intro j
      rw [partialInnerRight_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    simp_rw [hinner]
    rw [B.sum_sq_norm_inner_right w, EuclideanSpace.norm_sq_eq]
  simp_rw [hslice]
  have hprod : (∑ i : Fin d₁, ∑ k : Fin d₂, ‖Ψ.ofLp (finProdFinEquiv (i, k))‖ ^ 2) =
      ∑ p : Fin d₁ × Fin d₂, ‖Ψ.ofLp (finProdFinEquiv p)‖ ^ 2 :=
    (Fintype.sum_prod_type fun p : Fin d₁ × Fin d₂ => ‖Ψ.ofLp (finProdFinEquiv p)‖ ^ 2).symm
  rw [hprod, finProdFinEquiv.sum_comp (fun idx : Fin (d₁ * d₂) => ‖Ψ.ofLp idx‖ ^ 2), ← EuclideanSpace.norm_sq_eq]

/-- Integral of a bounded measurable real test function against `bornConditionalMeasure B ν`. -/
theorem integral_bornConditionalMeasure {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) (ν : Measure (UnitSphere (d₁ * d₂))) [IsFiniteMeasure ν]
    {f : UnitSphere d₁ → ℝ} (hf_meas : Measurable f) (hf_bdd : ∃ C : ℝ, ∀ ψ, |f ψ| ≤ C) :
    ∫ ψ : UnitSphere d₁, f ψ ∂(bornConditionalMeasure B ν) =
      ∫ Ψ : UnitSphere (d₁ * d₂),
        (∑ j : Fin d₂, homogExt f (partialInnerRight (B j) Ψ.1)) ∂ν := by
  obtain ⟨C, hC⟩ := hf_bdd
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ ψ, |f ψ| ≤ C' := fun ψ => (hC ψ).trans (le_max_left _ _)
  let μj : Fin d₂ → Measure (UnitSphere d₁) := fun j =>
    (ν.withDensity (fun Ψ => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))).map
      (fun Ψ => projSphere (partialInnerRight (B j) Ψ.1))
  have hμj_fin : ∀ j : Fin d₂, IsFiniteMeasure (μj j) := by
    intro j
    have hw_meas : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_norm.comp (continuous_partialInnerRight (B j))).comp
          continuous_subtype_val).pow 2).measurable
    have hw_le : ∀ Ψ : UnitSphere (d₁ * d₂),
        ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2) ≤ 1 := by
      intro Ψ
      rw [ENNReal.ofReal_le_one]
      have h1 : ‖partialInnerRight (B j) Ψ.1‖ ^ 2 ≤
          ∑ k : Fin d₂, ‖partialInnerRight (B k) Ψ.1‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d₂ => ‖partialInnerRight (B k) Ψ.1‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [sum_norm_sq_partialInnerRight, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow] at h1
      exact h1
    have hwd_fin : IsFiniteMeasure
        (ν.withDensity (fun Ψ => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))) := by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc
        ∫⁻ Ψ, ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2) ∂ν
            ≤ ∫⁻ _Ψ, (1 : ℝ≥0∞) ∂ν := lintegral_mono hw_le
        _ = ν Set.univ := by simp
        _ < ∞ := measure_lt_top ν Set.univ
    have hm_map : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        projSphere (partialInnerRight (B j) Ψ.1)) :=
      measurable_projSphere.comp ((measurable_partialInnerRight (B j)).comp
        continuous_subtype_val.measurable)
    constructor
    dsimp only [μj]
    rw [Measure.map_apply hm_map MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top _ Set.univ
  have hint_μj : ∀ j : Fin d₂, Integrable f (μj j) := by
    intro j
    have := hμj_fin j
    refine Integrable.of_bound hf_meas.aestronglyMeasurable C' (ae_of_all _ fun ψ => ?_)
    simpa [Real.norm_eq_abs] using hC' ψ
  change ∫ ψ, f ψ ∂(∑ j ∈ Finset.univ, μj j) = _
  rw [integral_finsetSum_measure (fun j _ => hint_μj j)]
  have hterm : ∀ j : Fin d₂,
      ∫ ψ, f ψ ∂(μj j) =
        ∫ Ψ : UnitSphere (d₁ * d₂), homogExt f (partialInnerRight (B j) Ψ.1) ∂ν := by
    intro j
    have hm_map : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        projSphere (partialInnerRight (B j) Ψ.1)) :=
      measurable_projSphere.comp ((measurable_partialInnerRight (B j)).comp
        continuous_subtype_val.measurable)
    have hw_meas : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_norm.comp (continuous_partialInnerRight (B j))).comp
          continuous_subtype_val).pow 2).measurable
    rw [integral_map hm_map.aemeasurable hf_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hw_meas.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun Ψ => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rfl
  simp_rw [hterm]
  rw [← integral_finsetSum]
  intro j _
  refine Integrable.of_bound
    ((measurable_homogExt hf_meas).comp
      ((measurable_partialInnerRight (B j)).comp
        continuous_subtype_val.measurable)).aestronglyMeasurable
    C' (ae_of_all _ fun Ψ => ?_)
  rw [Real.norm_eq_abs, homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hnorm_le : ‖partialInnerRight (B j) Ψ.1‖ ^ 2 ≤ 1 := by
    have h1 : ‖partialInnerRight (B j) Ψ.1‖ ^ 2 ≤
        ∑ k : Fin d₂, ‖partialInnerRight (B k) Ψ.1‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin d₂ => ‖partialInnerRight (B k) Ψ.1‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [sum_norm_sq_partialInnerRight, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow] at h1
    exact h1
  calc
    ‖partialInnerRight (B j) Ψ.1‖ ^ 2 * |f (projSphere (partialInnerRight (B j) Ψ.1))|
        ≤ 1 * C' := mul_le_mul hnorm_le (hC' _) (abs_nonneg _) zero_le_one
    _ = C' := one_mul C'

/-! ## Proof that `gapMeasure` satisfies GLTZ Properties (1), (2), and (3) -/

/-- **Property (1)** for `gapMeasure`: first moment recovers `ρ`. -/
theorem integral_coord_mul_star_gapMeasure {d : ℕ} [NeZero d] (ρ : DensityMatrix d)
    (i j : Fin d) :
    ∫ ψ : UnitSphere d, ψ.1.ofLp i * star (ψ.1.ofLp j) ∂(gapMeasure ρ) = ρ.mat i j := by
  have hcont : Continuous (fun ψ : UnitSphere d => ψ.1.ofLp i * star (ψ.1.ofLp j)) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).mul
      (continuous_star.comp ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val))
  have hmeas_w : Measurable (fun φ : CHilbert d => ENNReal.ofReal (‖φ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm (E := CHilbert d)).pow 2).measurable
  rw [gapMeasure, integral_map measurable_projSphere.aemeasurable hcont.aestronglyMeasurable,
    gaMeasure, integral_withDensity_eq_integral_toReal_smul₀ hmeas_w.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hcancel : ∀ φ : CHilbert d,
      (ENNReal.ofReal (‖φ‖ ^ 2)).toReal •
        ((projSphere φ : CHilbert d).ofLp i * star ((projSphere φ : CHilbert d).ofLp j)) =
      φ.ofLp i * star (φ.ofLp j) := by
    intro φ
    rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]
    by_cases hφ : φ = 0
    · subst hφ; simp
    · have hnorm_ne : ((‖φ‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφ)
      have hi : (projSphere φ : CHilbert d).ofLp i = ((‖φ‖ : ℂ))⁻¹ * φ.ofLp i := by
        rw [projSphere_coe_of_ne_zero hφ, PiLp.smul_apply, Complex.real_smul, Complex.ofReal_inv]
      have hj : star ((projSphere φ : CHilbert d).ofLp j) =
          ((‖φ‖ : ℂ))⁻¹ * star (φ.ofLp j) := by
        rw [projSphere_coe_of_ne_zero hφ, PiLp.smul_apply, Complex.real_smul, star_mul',
          Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal,
          ← Complex.star_def, mul_comm]
      rw [hi, hj, Complex.ofReal_pow]
      field_simp [hnorm_ne]
  simp_rw [hcancel]
  exact integral_coord_mul_star_complexGaussian ρ.posSemidef i j

/-- **Property (2)** for `gapMeasure`: unitary covariance `U_* GAP(ρ) = GAP(U ρ U*)`. -/
theorem gapMeasure_map_unitary {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (U : UnitaryMat d) :
    (gapMeasure ρ).map (unitarySphereAct U) = gapMeasure (ρ.conj U) := by
  have hmeas_w : Measurable (fun φ : CHilbert d => ENNReal.ofReal (‖φ‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm (E := CHilbert d)).pow 2).measurable
  ext s hs
  rw [Measure.map_apply (measurable_unitarySphereAct U) hs, gapMeasure,
    Measure.map_apply measurable_projSphere (hs.preimage (measurable_unitarySphereAct U)),
    gapMeasure, Measure.map_apply measurable_projSphere hs,
    gaMeasure, gaMeasure,
    withDensity_apply _ (hs.preimage (measurable_unitarySphereAct U) |>.preimage
      measurable_projSphere),
    withDensity_apply _ (hs.preimage measurable_projSphere),
    ← lintegral_indicator (hs.preimage (measurable_unitarySphereAct U) |>.preimage
      measurable_projSphere),
    ← lintegral_indicator (hs.preimage measurable_projSphere)]
  change _ = ∫⁻ φ, _ ∂(complexGaussian (U.1 * ρ.mat * U.1ᴴ))
  rw [← complexGaussian_map_unitary ρ.posSemidef U,
    lintegral_map
      ((hmeas_w.indicator (hs.preimage measurable_projSphere)))
      (measurable_matApply U.1)]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ = 0
  · subst hφ
    have hU0 : matApply U.1 0 = 0 := by ext i; simp [matApply]
    rw [hU0]
    by_cases h1 : (0 : CHilbert d) ∈ projSphere ⁻¹' (unitarySphereAct U ⁻¹' s) <;>
      by_cases h2 : (0 : CHilbert d) ∈ projSphere ⁻¹' s <;>
      simp [h1, h2]
  · have hpre : (φ ∈ projSphere ⁻¹' (unitarySphereAct U ⁻¹' s)) ↔
        (matApply U.1 φ ∈ projSphere ⁻¹' s) := by
      simp [projSphere_unitary_matApply U hφ]
    by_cases hm : matApply U.1 φ ∈ projSphere ⁻¹' s
    · have hm' : φ ∈ projSphere ⁻¹' (unitarySphereAct U ⁻¹' s) := hpre.mpr hm
      rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, norm_unitary_matApply]
    · have hm' : φ ∉ projSphere ⁻¹' (unitarySphereAct U ⁻¹' s) := fun h => hm (hpre.mp h)
      rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]

private theorem sum_inner_orthonormalFrame_eq_trace {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℂ) (B : OrthonormalFrame d) :
    ∑ j : Fin d, inner ℂ (B j) (matApply A (B j)) = A.trace := by
  have hsum : ∑ j : Fin d, inner ℂ (B j) (matApply A (B j)) =
      ∑ a : Fin d, ∑ b : Fin d, A a b * (∑ j : Fin d, star ((B j).ofLp a) * (B j).ofLp b) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, matApply_ofLp, dotProduct, Matrix.mulVec]
    calc
      ∑ j : Fin d, ∑ a : Fin d, (∑ b : Fin d, A a b * (B j).ofLp b) * star ((B j).ofLp a)
          = ∑ a : Fin d, ∑ j : Fin d, ∑ b : Fin d,
              A a b * (star ((B j).ofLp a) * (B j).ofLp b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin d, ∑ b : Fin d, A a b * (∑ j : Fin d, star ((B j).ofLp a) * (B j).ofLp b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  rw [hsum]
  have hcomp : ∀ a b : Fin d,
      ∑ j : Fin d, star ((B j).ofLp a) * (B j).ofLp b = if a = b then 1 else 0 := by
    intro a b
    let ea : CHilbert d := EuclideanSpace.single a 1
    let eb : CHilbert d := EuclideanSpace.single b 1
    have hparseval' := B.sum_inner_mul_inner eb ea
    have hterm' : ∀ j : Fin d, inner ℂ eb (B j) * inner ℂ (B j) ea =
        star ((B j).ofLp a) * (B j).ofLp b := by
      intro j
      have h1 : inner ℂ eb (B j) = (B j).ofLp b := by
        simp [eb, EuclideanSpace.inner_single_left]
      have h2 : inner ℂ (B j) ea = star ((B j).ofLp a) := by
        simp [ea, EuclideanSpace.inner_single_right]
      rw [h1, h2, mul_comm]
    simp_rw [hterm'] at hparseval'
    rw [hparseval']
    by_cases hab : a = b
    · subst hab; simp [ea, eb]
    · have hba : b ≠ a := Ne.symm hab
      simp [ea, eb, hab, hba, EuclideanSpace.inner_single_left]
  simp_rw [hcomp]
  simp [Matrix.trace, Matrix.diag_apply]

/-- **Property (3)** for `gapMeasure`: Born-rule conditional wave-function heredity
`bornConditionalMeasure B (gapMeasure (ρ₁ ⊗ ρ₂)) = gapMeasure ρ₁`. -/
theorem bornConditionalMeasure_gapMeasure {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (ρ₁ : DensityMatrix d₁) (ρ₂ : DensityMatrix d₂) (B : OrthonormalFrame d₂) :
    bornConditionalMeasure B (gapMeasure (ρ₁.kron ρ₂)) = gapMeasure ρ₁ := by
  ext s hs
  let μj : Fin d₂ → Measure (UnitSphere d₁) := fun j =>
    ((gapMeasure (ρ₁.kron ρ₂)).withDensity
      (fun Ψ => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))).map
      (fun Ψ => projSphere (partialInnerRight (B j) Ψ.1))
  change (∑ j ∈ Finset.univ, μj j) s = gapMeasure ρ₁ s
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  have hw_nonneg : ∀ j : Fin d₂, 0 ≤ (inner ℂ (B j) (matApply ρ₂.mat (B j))).re := by
    intro j
    have heq : inner ℂ (B j) (matApply ρ₂.mat (B j)) =
        dotProduct (star (B j).ofLp) (ρ₂.mat.mulVec (B j).ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [heq]
    simpa using ρ₂.posSemidef.re_dotProduct_nonneg (B j).ofLp
  have hterm : ∀ j : Fin d₂,
      μj j s = ENNReal.ofReal ((inner ℂ (B j) (matApply ρ₂.mat (B j))).re) * gapMeasure ρ₁ s := by
    intro j
    set w := (inner ℂ (B j) (matApply ρ₂.mat (B j))).re
    have hmw : 0 ≤ w := hw_nonneg j
    let f_map : UnitSphere (d₁ * d₂) → UnitSphere d₁ :=
      fun Ψ => projSphere (partialInnerRight (B j) Ψ.1)
    have hm_map : Measurable f_map :=
      measurable_projSphere.comp ((measurable_partialInnerRight (B j)).comp
        continuous_subtype_val.measurable)
    have hmeas_w1 : Measurable (fun Φ : CHilbert (d₁ * d₂) => ENNReal.ofReal (‖Φ‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((continuous_norm (E := CHilbert (d₁ * d₂))).pow 2).measurable
    have hmeas_w2 : Measurable (fun Ψ : UnitSphere (d₁ * d₂) =>
        ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_norm.comp (continuous_partialInnerRight (B j))).comp
          continuous_subtype_val).pow 2).measurable
    have hmeas_g1 : Measurable (fun φ : CHilbert d₁ =>
        Set.indicator (projSphere ⁻¹' s) (fun u => ENNReal.ofReal (‖u‖ ^ 2)) φ) :=
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm (E := CHilbert d₁)).pow 2).measurable).indicator
        (hs.preimage measurable_projSphere)
    have hmeas_comp : Measurable (fun Φ : CHilbert (d₁ * d₂) =>
        Set.indicator (f_map ⁻¹' s)
          (fun Ψ : UnitSphere (d₁ * d₂) => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))
          (projSphere Φ)) :=
      (hmeas_w2.indicator (hs.preimage hm_map)).comp measurable_projSphere
    dsimp only [μj]
    change (Measure.map f_map _) s = _
    rw [Measure.map_apply hm_map hs, withDensity_apply _ (hs.preimage hm_map),
      ← lintegral_indicator (hs.preimage hm_map),
      gapMeasure, lintegral_map (hmeas_w2.indicator (hs.preimage hm_map)) measurable_projSphere,
      gaMeasure,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_w1 hmeas_comp]
    have hpull :
        ((fun Φ : CHilbert (d₁ * d₂) => ENNReal.ofReal (‖Φ‖ ^ 2)) *
          (fun Φ : CHilbert (d₁ * d₂) =>
            Set.indicator (f_map ⁻¹' s)
              (fun Ψ : UnitSphere (d₁ * d₂) => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))
              (projSphere Φ))) =
        fun Φ : CHilbert (d₁ * d₂) =>
          Set.indicator (projSphere ⁻¹' s) (fun u => ENNReal.ofReal (‖u‖ ^ 2))
            (partialInnerRight (B j) Φ) := by
      ext1 Φ
      simp only [Pi.mul_apply]
      by_cases hΦ : Φ = 0
      · subst hΦ
        have hp0 : partialInnerRight (d₁ := d₁) (B j) 0 = 0 := by ext i; simp [partialInnerRight]
        rw [hp0]
        by_cases hm : (0 : CHilbert d₁) ∈ projSphere ⁻¹' s <;> simp [hm]
      · have hlin : partialInnerRight (B j) (projSphere Φ : CHilbert (d₁ * d₂)) =
            (‖Φ‖⁻¹ : ℝ) • partialInnerRight (B j) Φ := by
          rw [projSphere_coe_of_ne_zero hΦ]
          ext i
          simp [partialInnerRight, Complex.real_smul, Finset.mul_sum, mul_left_comm]
        have hn_pos : 0 < ‖Φ‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hΦ)
        have hproj_eq : f_map (projSphere Φ) = projSphere (partialInnerRight (B j) Φ) := by
          dsimp only [f_map]
          rw [hlin, projSphere_smul_pos hn_pos]
        have hnorm_eq : ENNReal.ofReal (‖Φ‖ ^ 2) *
            ENNReal.ofReal (‖partialInnerRight (B j) (projSphere Φ : CHilbert (d₁ * d₂))‖ ^ 2) =
            ENNReal.ofReal (‖partialInnerRight (B j) Φ‖ ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), hlin, norm_smul, Real.norm_eq_abs,
            abs_of_pos hn_pos, mul_pow, ← mul_assoc, ← mul_pow,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hΦ), one_pow, one_mul]
        by_cases hmem : partialInnerRight (B j) Φ ∈ projSphere ⁻¹' s
        · have hmem' : projSphere Φ ∈ f_map ⁻¹' s := by
            simpa [Set.mem_preimage, hproj_eq] using hmem
          rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem, hnorm_eq]
        · have hmem' : projSphere Φ ∉ f_map ⁻¹' s := by
            simpa [Set.mem_preimage, hproj_eq] using hmem
          rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem, mul_zero]
    rw [hpull, ← lintegral_map hmeas_g1 (measurable_partialInnerRight (B j))]
    change ∫⁻ φ, _ ∂((complexGaussian (kronMatrix ρ₁.mat ρ₂.mat)).map (partialInnerRight (B j))) = _
    rw [complexGaussian_map_partialInnerRight ρ₁.posSemidef ρ₂.posSemidef (B j)]
    change ∫⁻ φ, _ ∂(complexGaussian (w • ρ₁.mat)) = _
    have hsw : w = (Real.sqrt w) ^ 2 := (Real.sq_sqrt hmw).symm
    conv_lhs => rw [hsw]
    rw [← complexGaussian_map_smul_nonneg ρ₁.posSemidef (Real.sqrt_nonneg w),
      lintegral_map hmeas_g1 (continuous_const_smul (Real.sqrt w)).measurable]
    have hscale : ∀ φ : CHilbert d₁,
        Set.indicator (projSphere ⁻¹' s) (fun u => ENNReal.ofReal (‖u‖ ^ 2))
          (Real.sqrt w • φ) =
        ENNReal.ofReal w *
          Set.indicator (projSphere ⁻¹' s) (fun u => ENNReal.ofReal (‖u‖ ^ 2)) φ := by
      intro φ
      rcases eq_or_lt_of_le hmw with hw0 | hw_pos
      · rw [← hw0]
        simp
      · have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
        have hpre : (Real.sqrt w • φ ∈ projSphere ⁻¹' s) ↔ (φ ∈ projSphere ⁻¹' s) := by
          simp [projSphere_smul_pos hsw_pos]
        by_cases hm : φ ∈ projSphere ⁻¹' s
        · have hm' : Real.sqrt w • φ ∈ projSphere ⁻¹' s := hpre.mpr hm
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm, norm_smul, Real.norm_eq_abs,
            abs_of_pos hsw_pos, mul_pow, Real.sq_sqrt hmw, ENNReal.ofReal_mul hmw]
        · have hm' : Real.sqrt w • φ ∉ projSphere ⁻¹' s := fun h => hm (hpre.mp h)
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, mul_zero]
    simp_rw [hscale]
    rw [lintegral_const_mul _ hmeas_g1, gapMeasure,
      Measure.map_apply measurable_projSphere hs, gaMeasure,
      withDensity_apply _ (hs.preimage measurable_projSphere),
      ← lintegral_indicator (hs.preimage measurable_projSphere)]
  simp_rw [hterm, ← Finset.sum_mul]
  have hw_sum : ∑ j : Fin d₂, ENNReal.ofReal ((inner ℂ (B j) (matApply ρ₂.mat (B j))).re) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw_nonneg j), ← Complex.re_sum,
      sum_inner_orthonormalFrame_eq_trace, ρ₂.trace_one, Complex.one_re, ENNReal.ofReal_one]
  rw [hw_sum, one_mul]

/-- **Main Existence & Non-Vacuity Theorem**: the Gaussian Adjusted Projected (Scrooge) measure
`gapMeasure` is a hereditary covariant family satisfying all three GLTZ axioms across all dimensions
`d ≥ 1`, all density operators, and all environment orthonormal bases. -/
theorem gapMeasure_isHereditaryCovariantFamily :
    IsHereditaryCovariantFamily (@gapMeasure) where
  isProb := fun _ρ => inferInstance
  first_moment := fun ρ i j => integral_coord_mul_star_gapMeasure ρ i j
  unitary_covariant := fun ρ U => gapMeasure_map_unitary ρ U
  hereditary := fun ρ₁ ρ₂ B => bornConditionalMeasure_gapMeasure ρ₁ ρ₂ B

/-! ## Dimension-free Powers–Størmer / Hilbert–Schmidt GAP continuity -/

/-- **Dimension-Free Powers–Størmer GAP Continuity Bound**:
For any `d ≥ 1`, any density operators `σ, ρ : DensityMatrix d`, and any `f : UnitSphere d → ℝ`
with `|f| ≤ 1` and `LipschitzWith 1 f`,
`|∫ f ∂GAP(σ) - ∫ f ∂GAP(ρ)| ≤ 4 * √(frobeniusNormSq (CFC.sqrt σ.mat - CFC.sqrt ρ.mat))`. -/
theorem abs_integral_gapMeasure_sub_le {d : ℕ} [NeZero d]
    (σ ρ : DensityMatrix d) {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ : UnitSphere d, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    |(∫ ψ, f ψ ∂(gapMeasure σ)) - (∫ ψ, f ψ ∂(gapMeasure ρ))| ≤
      4 * Real.sqrt (frobeniusNormSq (CFC.sqrt σ.mat - CFC.sqrt ρ.mat)) := by
  set Sσ := CFC.sqrt σ.mat
  set Sρ := CFC.sqrt ρ.mat
  set Δ : ℝ := Real.sqrt (frobeniusNormSq (Sσ - Sρ))
  have hΔ_nonneg : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_sq : Δ ^ 2 = frobeniusNormSq (Sσ - Sρ) :=
    Real.sq_sqrt (frobeniusNormSq_nonneg _)
  have hf_meas : Measurable f := hf_lip.continuous.measurable
  have hF_cont : Continuous (homogExt f) := continuous_homogExt_of_lipschitz hf_bdd hf_lip
  rw [integral_gapMeasure_eq_homogExt σ hf_meas, integral_gapMeasure_eq_homogExt ρ hf_meas,
    complexGaussian, complexGaussian,
    integral_map (measurable_matApply Sσ).aemeasurable hF_cont.aestronglyMeasurable,
    integral_map (measurable_matApply Sρ).aemeasurable hF_cont.aestronglyMeasurable]
  have hint_F : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      Integrable (fun z : CHilbert d => homogExt f (matApply M z)) (stdComplexGaussian d) := by
    intro M
    refine (integrable_norm_matApply_sq_stdComplexGaussian M).mono'
      (hF_cont.comp (continuous_matApply M)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      ‖matApply M z‖ ^ 2 * |f (projSphere (matApply M z))|
          ≤ ‖matApply M z‖ ^ 2 * 1 := by gcongr; exact hf_bdd _
      _ = ‖matApply M z‖ ^ 2 := mul_one _
  rw [← integral_sub (hint_F Sσ) (hint_F Sρ)]
  have hsub_mat : ∀ z : CHilbert d, matApply Sσ z - matApply Sρ z = matApply (Sσ - Sρ) z := by
    intro z; ext i; simp [matApply, Matrix.sub_mulVec]
  rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
  · have hdiff0 : frobeniusNormSq (Sσ - Sρ) = 0 := by
      rw [← hΔ_sq, ← hΔ0]; ring
    have hentry : Sσ = Sρ := by
      ext i j
      have hsum0 : ∑ a : Fin d, ∑ b : Fin d, ‖(Sσ - Sρ) a b‖ ^ 2 = 0 := hdiff0
      have hrow0 : ∑ b : Fin d, ‖(Sσ - Sρ) i b‖ ^ 2 = 0 :=
        le_antisymm
          (le_trans (Finset.single_le_sum (fun a _ =>
            Finset.sum_nonneg fun b _ => sq_nonneg ‖(Sσ - Sρ) a b‖) (Finset.mem_univ i)) hsum0.le)
          (Finset.sum_nonneg fun b _ => sq_nonneg _)
      have hij0 : ‖(Sσ - Sρ) i j‖ ^ 2 = 0 :=
        le_antisymm
          (le_trans (Finset.single_le_sum (fun b _ => sq_nonneg ‖(Sσ - Sρ) i b‖)
            (Finset.mem_univ j)) hrow0.le)
          (sq_nonneg _)
      have hn0 : ‖(Sσ - Sρ) i j‖ = 0 := sq_eq_zero_iff.mp hij0
      exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
    rw [← hΔ0, hentry]
    simp
  · have htrσ : frobeniusNormSq Sσ = 1 := by
      rw [frobeniusNormSq_cfc_sqrt_eq_trace_re σ.posSemidef, σ.trace_one, Complex.one_re]
    have htrρ : frobeniusNormSq Sρ = 1 := by
      rw [frobeniusNormSq_cfc_sqrt_eq_trace_re ρ.posSemidef, ρ.trace_one, Complex.one_re]
    let g1 : CHilbert d → ℝ := fun z => (Δ / 2) * ‖matApply Sσ z‖ ^ 2
    let g2 : CHilbert d → ℝ := fun z => (3 * Δ / 2) * ‖matApply Sρ z‖ ^ 2
    let g3 : CHilbert d → ℝ := fun z => (2 / Δ) * ‖matApply (Sσ - Sρ) z‖ ^ 2
    let g : CHilbert d → ℝ := fun z => (g1 z + g2 z) + g3 z
    have hg1 : Integrable g1 (stdComplexGaussian d) :=
      (integrable_norm_matApply_sq_stdComplexGaussian Sσ).const_mul (Δ / 2)
    have hg2 : Integrable g2 (stdComplexGaussian d) :=
      (integrable_norm_matApply_sq_stdComplexGaussian Sρ).const_mul (3 * Δ / 2)
    have hg3 : Integrable g3 (stdComplexGaussian d) :=
      (integrable_norm_matApply_sq_stdComplexGaussian (Sσ - Sρ)).const_mul (2 / Δ)
    have hint_g : Integrable g (stdComplexGaussian d) := (hg1.add hg2).add hg3
    have hpt : ∀ z : CHilbert d,
        |homogExt f (matApply Sσ z) - homogExt f (matApply Sρ z)| ≤ g z := by
      intro z
      have hlip_z := abs_homogExt_sub_le hf_bdd hf_lip (matApply Sσ z) (matApply Sρ z)
      rw [hsub_mat z] at hlip_z
      set x := ‖matApply Sσ z‖
      set y := ‖matApply Sρ z‖
      set w := ‖matApply (Sσ - Sρ) z‖
      have ham1 : x * w ≤ (Δ / 2) * x ^ 2 + (1 / (2 * Δ)) * w ^ 2 := by
        have hsq : 0 ≤ (Δ * x - w) ^ 2 := sq_nonneg _
        have hpos2 : 0 < 2 * Δ := by positivity
        have : (Δ / 2) * x ^ 2 + (1 / (2 * Δ)) * w ^ 2 - x * w =
            (Δ * x - w) ^ 2 / (2 * Δ) := by
          field_simp [hΔ_pos.ne']
          ring
        linarith [div_nonneg hsq hpos2.le]
      have ham2 : y * w ≤ (Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * w ^ 2 := by
        have hsq : 0 ≤ (Δ * y - w) ^ 2 := sq_nonneg _
        have hpos2 : 0 < 2 * Δ := by positivity
        have : (Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * w ^ 2 - y * w =
            (Δ * y - w) ^ 2 / (2 * Δ) := by
          field_simp [hΔ_pos.ne']
          ring
        linarith [div_nonneg hsq hpos2.le]
      dsimp only [g, g1, g2, g3]
      calc
        |homogExt f (matApply Sσ z) - homogExt f (matApply Sρ z)|
            ≤ (x + 3 * y) * w := hlip_z
        _ = x * w + 3 * (y * w) := by ring
        _ ≤ ((Δ / 2) * x ^ 2 + (1 / (2 * Δ)) * w ^ 2) +
              3 * ((Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * w ^ 2) := by linarith
        _ = ((Δ / 2) * x ^ 2 + (3 * Δ / 2) * y ^ 2) + (2 / Δ) * w ^ 2 := by
              field_simp [hΔ_pos.ne']; ring
    have hg_int_eq : ∫ z, g z ∂(stdComplexGaussian d) = 4 * Δ := by
      change ∫ z, ((g1 + g2) z + g3 z) ∂(stdComplexGaussian d) = 4 * Δ
      rw [integral_add (hg1.add hg2) hg3]
      change (∫ z, (g1 z + g2 z) ∂(stdComplexGaussian d)) + ∫ z, g3 z ∂(stdComplexGaussian d) =
        4 * Δ
      rw [integral_add hg1 hg2]
      dsimp only [g1, g2, g3]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_norm_matApply_sq_stdComplexGaussian,
        integral_norm_matApply_sq_stdComplexGaussian,
        integral_norm_matApply_sq_stdComplexGaussian,
        htrσ, htrρ, ← hΔ_sq]
      field_simp [hΔ_pos.ne']
      ring
    calc
      |∫ z, (homogExt f (matApply Sσ z) - homogExt f (matApply Sρ z)) ∂(stdComplexGaussian d)|
          ≤ ∫ z, |homogExt f (matApply Sσ z) - homogExt f (matApply Sρ z)|
              ∂(stdComplexGaussian d) := abs_integral_le_integral_abs
      _ ≤ ∫ z, g z ∂(stdComplexGaussian d) :=
            integral_mono ((hint_F Sσ).sub (hint_F Sρ)).abs hint_g hpt
      _ = 4 * Δ := hg_int_eq

/-- Explicit square-root formula for diagonal positive semidefinite matrices:
`CFC.sqrt (diagMat p) = diagMat (fun a => √(p a))`. -/
theorem cfc_sqrt_diagMat {d : ℕ} {p : Fin d → ℝ} (hp : ∀ a, 0 ≤ p a) :
    CFC.sqrt (diagMat p) = diagMat (fun a => Real.sqrt (p a)) := by
  refine CFC.sqrt_eq_iff (diagMat p) (diagMat (fun a => Real.sqrt (p a)))
    (posSemidef_diagMat hp).nonneg
    (posSemidef_diagMat (fun a => Real.sqrt_nonneg (p a))).nonneg |>.mpr ?_
  ext i j
  simp only [diagMat, Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      norm_cast
      rw [← sq, Real.sq_sqrt (hp i)]
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [Ne.symm hki]

/-- **Diagonal Hellinger / `ℓ¹` GAP Continuity Bound**:
For diagonal density matrices `diag q` and `diag p` and any `1`-Lipschitz `[-1, 1]`-valued `f`,
`|∫ f ∂GAP(diag q) - ∫ f ∂GAP(diag p)| ≤ 4 * √(∑_a (√(q_a) - √(p_a))²) ≤ 4 * √(∑_a |q_a - p_a|)`. -/
theorem abs_integral_gapMeasure_diag_sub_le {d : ℕ} [NeZero d]
    {q p : Fin d → ℝ} (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ : UnitSphere d, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    |(∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag q hq_nn hq_sum))) -
      (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))| ≤
      4 * Real.sqrt (∑ a : Fin d, (Real.sqrt (q a) - Real.sqrt (p a)) ^ 2) := by
  have h1 := abs_integral_gapMeasure_sub_le
    (DensityMatrix.diag q hq_nn hq_sum) (DensityMatrix.diag p hp_nn hp_sum) hf_bdd hf_lip
  have hfrob : frobeniusNormSq
      (CFC.sqrt (DensityMatrix.diag q hq_nn hq_sum).mat -
        CFC.sqrt (DensityMatrix.diag p hp_nn hp_sum).mat) =
      ∑ a : Fin d, (Real.sqrt (q a) - Real.sqrt (p a)) ^ 2 := by
    change frobeniusNormSq (CFC.sqrt (diagMat q) - CFC.sqrt (diagMat p)) = _
    rw [cfc_sqrt_diagMat hq_nn, cfc_sqrt_diagMat hp_nn, frobeniusNormSq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [diagMat, Matrix.sub_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro j _ hji
      simp [diagMat, Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rwa [hfrob] at h1

theorem abs_integral_gapMeasure_diag_sub_le_l1 {d : ℕ} [NeZero d]
    {q p : Fin d → ℝ} (hq_nn : ∀ a, 0 ≤ q a) (hq_sum : ∑ a, q a = 1)
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ : UnitSphere d, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    |(∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag q hq_nn hq_sum))) -
      (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))| ≤
      4 * Real.sqrt (∑ a : Fin d, |q a - p a|) := by
  refine (abs_integral_gapMeasure_diag_sub_le hq_nn hq_sum hp_nn hp_sum hf_bdd hf_lip).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  refine Finset.sum_le_sum fun a _ => ?_
  have hsq : (Real.sqrt (q a) - Real.sqrt (p a)) ^ 2 ≤ |q a - p a| := by
    rcases le_total (p a) (q a) with hpq | hqp
    · have hs : Real.sqrt (p a) ≤ Real.sqrt (q a) := Real.sqrt_le_sqrt hpq
      rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
      have hprod : (Real.sqrt (q a) - Real.sqrt (p a)) ^ 2 ≤
          (Real.sqrt (q a) - Real.sqrt (p a)) * (Real.sqrt (q a) + Real.sqrt (p a)) := by
        have : 0 ≤ Real.sqrt (q a) - Real.sqrt (p a) := sub_nonneg.mpr hs
        have : 0 ≤ Real.sqrt (p a) := Real.sqrt_nonneg _
        nlinarith
      have hdiff : (Real.sqrt (q a) - Real.sqrt (p a)) * (Real.sqrt (q a) + Real.sqrt (p a)) =
          q a - p a := by
        nlinarith [Real.sq_sqrt (hq_nn a), Real.sq_sqrt (hp_nn a)]
      linarith
    · have hs : Real.sqrt (q a) ≤ Real.sqrt (p a) := Real.sqrt_le_sqrt hqp
      rw [← abs_neg (q a - p a), neg_sub, abs_of_nonneg (sub_nonneg.mpr hqp)]
      have hprod : (Real.sqrt (q a) - Real.sqrt (p a)) ^ 2 ≤
          (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) := by
        have : 0 ≤ Real.sqrt (p a) - Real.sqrt (q a) := sub_nonneg.mpr hs
        have : 0 ≤ Real.sqrt (q a) := Real.sqrt_nonneg _
        nlinarith
      have hdiff : (Real.sqrt (p a) - Real.sqrt (q a)) * (Real.sqrt (p a) + Real.sqrt (q a)) =
          p a - q a := by
        nlinarith [Real.sq_sqrt (hq_nn a), Real.sq_sqrt (hp_nn a)]
      linarith
  exact hsq

/-! ## Bounded-Lipschitz Measure Extensionality -/

/-- Two finite Borel measures on any pseudo-metric space that assign equal integrals to every
`1`-Lipschitz function bounded in `[-1, 1]` are identical. -/
theorem measure_ext_of_bounded_lipschitz {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ₁ μ₂ : Measure Ω} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h : ∀ f : Ω → ℝ, (∀ x, |f x| ≤ 1) → LipschitzWith 1 f →
      ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  have hclosed : ∀ {F : Set Ω}, IsClosed F → μ₁ F = μ₂ F := by
    intro F hF
    let δs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hδ_pos : ∀ n : ℕ, 0 < δs n := fun _ => Nat.one_div_pos_of_nat
    have hδ_le1 : ∀ n : ℕ, δs n ≤ 1 := by
      intro n
      dsimp only [δs]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlim₁ := tendsto_integral_thickenedIndicator_of_isClosed μ₁ hF hδ_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim₂ := tendsto_integral_thickenedIndicator_of_isClosed μ₂ hF hδ_pos
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq_n : ∀ n : ℕ,
        ∫ ω, (thickenedIndicator (hδ_pos n) F ω : ℝ) ∂μ₁ =
          ∫ ω, (thickenedIndicator (hδ_pos n) F ω : ℝ) ∂μ₂ := by
      intro n
      let g : Ω → ℝ := fun ω => δs n * (thickenedIndicator (hδ_pos n) F ω : ℝ)
      have hg_bdd : ∀ ω : Ω, |g ω| ≤ 1 := by
        intro ω
        dsimp only [g]
        have hnn : 0 ≤ δs n * (thickenedIndicator (hδ_pos n) F ω : ℝ) :=
          mul_nonneg (hδ_pos n).le (NNReal.coe_nonneg _)
        rw [abs_of_nonneg hnn]
        have hle1 : (thickenedIndicator (hδ_pos n) F ω : ℝ) ≤ 1 := by
          exact_mod_cast thickenedIndicator_le_one (hδ_pos n) F ω
        calc
          δs n * (thickenedIndicator (hδ_pos n) F ω : ℝ) ≤ 1 * 1 :=
            mul_le_mul (hδ_le1 n) hle1 (NNReal.coe_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hg_lip : LipschitzWith 1 g := by
        refine LipschitzWith.of_dist_le_mul fun x y => ?_
        dsimp only [g]
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (hδ_pos n)]
        have hlip0 := (lipschitzWith_thickenedIndicator (hδ_pos n) F).dist_le_mul x y
        rw [NNReal.dist_eq, NNReal.coe_inv, Real.coe_toNNReal _ (hδ_pos n).le] at hlip0
        calc
          δs n * |(thickenedIndicator (hδ_pos n) F x : ℝ) -
              (thickenedIndicator (hδ_pos n) F y : ℝ)|
              ≤ δs n * ((δs n)⁻¹ * dist x y) :=
                mul_le_mul_of_nonneg_left hlip0 (hδ_pos n).le
          _ = dist x y := by
                rw [← mul_assoc, mul_inv_cancel₀ (hδ_pos n).ne', one_mul]
      have hint_eq := h g hg_bdd hg_lip
      dsimp only [g] at hint_eq
      rw [integral_const_mul, integral_const_mul] at hint_eq
      exact mul_left_cancel₀ (hδ_pos n).ne' hint_eq
    simp_rw [heq_n] at hlim₁
    have hreal_eq : μ₁.real F = μ₂.real F := tendsto_nhds_unique hlim₁ hlim₂
    rw [Measure.real_def, Measure.real_def] at hreal_eq
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ F) (measure_ne_top μ₂ F)).mp hreal_eq
  apply ext_of_generate_finite _ ?_ isPiSystem_isClosed
  · exact fun F hF => hclosed hF
  · exact hclosed isClosed_univ
  · rw [BorelSpace.measurable_eq (α := Ω), borel_eq_generateFrom_isClosed]

/-- Specialization of `measure_ext_of_bounded_lipschitz` to `UnitSphere d`. -/
theorem unitSphere_measure_ext_of_lipschitz {d : ℕ}
    {μ₁ μ₂ : Measure (UnitSphere d)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ f : UnitSphere d → ℝ, (∀ ψ, |f ψ| ≤ 1) → LipschitzWith 1 f →
      ∫ ψ, f ψ ∂μ₁ = ∫ ψ, f ψ ∂μ₂) :
    μ₁ = μ₂ :=
  measure_ext_of_bounded_lipschitz h

end TruthMines.GapMeasureUniqueness

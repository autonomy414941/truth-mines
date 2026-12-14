/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.GapMeasureUniqueness.TensorPowerFibers

/-!
# Finite-Dimensional Self-Copy DFT Characterization and Non-Asymptotic Coupling for GAP Measures

This module establishes the non-asymptotic finite-copy coupling bounds that power our three-error
uniform quantitative stability theorem (`QuantitativeStability.lean`), and deduces as a zero-error
special case the exact characterization of finite-dimensional GAP (Scrooge) measures (`ℂ^d`, `d ≥ 1`)
without any continuity hypothesis on `ρ ↦ μ(ρ)` (Goldstein, Lebowitz, Tumulka, and Zanghì,
*J. Stat. Phys.* **125**, 1193–1221, 2006, §6.2 / §8.2; Tumulka, *Rep. Math. Phys.* **86**,
303–313, 2020; Agote and Roncaglia, `arXiv:2611.36309`, 2026; Nistal, `aiXiv:2612.04111`, 2026):

* **Quantitative Near-Pure Scalar-Phase Bound & Exact Pure-State Uniqueness**
  (`abs_integral_sub_pure_gapMeasure_le`, `eq_gapMeasure_of_pure_diag`): scalar phase unitaries
  `e^{iθ} I_d` commute with every density matrix, forcing any probability measure with approximate
  first moment and scalar-phase covariance near a pure state to be close to `gapMeasure`, and
  forcing exact equality on all pure states from Properties (1) and (2) alone.
* **Non-Asymptotic Finite-`m` Self-Copy DFT Product-Basis Coupling Bound**
  (`abs_integral_sub_gapMeasure_of_dft_heredity_le`): for any diagonal density matrix `diag p` and
  any `(m + 1)`-copy homogeneous DFT product basis `dftProdFrame d m`, averaging over
  block-diagonal unitaries on the inhabited histogram fibers `Fiber d m w`, coupling normalized
  fiber directions to unnormalized complex Gaussians, and bounding multinomial empirical-frequency
  fluctuations yields an explicit non-asymptotic bound on `|∫ f ∂μ - ∫ f ∂GAP(diag p)|` allowing
  simultaneous errors in all three postulates.
* **Finite-Dimensional Self-Copy DFT Characterization Without Continuity**
  (`eq_gapMeasure_of_isSelfCopyDFTHereditaryCovariantFamily`,
  `eq_gapMeasure_of_isHereditaryCovariantFamily`,
  `isSelfCopyDFTHereditaryCovariantFamily_iff_eq_gapMeasure`,
  `isHereditaryCovariantFamily_iff_eq_gapMeasure`): across all finite dimensions `d ≥ 1` and all
  `ρ : DensityMatrix d` (with no continuity assumption on `ρ ↦ μ(ρ)`), `GAP` is uniquely
  determined even when Born-rule heredity is tested **solely** on homogeneous self-copies
  `ρ ⊗ ρ^{⊗(m+1)}` in the single fixed canonical DFT product basis `dftProdFrame d m`
  (`IsSelfCopyDFTHereditaryCovariantFamily`, using no independent bath states `ρ₂ ≠ ρ`). For fixed
  state-independent bath test collections and separable spaces, see Nistal (`aiXiv:2612.04111`,
  Theorems 1–2).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset Filter
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal Topology

namespace TruthMines.GapMeasureUniqueness

/-! ## Part A: Concave Square-Root Integral Bound and `bornTestFun` Regularity -/

instance instSecondCountableTopologyCMatrix {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] :
    SecondCountableTopology (Matrix ι₁ ι₂ ℂ) :=
  inferInstanceAs (SecondCountableTopology (ι₁ → ι₂ → ℂ))

instance instSecondCountableTopologyUnitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Elementary Jensen inequality for `Real.sqrt` on any probability space:
`∫ ω, √(g ω) ∂ν ≤ √(∫ ω, g ω ∂ν)` for nonnegative integrable `g`. -/
theorem integral_sqrt_le_sqrt_integral {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {g : Ω → ℝ}
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g ν) :
    ∫ ω, Real.sqrt (g ω) ∂ν ≤ Real.sqrt (∫ ω, g ω ∂ν) := by
  have hint_sqrt : Integrable (fun ω => Real.sqrt (g ω)) ν := by
    refine (hg_int.add (integrable_const 1)).mono'
      (Real.continuous_sqrt.measurable.comp_aemeasurable hg_int.1.aemeasurable).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : 0 ≤ (Real.sqrt (g ω) - 1) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hg_nn ω), Real.sqrt_nonneg (g ω)]
  set M : ℝ := ∫ ω, g ω ∂ν
  have hM_nn : 0 ≤ M := integral_nonneg hg_nn
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · have hae0 : g =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg hg_nn hg_int).mp hM0.symm
    have hae_sqrt0 : (fun ω => Real.sqrt (g ω)) =ᵐ[ν] 0 := by
      filter_upwards [hae0] with ω hω
      simp at hω ⊢
      rw [hω, Real.sqrt_zero]
    rw [← hM0, Real.sqrt_zero, integral_congr_ae hae_sqrt0]
    simp
  · have hsM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
    have hpt : ∀ ω, Real.sqrt (g ω) ≤ (Real.sqrt M / 2) + g ω / (2 * Real.sqrt M) := by
      intro ω
      have hsq : 0 ≤ (Real.sqrt (g ω) - Real.sqrt M) ^ 2 := sq_nonneg _
      have hdiff : (Real.sqrt M / 2) + g ω / (2 * Real.sqrt M) - Real.sqrt (g ω) =
          (Real.sqrt (g ω) - Real.sqrt M) ^ 2 / (2 * Real.sqrt M) := by
        field_simp [hsM_pos.ne']
        nlinarith [Real.sq_sqrt (hg_nn ω), Real.sq_sqrt hM_nn]
      have hpos2 : 0 < 2 * Real.sqrt M := by positivity
      linarith [div_nonneg hsq hpos2.le]
    calc
      ∫ ω, Real.sqrt (g ω) ∂ν
          ≤ ∫ ω, ((Real.sqrt M / 2) + g ω / (2 * Real.sqrt M)) ∂ν :=
            integral_mono hint_sqrt ((integrable_const _).add (hg_int.div_const _)) hpt
      _ = (Real.sqrt M / 2) + M / (2 * Real.sqrt M) := by
            rw [integral_add (integrable_const _) (hg_int.div_const _), integral_const,
              integral_div]
            simp [M]
      _ = Real.sqrt M := by
            field_simp [hsM_pos.ne']
            nlinarith [Real.sq_sqrt hM_nn]

/-- Born-conditional test functional on `ℂ^{d₁ d₂}`:
`bornVecFun B f Φ = ∑ j : Fin d₂, homogExt f (partialInnerRight (B j) Φ)`. -/
noncomputable def bornVecFun {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) (f : UnitSphere d₁ → ℝ) (Φ : CHilbert (d₁ * d₂)) : ℝ :=
  ∑ j : Fin d₂, homogExt f (partialInnerRight (B j) Φ)

/-- Restriction of `bornVecFun B f` to the bipartite unit sphere `𝕊(ℂ^{d₁ d₂})`. -/
noncomputable def bornTestFun {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) (f : UnitSphere d₁ → ℝ) (Ψ : UnitSphere (d₁ * d₂)) : ℝ :=
  bornVecFun B f Ψ.1

theorem abs_bornVecFun_le_norm_sq {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (Φ : CHilbert (d₁ * d₂)) :
    |bornVecFun B f Φ| ≤ ‖Φ‖ ^ 2 := by
  calc
    |bornVecFun B f Φ|
        ≤ ∑ j : Fin d₂, |homogExt f (partialInnerRight (B j) Φ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d₂, ‖partialInnerRight (B j) Φ‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc
            ‖partialInnerRight (B j) Φ‖ ^ 2 * |f (projSphere (partialInnerRight (B j) Φ))|
                ≤ ‖partialInnerRight (B j) Φ‖ ^ 2 * 1 := by gcongr; exact hf_bdd _
            _ = ‖partialInnerRight (B j) Φ‖ ^ 2 := mul_one _
    _ = ‖Φ‖ ^ 2 := sum_norm_sq_partialInnerRight B Φ

theorem abs_bornTestFun_le_one {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (Ψ : UnitSphere (d₁ * d₂)) :
    |bornTestFun B f Ψ| ≤ 1 := by
  have h := abs_bornVecFun_le_norm_sq B hf_bdd Ψ.1
  rwa [mem_sphere_zero_iff_norm.mp Ψ.2, one_pow] at h

/-- **Dimension-Free Quadratic-Lipschitz Bound for `bornVecFun`**:
For any `B : OrthonormalFrame d₂`, any `1`-Lipschitz `[-1, 1]`-valued `f`, and **all** vectors
`Φ₁, Φ₂ ∈ ℂ^{d₁ d₂}`,
`|bornVecFun B f Φ₁ - bornVecFun B f Φ₂| ≤ (‖Φ₁‖ + 3 * ‖Φ₂‖) * ‖Φ₁ - Φ₂‖`. -/
theorem abs_bornVecFun_sub_le {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f)
    (Φ₁ Φ₂ : CHilbert (d₁ * d₂)) :
    |bornVecFun B f Φ₁ - bornVecFun B f Φ₂| ≤ (‖Φ₁‖ + 3 * ‖Φ₂‖) * ‖Φ₁ - Φ₂‖ := by
  have hsub_lin : ∀ j : Fin d₂,
      partialInnerRight (B j) Φ₁ - partialInnerRight (B j) Φ₂ =
        partialInnerRight (B j) (Φ₁ - Φ₂) := by
    intro j; ext i
    simp [partialInnerRight, Finset.sum_sub_distrib, mul_sub]
  have hcs : ∀ Φ : CHilbert (d₁ * d₂),
      ∑ j : Fin d₂, ‖partialInnerRight (B j) Φ‖ * ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖ ≤
        ‖Φ‖ * ‖Φ₁ - Φ₂‖ := by
    intro Φ
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : Fin d₂ => ‖partialInnerRight (B j) Φ‖)
      (fun j : Fin d₂ => ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖)
    rw [sum_norm_sq_partialInnerRight, sum_norm_sq_partialInnerRight, ← mul_pow] at hsq
    have hnn1 : 0 ≤ ∑ j : Fin d₂,
        ‖partialInnerRight (B j) Φ‖ * ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖ :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ ‖Φ‖ * ‖Φ₁ - Φ₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith
  dsimp only [bornVecFun]
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin d₂, (homogExt f (partialInnerRight (B j) Φ₁) -
        homogExt f (partialInnerRight (B j) Φ₂))|
        ≤ ∑ j : Fin d₂, |homogExt f (partialInnerRight (B j) Φ₁) -
            homogExt f (partialInnerRight (B j) Φ₂)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin d₂,
          (‖partialInnerRight (B j) Φ₁‖ + 3 * ‖partialInnerRight (B j) Φ₂‖) *
            ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h := abs_homogExt_sub_le hf_bdd hf_lip
            (partialInnerRight (B j) Φ₁) (partialInnerRight (B j) Φ₂)
          rwa [hsub_lin j] at h
    _ = (∑ j : Fin d₂, ‖partialInnerRight (B j) Φ₁‖ * ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖) +
          3 * (∑ j : Fin d₂,
            ‖partialInnerRight (B j) Φ₂‖ * ‖partialInnerRight (B j) (Φ₁ - Φ₂)‖) := by
          simp_rw [add_mul, mul_assoc]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ ‖Φ₁‖ * ‖Φ₁ - Φ₂‖ + 3 * (‖Φ₂‖ * ‖Φ₁ - Φ₂‖) := by
          linarith [hcs Φ₁, hcs Φ₂]
    _ = (‖Φ₁‖ + 3 * ‖Φ₂‖) * ‖Φ₁ - Φ₂‖ := by ring

theorem lipschitzWith_four_bornTestFun {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    LipschitzWith 4 (bornTestFun B f) := by
  refine LipschitzWith.of_dist_le_mul fun Ψ₁ Ψ₂ => ?_
  rw [Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
  dsimp only [bornTestFun]
  have h := abs_bornVecFun_sub_le B hf_bdd hf_lip Ψ₁.1 Ψ₂.1
  rw [mem_sphere_zero_iff_norm.mp Ψ₁.2, mem_sphere_zero_iff_norm.mp Ψ₂.2] at h
  exact_mod_cast (by linarith : |bornVecFun B f Ψ₁.1 - bornVecFun B f Ψ₂.1| ≤ 4 * ‖Ψ₁.1 - Ψ₂.1‖)

theorem continuous_bornVecFun {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    Continuous (bornVecFun B f) :=
  continuous_finsetSum Finset.univ fun j _ =>
    (continuous_homogExt_of_lipschitz hf_bdd hf_lip).comp (continuous_partialInnerRight (B j))

theorem continuous_bornTestFun {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) {f : UnitSphere d₁ → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    Continuous (bornTestFun B f) :=
  (lipschitzWith_four_bornTestFun B hf_bdd hf_lip).continuous

/-! ## Part B: Scalar-Phase Averaging and Pure / Near-Pure State Uniqueness -/

/-- Scalar unitary matrix `(u 0 0) • I_d ∈ U(d)` induced by `u ∈ U(Fin 1)`. -/
def scalarUnitary (d : ℕ) (u : Matrix.unitaryGroup (Fin 1) ℂ) : UnitaryMat d :=
  ⟨(u.1 0 0) • (1 : Matrix (Fin d) (Fin d) ℂ), by
    have hu : u.1 * u.1ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp u.2)
    have h00 := congr_fun (congr_fun hu 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h00
    rw [Matrix.mem_unitaryGroup_iff]
    change ((u.1 0 0) • (1 : Matrix (Fin d) (Fin d) ℂ)) *
        ((u.1 0 0) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
      smul_smul, h00, one_smul]⟩

@[fun_prop]
theorem continuous_scalarUnitary (d : ℕ) : Continuous (scalarUnitary d) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hu00 : Continuous (fun u : Matrix.unitaryGroup (Fin 1) ℂ => u.1 0 0) :=
    (continuous_apply (0 : Fin 1)).comp ((continuous_apply (0 : Fin 1)).comp
      (continuous_subtype_val (p := fun M : Matrix (Fin 1) (Fin 1) ℂ =>
        M ∈ Matrix.unitaryGroup (Fin 1) ℂ)))
  dsimp only [scalarUnitary, Matrix.smul_apply, smul_eq_mul]
  exact hu00.mul continuous_const

/-- Scalar phase unitaries commute with **every** density matrix: `ρ.conj (scalarUnitary d u) = ρ`. -/
theorem conj_scalarUnitary {d : ℕ} (ρ : DensityMatrix d)
    (u : Matrix.unitaryGroup (Fin 1) ℂ) :
    ρ.conj (scalarUnitary d u) = ρ := by
  have hu : u.1 * u.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp u.2)
  have h00 := congr_fun (congr_fun hu 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq] at h00
  ext1
  change ((u.1 0 0) • (1 : Matrix (Fin d) (Fin d) ℂ)) * ρ.mat *
      ((u.1 0 0) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ = ρ.mat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm (star (u.1 0 0)) (u.1 0 0), h00,
    one_smul]

/-- Isometric embedding of `𝕊(ℂ^1)` into the `a₀`-th coordinate axis of `𝕊(ℂ^d)`. -/
noncomputable def embedCoordSphere {d : ℕ} (a₀ : Fin d)
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) : UnitSphere d :=
  ⟨EuclideanSpace.single a₀ (w.1.ofLp 0), by
    have hw : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    have hw0 : ‖w.1.ofLp 0‖ = 1 := by
      have hsq : ‖w.1‖ ^ 2 = ‖w.1.ofLp 0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      rw [hw, one_pow] at hsq
      nlinarith [norm_nonneg (w.1.ofLp 0)]
    simp [hw0]⟩

@[fun_prop]
theorem continuous_embedCoordSphere {d : ℕ} (a₀ : Fin d) :
    Continuous (embedCoordSphere a₀) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun b => ?_)
  by_cases hb : b = a₀
  · subst hb
    simp only [Pi.single_eq_same]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℂ) 0).comp continuous_subtype_val
  · simp only [Pi.single_eq_of_ne hb]
    exact continuous_const

/-- Phase alignment of the `a₀`-th coordinate of `ψ ∈ 𝕊(ℂ^d)` into `𝕊(ℂ^1)`. -/
noncomputable def pureCoordAlign {d : ℕ} (a₀ : Fin d) (ψ : UnitSphere d) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1 :=
  if hz : ψ.1.ofLp a₀ = 0 then
    ⟨EuclideanSpace.single 0 1, by simp⟩
  else
    ⟨WithLp.toLp 2 (fun _ : Fin 1 => ψ.1.ofLp a₀ / (‖ψ.1.ofLp a₀‖ : ℂ)), by
      rw [mem_sphere_zero_iff_norm]
      have h1 : ‖ψ.1.ofLp a₀ / (‖ψ.1.ofLp a₀‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz)]
      have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => ψ.1.ofLp a₀ / (‖ψ.1.ofLp a₀‖ : ℂ))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, PiLp.toLp_apply, h1, one_pow]
      nlinarith [norm_nonneg
        (WithLp.toLp 2 (fun _ : Fin 1 => ψ.1.ofLp a₀ / (‖ψ.1.ofLp a₀‖ : ℂ)))]⟩

theorem unitarySphereAct_scalarUnitary_embedCoord {d : ℕ} (a₀ : Fin d)
    (u : Matrix.unitaryGroup (Fin 1) ℂ)
    (w : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1) :
    unitarySphereAct (scalarUnitary d u) (embedCoordSphere a₀ w) =
      embedCoordSphere a₀ (genUnitarySphereAct u w) := by
  ext b
  simp only [unitarySphereAct_coe, scalarUnitary, matApply_ofLp, embedCoordSphere,
    genUnitarySphereAct, genMatApply_ofLp, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  by_cases hb : b = a₀
  · subst hb; simp
  · simp [hb]

theorem dist_unitarySphereAct_embedCoord_pureCoordAlign_le {d : ℕ} (a₀ : Fin d)
    (u : Matrix.unitaryGroup (Fin 1) ℂ) (ψ : UnitSphere d) :
    dist (unitarySphereAct (scalarUnitary d u) ψ)
      (embedCoordSphere a₀ (genUnitarySphereAct u (pureCoordAlign a₀ ψ))) ≤
      Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) := by
  rw [← unitarySphereAct_scalarUnitary_embedCoord, Subtype.dist_eq, dist_eq_norm]
  have hiso : ‖(unitarySphereAct (scalarUnitary d u) ψ).1 -
      (unitarySphereAct (scalarUnitary d u) (embedCoordSphere a₀ (pureCoordAlign a₀ ψ))).1‖ =
      ‖ψ.1 - (embedCoordSphere a₀ (pureCoordAlign a₀ ψ)).1‖ := by
    have hsub : (unitarySphereAct (scalarUnitary d u) ψ).1 -
        (unitarySphereAct (scalarUnitary d u) (embedCoordSphere a₀ (pureCoordAlign a₀ ψ))).1 =
        matApply (scalarUnitary d u).1 (ψ.1 - (embedCoordSphere a₀ (pureCoordAlign a₀ ψ)).1) := by
      ext b; simp [matApply, Matrix.mulVec_sub]
    rw [hsub, norm_unitary_matApply]
  rw [hiso]
  set w := embedCoordSphere a₀ (pureCoordAlign a₀ ψ)
  have hψ_norm : ‖ψ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
  have hw_norm : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  have hz_le1 : ‖ψ.1.ofLp a₀‖ ≤ 1 := by
    have hsq : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
    rw [hψ_norm, one_pow] at hsq
    nlinarith [norm_nonneg (ψ.1.ofLp a₀)]
  have hre : (inner ℂ ψ.1 w.1).re = ‖ψ.1.ofLp a₀‖ := by
    dsimp only [w, embedCoordSphere, pureCoordAlign]
    rw [EuclideanSpace.inner_single_right]
    by_cases hz : ψ.1.ofLp a₀ = 0
    · simp [hz]
    · simp only [hz, ↓reduceDIte]
      have hcn : ((‖ψ.1.ofLp a₀‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have hmul : star (ψ.1.ofLp a₀) * (ψ.1.ofLp a₀ / (‖ψ.1.ofLp a₀‖ : ℂ)) =
          (‖ψ.1.ofLp a₀‖ : ℂ) := by
        rw [mul_div_assoc', Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hcn]
      rw [← Complex.star_def, mul_comm, hmul, Complex.ofReal_re]
  have hnorm_sq : ‖ψ.1 - w.1‖ ^ 2 ≤ 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2) := by
    have hexp : ‖ψ.1 - w.1‖ ^ 2 = ‖ψ.1‖ ^ 2 - 2 * inner ℝ ψ.1 w.1 + ‖w.1‖ ^ 2 :=
      norm_sub_sq_real ψ.1 w.1
    rw [real_inner_eq_re_complex_inner, hψ_norm, hw_norm, hre] at hexp
    have hz_sq_le : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ ‖ψ.1.ofLp a₀‖ := by
      nlinarith [norm_nonneg (ψ.1.ofLp a₀)]
    linarith
  have hnn : 0 ≤ 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2) := by
    nlinarith [norm_nonneg (ψ.1.ofLp a₀)]
  rw [← Real.sqrt_sq (norm_nonneg (ψ.1 - w.1))]
  exact Real.sqrt_le_sqrt hnorm_sq

theorem continuous_unitarySphereAct_pair {N : ℕ} :
    Continuous (fun r : UnitaryMat N × UnitSphere N => unitarySphereAct r.1 r.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  dsimp only [unitarySphereAct, matApply, Matrix.mulVec, dotProduct]
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have h1 : Continuous (fun r : UnitaryMat N × UnitSphere N => r.1.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((continuous_subtype_val (p := fun M : Matrix (Fin N) (Fin N) ℂ =>
        M ∈ UnitaryMat N)).comp continuous_fst))
  have h2 : Continuous (fun r : UnitaryMat N × UnitSphere N => r.2.1.ofLp j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N => ℂ) j).comp
      (continuous_subtype_val.comp continuous_snd)
  exact h1.mul h2

/-- **Universal Near-Pure Scalar-Phase Estimate**:
For **any** probability measure `ν` on `𝕊(ℂ^d)` whose scalar-phase unitary-covariance error on `f`
is at most `ε₂`, `∫ f ∂ν` is within `ε₂ + √(2 * (1 - ∫ ‖ψ_{a₀}‖² ∂ν))` of the canonical pure-axis
Gaussian integral `∫ z, f (embedCoordSphere a₀ (genProjSphere z)) ∂(stdComplexGaussianI (Fin 1))`. -/
theorem abs_integral_sub_pureAxisIntegral_le {d : ℕ} [NeZero d] (a₀ : Fin d)
    (ν : Measure (UnitSphere d)) [IsProbabilityMeasure ν]
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f)
    {ε₂ : ℝ}
    (hcov : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
      |(∫ ψ, f ψ ∂(ν.map (unitarySphereAct (scalarUnitary d u)))) - (∫ ψ, f ψ ∂ν)| ≤ ε₂) :
    |(∫ ψ, f ψ ∂ν) -
      (∫ z : EuclideanSpace ℂ (Fin 1),
        f (embedCoordSphere a₀ (genProjSphere z)) ∂(stdComplexGaussianI (Fin 1)))| ≤
      ε₂ + Real.sqrt (2 * (1 - ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν)) := by
  let μ₁ := unitaryRightHaar (Fin 1)
  set I₀ : ℝ := ∫ z : EuclideanSpace ℂ (Fin 1),
    f (embedCoordSphere a₀ (genProjSphere z)) ∂(stdComplexGaussianI (Fin 1))
  have hF_cont : Continuous (fun p : Matrix.unitaryGroup (Fin 1) ℂ × UnitSphere d =>
      f (unitarySphereAct (scalarUnitary d p.1) p.2)) :=
    hf_lip.continuous.comp
      (continuous_unitarySphereAct_pair.comp ((continuous_scalarUnitary d).prodMap continuous_id))
  have hF_int_prod : Integrable (fun p : Matrix.unitaryGroup (Fin 1) ℂ × UnitSphere d =>
      f (unitarySphereAct (scalarUnitary d p.1) p.2)) (μ₁.prod ν) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable 1
      (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hf_bdd _)
  have hfub : ∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁ =
      ∫ ψ, (∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) ∂ν :=
    (integral_prod _ hF_int_prod).symm.trans (integral_prod_symm _ hF_int_prod)
  have hstep1 : |(∫ ψ, f ψ ∂ν) -
      ∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁| ≤ ε₂ := by
    have hε₂_nn : 0 ≤ ε₂ := (abs_nonneg _).trans (hcov 1)
    have hmap_eq : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
        ∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν =
          ∫ ψ, f ψ ∂(ν.map (unitarySphereAct (scalarUnitary d u))) := fun u =>
      (integral_map (measurable_unitarySphereAct _).aemeasurable
        hf_lip.continuous.aestronglyMeasurable).symm
    have hconst : ∫ ψ, f ψ ∂ν = ∫ _u, (∫ ψ, f ψ ∂ν) ∂μ₁ := by simp
    have hint_u : Integrable (fun u : Matrix.unitaryGroup (Fin 1) ℂ =>
        ∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) μ₁ := by
      refine Integrable.of_bound hF_int_prod.integral_prod_left.1 1 (ae_of_all _ fun u => ?_)
      rw [Real.norm_eq_abs]
      calc
        |∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν|
            ≤ ∫ ψ, |f (unitarySphereAct (scalarUnitary d u) ψ)| ∂ν :=
              abs_integral_le_integral_abs
        _ ≤ ∫ _ψ, (1 : ℝ) ∂ν :=
              integral_mono
                (Integrable.of_bound
                  (hf_lip.continuous.comp (continuous_unitarySphereAct _)).abs.aestronglyMeasurable
                  1 (ae_of_all _ fun _ => by simp [hf_bdd]))
                (integrable_const 1) (fun _ => hf_bdd _)
        _ = 1 := by simp
    conv_lhs => rw [hconst, ← integral_sub (integrable_const _) hint_u]
    calc
      |∫ u, ((∫ ψ, f ψ ∂ν) - ∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁|
          ≤ ∫ u, |(∫ ψ, f ψ ∂ν) - ∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν| ∂μ₁ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _u, ε₂ ∂μ₁ := by
            refine integral_mono ((integrable_const _).sub hint_u).abs (integrable_const ε₂)
              fun u => ?_
            rw [abs_sub_comm, hmap_eq u]
            exact hcov u
      _ = ε₂ := by simp
  have hpure_inv : ∀ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
      ∫ u, f (embedCoordSphere a₀ (genUnitarySphereAct u w)) ∂μ₁ = I₀ := by
    intro w
    have hbridge := map_unitaryRightHaar_apply_eq (ι := Fin 1) w
    have hcont_fe : Continuous (f ∘ embedCoordSphere a₀) :=
      hf_lip.continuous.comp (continuous_embedCoordSphere a₀)
    have h1 : ∫ u, (f ∘ embedCoordSphere a₀) (genUnitarySphereAct u w) ∂μ₁ =
        ∫ y, (f ∘ embedCoordSphere a₀) y ∂(μ₁.map (fun u => genUnitarySphereAct u w)) :=
      (integral_map (measurable_genUnitarySphereAct_left w).aemeasurable
        hcont_fe.aestronglyMeasurable).symm
    have h2 : ∫ y, (f ∘ embedCoordSphere a₀) y ∂((stdComplexGaussianI (Fin 1)).map genProjSphere) =
        I₀ :=
      integral_map measurable_genProjSphere.aemeasurable hcont_fe.aestronglyMeasurable
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, hbridge, h2]
  have hpt_ψ : ∀ ψ : UnitSphere d,
      |(∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) - I₀| ≤
        Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) := by
    intro ψ
    rw [← hpure_inv (pureCoordAlign a₀ ψ)]
    have hint1 : Integrable (fun u => f (unitarySphereAct (scalarUnitary d u) ψ)) μ₁ :=
      Integrable.of_bound
        (hF_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hf_bdd _)
    have hint2 : Integrable (fun u =>
        f (embedCoordSphere a₀ (genUnitarySphereAct u (pureCoordAlign a₀ ψ)))) μ₁ :=
      Integrable.of_bound
        ((hf_lip.continuous.comp (continuous_embedCoordSphere a₀)).measurable.comp
          (measurable_genUnitarySphereAct_left (pureCoordAlign a₀ ψ))).aestronglyMeasurable
        1 (ae_of_all _ fun _ => by simpa [Real.norm_eq_abs] using hf_bdd _)
    rw [← integral_sub hint1 hint2]
    calc
      |∫ u, (f (unitarySphereAct (scalarUnitary d u) ψ) -
          f (embedCoordSphere a₀ (genUnitarySphereAct u (pureCoordAlign a₀ ψ)))) ∂μ₁|
          ≤ ∫ u, |f (unitarySphereAct (scalarUnitary d u) ψ) -
              f (embedCoordSphere a₀ (genUnitarySphereAct u (pureCoordAlign a₀ ψ)))| ∂μ₁ :=
            abs_integral_le_integral_abs
      _ ≤ ∫ _u, Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) ∂μ₁ := by
            refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun u => ?_
            have hd := hf_lip.dist_le_mul
              (unitarySphereAct (scalarUnitary d u) ψ)
              (embedCoordSphere a₀ (genUnitarySphereAct u (pureCoordAlign a₀ ψ)))
            rw [NNReal.coe_one, one_mul, Real.dist_eq] at hd
            exact hd.trans (dist_unitarySphereAct_embedCoord_pureCoordAlign_le a₀ u ψ)
      _ = Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) := by simp
  have hstep2 : |(∫ ψ, (∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) ∂ν) - I₀| ≤
      Real.sqrt (2 * (1 - ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν)) := by
    have hconst : I₀ = ∫ _ψ, I₀ ∂ν := by simp
    have hint_ψ : Integrable (fun ψ => ∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) ν :=
      hF_int_prod.swap.integral_prod_left
    have hg_nn : ∀ ψ : UnitSphere d, 0 ≤ 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2) := by
      intro ψ
      have hsq : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ 1 := by
        have h1 : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
        rwa [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at h1
      linarith
    have hint_norm_sq : Integrable (fun ψ : UnitSphere d => ‖ψ.1.ofLp a₀‖ ^ 2) ν :=
      Integrable.of_bound
        (((continuous_norm.comp ((PiLp.continuous_apply 2 _ a₀).comp
          continuous_subtype_val)).pow 2).aestronglyMeasurable)
        1 (ae_of_all _ fun ψ => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [hg_nn ψ])
    have hg_int : Integrable (fun ψ : UnitSphere d => 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) ν :=
      ((integrable_const 1).sub hint_norm_sq).const_mul 2
    have hsqrt_int : Integrable (fun ψ : UnitSphere d =>
        Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2))) ν :=
      Integrable.of_bound
        (Real.continuous_sqrt.comp
          ((continuous_const.sub ((continuous_norm.comp
            ((PiLp.continuous_apply 2 _ a₀).comp continuous_subtype_val)).pow 2)).const_mul
              2)).aestronglyMeasurable
        2 (ae_of_all _ fun ψ => by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          have : 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2) ≤ 4 := by nlinarith [sq_nonneg ‖ψ.1.ofLp a₀‖]
          calc
            Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    conv_lhs => rw [hconst, ← integral_sub hint_ψ (integrable_const I₀)]
    calc
      |∫ ψ, ((∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) - I₀) ∂ν|
          ≤ ∫ ψ, |(∫ u, f (unitarySphereAct (scalarUnitary d u) ψ) ∂μ₁) - I₀| ∂ν :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ψ, Real.sqrt (2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2)) ∂ν :=
            integral_mono (hint_ψ.sub (integrable_const I₀)).abs hsqrt_int hpt_ψ
      _ ≤ Real.sqrt (∫ ψ, 2 * (1 - ‖ψ.1.ofLp a₀‖ ^ 2) ∂ν) :=
            integral_sqrt_le_sqrt_integral hg_nn hg_int
      _ = Real.sqrt (2 * (1 - ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν)) := by
            congr 1
            rw [integral_const_mul, integral_sub (integrable_const 1) hint_norm_sq, integral_const]
            simp
  calc
    |(∫ ψ, f ψ ∂ν) - I₀|
        ≤ |(∫ ψ, f ψ ∂ν) - ∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁| +
            |(∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁) - I₀| := by
          have : (∫ ψ, f ψ ∂ν) - I₀ =
              ((∫ ψ, f ψ ∂ν) - ∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁) +
                ((∫ u, (∫ ψ, f (unitarySphereAct (scalarUnitary d u) ψ) ∂ν) ∂μ₁) - I₀) := by ring
          rw [this]
          exact abs_add_le _ _
    _ ≤ ε₂ + Real.sqrt (2 * (1 - ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν)) := by
          rw [hfub]
          rw [hfub] at hstep1
          exact add_le_add hstep1 hstep2

/-- **Quantitative Near-Pure Bound Against `gapMeasure (diag p)`**:
For any diagonal density matrix `diag p`, any coordinate `a₀ : Fin d`, and any probability measure
`ν` on `𝕊(ℂ^d)` with `a₀`-th diagonal first-moment error `≤ ε₁` and scalar-unitary error `≤ ε₂`,
`|∫ f ∂ν - ∫ f ∂GAP(diag p)| ≤ ε₂ + √(2 * (1 - p a₀ + ε₁)) + 4 * √(2 * (1 - p a₀))`. -/
theorem abs_integral_sub_pure_gapMeasure_le {d : ℕ} [NeZero d]
    {p : Fin d → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (a₀ : Fin d)
    (ν : Measure (UnitSphere d)) [IsProbabilityMeasure ν]
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f)
    {ε₁ ε₂ : ℝ} (hε₁_nn : 0 ≤ ε₁)
    (hmom : |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν) - p a₀| ≤ ε₁)
    (hcov : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
      |(∫ ψ, f ψ ∂(ν.map (unitarySphereAct (scalarUnitary d u)))) - (∫ ψ, f ψ ∂ν)| ≤ ε₂) :
    |(∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))| ≤
      ε₂ + Real.sqrt (2 * (1 - p a₀ + ε₁)) + 4 * Real.sqrt (2 * (1 - p a₀)) := by
  let q : Fin d → ℝ := fun a => if a = a₀ then 1 else 0
  have hq_nn : ∀ a, 0 ≤ q a := fun a => by dsimp only [q]; split_ifs <;> norm_num
  have hq_sum : ∑ a : Fin d, q a = 1 := by simp [q]
  set ρ_pure := DensityMatrix.diag q hq_nn hq_sum
  have hgap_pure_eq : ∫ ψ, f ψ ∂(gapMeasure ρ_pure) =
      ∫ z : EuclideanSpace ℂ (Fin 1),
        f (embedCoordSphere a₀ (genProjSphere z)) ∂(stdComplexGaussianI (Fin 1)) := by
    have hmom_gap : ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂(gapMeasure ρ_pure) = 1 := by
      have hc := congr_arg Complex.re (integral_coord_mul_star_gapMeasure ρ_pure a₀ a₀)
      have hint : Integrable (fun ψ : UnitSphere d => ψ.1.ofLp a₀ * star (ψ.1.ofLp a₀))
          (gapMeasure ρ_pure) :=
        Integrable.of_bound
          ((((PiLp.continuous_apply 2 _ a₀).comp continuous_subtype_val).mul
            (continuous_star.comp ((PiLp.continuous_apply 2 _ a₀).comp
              continuous_subtype_val))).aestronglyMeasurable)
          1 (ae_of_all _ fun ψ => by
            rw [norm_mul, norm_star, ← sq]
            have h1 : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
            rwa [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at h1)
      have hre := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hre
      have heq : (fun ψ : UnitSphere d => (ψ.1.ofLp a₀ * star (ψ.1.ofLp a₀)).re) =
          fun ψ => ‖ψ.1.ofLp a₀‖ ^ 2 := by
        ext1 ψ
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← heq, hre, hc]
      simp [ρ_pure, DensityMatrix.diag, diagMat, q]
    have hcov_gap : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
        |(∫ ψ, f ψ ∂((gapMeasure ρ_pure).map (unitarySphereAct (scalarUnitary d u)))) -
          (∫ ψ, f ψ ∂(gapMeasure ρ_pure))| ≤ 0 := by
      intro u
      rw [gapMeasure_map_unitary, conj_scalarUnitary, sub_self, abs_zero]
    have h0 := abs_integral_sub_pureAxisIntegral_le a₀ (gapMeasure ρ_pure) hf_bdd hf_lip hcov_gap
    rw [hmom_gap, sub_self, mul_zero, Real.sqrt_zero, add_zero] at h0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
  have h1 := abs_integral_sub_pureAxisIntegral_le a₀ ν hf_bdd hf_lip hcov
  rw [← hgap_pure_eq] at h1
  have h1' : |(∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure ρ_pure))| ≤
      ε₂ + Real.sqrt (2 * (1 - p a₀ + ε₁)) := by
    refine h1.trans (add_le_add_right (Real.sqrt_le_sqrt ?_) _)
    have hlow : p a₀ - ε₁ ≤ ∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂ν := by
      linarith [(abs_le.mp hmom).1]
    linarith
  have h2 := abs_integral_gapMeasure_diag_sub_le_l1 hq_nn hq_sum hp_nn hp_sum hf_bdd hf_lip
  have hl1_eq : ∑ a : Fin d, |q a - p a| = 2 * (1 - p a₀) := by
    have hpa₀_le1 : p a₀ ≤ 1 := by
      rw [← hp_sum]
      exact Finset.single_le_sum (fun a _ => hp_nn a) (Finset.mem_univ a₀)
    have hterm : ∀ a : Fin d, |q a - p a| = if a = a₀ then 1 - p a₀ else p a := by
      intro a
      dsimp only [q]
      by_cases ha : a = a₀
      · subst ha
        simp [abs_of_nonneg (sub_nonneg.mpr hpa₀_le1)]
      · simp [ha, abs_of_nonneg (hp_nn a)]
    simp_rw [hterm]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
    have herase_p : ∑ a ∈ Finset.univ.erase a₀, (if a = a₀ then 1 - p a₀ else p a) =
        1 - p a₀ := by
      have hcongr : ∑ a ∈ Finset.univ.erase a₀, (if a = a₀ then 1 - p a₀ else p a) =
          ∑ a ∈ Finset.univ.erase a₀, p a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [Finset.ne_of_mem_erase ha]
      rw [hcongr]
      have htot := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a₀)
      linarith [hp_sum]
    rw [herase_p]
    simp only [↓reduceIte]
    ring
  rw [hl1_eq] at h2
  let _ := hε₁_nn
  calc
    |(∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))|
        ≤ |(∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure ρ_pure))| +
            |(∫ ψ, f ψ ∂(gapMeasure ρ_pure)) -
              (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))| := by
          have : (∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum))) =
              ((∫ ψ, f ψ ∂ν) - (∫ ψ, f ψ ∂(gapMeasure ρ_pure))) +
                ((∫ ψ, f ψ ∂(gapMeasure ρ_pure)) -
                  (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))) := by ring
          rw [this]
          exact abs_add_le _ _
    _ ≤ (ε₂ + Real.sqrt (2 * (1 - p a₀ + ε₁))) + 4 * Real.sqrt (2 * (1 - p a₀)) :=
          add_le_add h1' h2

/-- **Exact Pure-State Uniqueness under Properties (1) and (2) Alone**:
Any family `μ` satisfying `IsCovariantFirstMomentFamily μ` agrees identically with `gapMeasure`
on every pure diagonal state (`p a₀ = 1`), without needing Property (3) or continuity. -/
theorem eq_gapMeasure_of_pure_diag {μ : MeasureFamily}
    (hμ : IsCovariantFirstMomentFamily μ) {d : ℕ} [NeZero d]
    {p : Fin d → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    {a₀ : Fin d} (hp_pure : p a₀ = 1) :
    μ (DensityMatrix.diag p hp_nn hp_sum) = gapMeasure (DensityMatrix.diag p hp_nn hp_sum) := by
  set ρ := DensityMatrix.diag p hp_nn hp_sum
  have : IsProbabilityMeasure (μ ρ) := hμ.isProb ρ
  apply unitSphere_measure_ext_of_lipschitz
  intro f hf_bdd hf_lip
  have hmom0 : |(∫ ψ : UnitSphere d, ‖ψ.1.ofLp a₀‖ ^ 2 ∂(μ ρ)) - p a₀| ≤ 0 := by
    have hc := congr_arg Complex.re (hμ.first_moment ρ a₀ a₀)
    have hint : Integrable (fun ψ : UnitSphere d => ψ.1.ofLp a₀ * star (ψ.1.ofLp a₀)) (μ ρ) :=
      Integrable.of_bound
        ((((PiLp.continuous_apply 2 _ a₀).comp continuous_subtype_val).mul
          (continuous_star.comp ((PiLp.continuous_apply 2 _ a₀).comp
            continuous_subtype_val))).aestronglyMeasurable)
        1 (ae_of_all _ fun ψ => by
          rw [norm_mul, norm_star, ← sq]
          have h1 : ‖ψ.1.ofLp a₀‖ ^ 2 ≤ ‖ψ.1‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.single_le_sum (f := fun b : Fin d => ‖ψ.1.ofLp b‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ a₀)
          rwa [mem_sphere_zero_iff_norm.mp ψ.2, one_pow] at h1)
    have hre := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hre
    have heq : (fun ψ : UnitSphere d => (ψ.1.ofLp a₀ * star (ψ.1.ofLp a₀)).re) =
        fun ψ => ‖ψ.1.ofLp a₀‖ ^ 2 := by
      ext1 ψ
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← heq, hre, hc]
    simp [ρ, DensityMatrix.diag, diagMat]
  have hcov0 : ∀ u : Matrix.unitaryGroup (Fin 1) ℂ,
      |(∫ ψ, f ψ ∂((μ ρ).map (unitarySphereAct (scalarUnitary d u)))) -
        (∫ ψ, f ψ ∂(μ ρ))| ≤ 0 := by
    intro u
    rw [hμ.unitary_covariant ρ (scalarUnitary d u), conj_scalarUnitary, sub_self, abs_zero]
  have hbound := abs_integral_sub_pure_gapMeasure_le hp_nn hp_sum a₀ (μ ρ) hf_bdd hf_lip
    le_rfl hmom0 hcov0
  rw [hp_pure] at hbound
  have hzero : (0 : ℝ) + Real.sqrt (2 * (1 - 1 + 0)) + 4 * Real.sqrt (2 * (1 - 1)) = 0 := by
    norm_num
  rw [hzero] at hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-! ## Part C: Finite-`m` Homogeneous DFT Product-Basis Block-Haar–Gaussian Coupling -/

/-- Product right-Haar probability measure `∏_w unitaryRightHaar (Fiber d m w)` across all
inhabited histogram fibers. -/
noncomputable def fiberHaarPi (d m : ℕ) :
    Measure (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) :=
  Measure.pi fun w => unitaryRightHaar (Fiber d m w)

instance instIsProbabilityMeasureFiberHaarPi (d m : ℕ) :
    IsProbabilityMeasure (fiberHaarPi d m) := by
  unfold fiberHaarPi
  infer_instance

/-- Product standard complex Gaussian probability measure `∏_w stdComplexGaussianI (Fiber d m w)`
across all inhabited histogram fibers. -/
noncomputable def fiberGaussianPi (d m : ℕ) :
    Measure (∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) :=
  Measure.pi fun w => stdComplexGaussianI (Fiber d m w)

instance instIsProbabilityMeasureFiberGaussianPi (d m : ℕ) :
    IsProbabilityMeasure (fiberGaussianPi d m) := by
  unfold fiberGaussianPi
  infer_instance

theorem measurable_blockUnitary {d m : ℕ} :
    Measurable (blockUnitary (d := d) (m := m)) :=
  continuous_blockUnitary.measurable

theorem measurable_assembleFibers {d m : ℕ} :
    Measurable (assembleFibers (d := d) (m := m)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d * tensorPowDim d m) => ℂ)).measurable.comp ?_
  rw [measurable_pi_iff]
  intro idx
  let w := activeHistOf d m idx
  let x : Fiber d m w := ⟨idx, rfl⟩
  exact ((PiLp.continuous_apply 2 (fun _ : Fiber d m w => ℂ) x).measurable).comp
    (measurable_pi_apply w)

/-- Unit vector on `𝕊(ℂ^{d * tensorPowDim d m})` assembled from fiber norms `‖fiberSlice w Ψ.1‖`
and fiber unit vectors `S : ∀ w, 𝕊(ℂ^{Fiber d m w})`. -/
noncomputable def assembleUnitFibers {d m : ℕ}
    (Ψ : UnitSphere (d * tensorPowDim d m))
    (S : ∀ w : ActiveHist d m, Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1) :
    UnitSphere (d * tensorPowDim d m) :=
  ⟨assembleFibers (fun w => ‖fiberSlice w Ψ.1‖ • (S w).1), by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖assembleFibers (fun w => ‖fiberSlice w Ψ.1‖ • (S w).1)‖ ^ 2 = 1 := by
      rw [norm_sq_assembleFibers]
      have hterm : ∀ w : ActiveHist d m,
          ‖‖fiberSlice w Ψ.1‖ • (S w).1‖ ^ 2 = ‖fiberSlice w Ψ.1‖ ^ 2 := by
        intro w
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _),
          mem_sphere_zero_iff_norm.mp (S w).2, mul_one]
      simp_rw [hterm]
      rw [sum_norm_sq_fiberSlice, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
    nlinarith [norm_nonneg (assembleFibers (fun w => ‖fiberSlice w Ψ.1‖ • (S w).1))]⟩

theorem measurable_assembleUnitFibers {d m : ℕ}
    (Ψ : UnitSphere (d * tensorPowDim d m)) :
    Measurable (assembleUnitFibers Ψ) := by
  refine Measurable.subtype_mk ?_
  refine measurable_assembleFibers.comp (Measurable.of_eval fun w => ?_)
  exact ((continuous_const_smul ‖fiberSlice w Ψ.1‖).comp continuous_subtype_val).measurable.comp
    (measurable_pi_apply w)

/-- Coupled normalized Gaussian state `Ψ_unit(Ψ, Z)` on `𝕊(ℂ^{d * tensorPowDim d m})`. -/
noncomputable def ψUnit {d m : ℕ}
    (Ψ : UnitSphere (d * tensorPowDim d m))
    (Z : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) :
    UnitSphere (d * tensorPowDim d m) :=
  assembleUnitFibers Ψ (fun w => genProjSphere (Z w))

theorem measurable_ψUnit {d m : ℕ} (Ψ : UnitSphere (d * tensorPowDim d m)) :
    Measurable (ψUnit Ψ) :=
  (measurable_assembleUnitFibers Ψ).comp
    (Measurable.of_eval fun w => measurable_genProjSphere.comp (measurable_pi_apply w))

/-- Coupled unnormalized Gaussian vector `Ψ̃(Ψ, Z)` in `ℂ^{d * tensorPowDim d m}`. -/
noncomputable def ψTilde {d m : ℕ}
    (Ψ : UnitSphere (d * tensorPowDim d m))
    (Z : ∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) :
    CHilbert (d * tensorPowDim d m) :=
  assembleFibers fun w =>
    (‖fiberSlice w Ψ.1‖ * (Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹) • Z w

theorem measurable_ψTilde {d m : ℕ} (Ψ : UnitSphere (d * tensorPowDim d m)) :
    Measurable (ψTilde Ψ) :=
  measurable_assembleFibers.comp (Measurable.of_eval fun w =>
    (continuous_const_smul _).measurable.comp (measurable_pi_apply w))

/-- **Sub-lemma C1 (Block Haar–Gaussian Identity)**:
For every fixed `Ψ : UnitSphere (d * tensorPowDim d m)` and bounded continuous `G` on the sphere,
integrating `G (unitarySphereAct (blockUnitary U) Ψ)` over `U ~ fiberHaarPi d m` equals integrating
`G (ψUnit Ψ Z)` over `Z ~ fiberGaussianPi d m`. -/
theorem integral_blockUnitary_haar_eq_gaussian {d m : ℕ}
    (Ψ : UnitSphere (d * tensorPowDim d m))
    {G : UnitSphere (d * tensorPowDim d m) → ℝ} (hG : Continuous G) :
    ∫ U, G (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m) =
      ∫ Z, G (ψUnit Ψ Z) ∂(fiberGaussianPi d m) := by
  let v₀ : ∀ w : ActiveHist d m, Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1 :=
    fun w => genProjSphere (fiberSlice w Ψ.1)
  have hact_eq : ∀ U : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ),
      unitarySphereAct (blockUnitary U) Ψ =
        assembleUnitFibers Ψ (fun w => genUnitarySphereAct (U w) (v₀ w)) := by
    intro U
    ext1
    change matApply (blockUnitary U).1 Ψ.1 =
      assembleFibers (fun w => ‖fiberSlice w Ψ.1‖ • (genUnitarySphereAct (U w) (v₀ w)).1)
    rw [matApply_blockUnitary]
    congr 1; ext1 w
    by_cases hw0 : fiberSlice w Ψ.1 = 0
    · rw [hw0, norm_zero, zero_smul]
      ext x; simp [genMatApply]
    · have hdecomp : fiberSlice w Ψ.1 = ‖fiberSlice w Ψ.1‖ • (v₀ w).1 := by
        dsimp only [v₀]
        rw [genProjSphere_coe_of_ne_zero hw0, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
      conv_lhs => rw [hdecomp]
      rw [genMatApply_smul_real]
      rfl
  simp_rw [hact_eq]
  let fH : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) →
      (∀ w : ActiveHist d m, Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1) :=
    fun U w => genUnitarySphereAct (U w) (v₀ w)
  let fG : (∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) →
      (∀ w : ActiveHist d m, Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1) :=
    fun Z w => genProjSphere (Z w)
  have hfH_meas : Measurable fH :=
    Measurable.of_eval fun w =>
      (measurable_genUnitarySphereAct_left (v₀ w)).comp (measurable_pi_apply w)
  have hfG_meas : Measurable fG :=
    Measurable.of_eval fun w => measurable_genProjSphere.comp (measurable_pi_apply w)
  have hGA_meas : Measurable (G ∘ assembleUnitFibers Ψ) :=
    hG.measurable.comp (measurable_assembleUnitFibers Ψ)
  have hmap_eq : (fiberHaarPi d m).map fH = (fiberGaussianPi d m).map fG := by
    have hsigmaH : ∀ w : ActiveHist d m,
        SigmaFinite ((unitaryRightHaar (Fiber d m w)).map
          (fun U => genUnitarySphereAct U (v₀ w))) := by
      intro w
      rw [map_unitaryRightHaar_apply_eq (v₀ w)]
      have : IsProbabilityMeasure
          ((stdComplexGaussianI (Fiber d m w)).map genProjSphere) :=
        ⟨by rw [Measure.map_apply measurable_genProjSphere MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      infer_instance
    have hsigmaG : ∀ w : ActiveHist d m,
        SigmaFinite ((stdComplexGaussianI (Fiber d m w)).map genProjSphere) := by
      intro w
      have : IsProbabilityMeasure
          ((stdComplexGaussianI (Fiber d m w)).map genProjSphere) :=
        ⟨by rw [Measure.map_apply measurable_genProjSphere MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      infer_instance
    dsimp only [fiberHaarPi, fiberGaussianPi, fH, fG]
    rw [Measure.pi_map_pi (fun w => (measurable_genUnitarySphereAct_left (v₀ w)).aemeasurable),
      Measure.pi_map_pi (fun _ => measurable_genProjSphere.aemeasurable)]
    congr 1; ext1 w
    exact map_unitaryRightHaar_apply_eq (v₀ w)
  have h1 : ∫ U, (G ∘ assembleUnitFibers Ψ) (fH U) ∂(fiberHaarPi d m) =
      ∫ S, (G ∘ assembleUnitFibers Ψ) S ∂((fiberHaarPi d m).map fH) :=
    (integral_map hfH_meas.aemeasurable hGA_meas.aestronglyMeasurable).symm
  have h2 : ∫ S, (G ∘ assembleUnitFibers Ψ) S ∂((fiberGaussianPi d m).map fG) =
      ∫ Z, (G ∘ assembleUnitFibers Ψ) (fG Z) ∂(fiberGaussianPi d m) :=
    integral_map hfG_meas.aemeasurable hGA_meas.aestronglyMeasurable
  dsimp only [Function.comp_apply] at h1 h2
  rw [h1, hmap_eq, h2]
  rfl

/-- **Sub-lemma C2 (Radial Normalization Coupling on Fibers)**:
For every fixed `Ψ : UnitSphere (d * tensorPowDim d m)` and any `1`-Lipschitz `[-1, 1]`-valued `f`,
`|∫ Z, bornTestFun (dftProdFrame d m) f (ψUnit Ψ Z) ∂(fiberGaussianPi d m) -
  ∫ Z, bornVecFun (dftProdFrame d m) f (ψTilde Ψ Z) ∂(fiberGaussianPi d m)| ≤
  4 * √(∑ w : ActiveHist d m, ‖fiberSlice w Ψ.1‖ ^ 2 / |Fiber d m w|)`. -/
theorem abs_integral_ψUnit_sub_ψTilde_le {d : ℕ} [NeZero d] (m : ℕ)
    (Ψ : UnitSphere (d * tensorPowDim d m))
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    |(∫ Z, bornTestFun (dftProdFrame d m) f (ψUnit Ψ Z) ∂(fiberGaussianPi d m)) -
      (∫ Z, bornVecFun (dftProdFrame d m) f (ψTilde Ψ Z) ∂(fiberGaussianPi d m))| ≤
      4 * Real.sqrt (∑ w : ActiveHist d m,
        ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) := by
  let μG := fiberGaussianPi d m
  let Bm := dftProdFrame d m
  have hpres : ∀ w : ActiveHist d m,
      MeasurePreserving (fun Z : (∀ w' : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w')) => Z w)
        μG (stdComplexGaussianI (Fiber d m w)) :=
    fun w => MeasureTheory.measurePreserving_eval _ w
  have hint_Zw_sq : ∀ w : ActiveHist d m,
      Integrable (fun Z : (∀ w', EuclideanSpace ℂ (Fiber d m w')) => ‖Z w‖ ^ 2) μG :=
    fun w => (hpres w).integrable_comp_of_integrable integrable_norm_sq_stdComplexGaussianI
  have hmean_Zw_sq : ∀ w : ActiveHist d m,
      ∫ Z, ‖Z w‖ ^ 2 ∂μG = (Fintype.card (Fiber d m w) : ℝ) := by
    intro w
    have hcont : Continuous (fun z : EuclideanSpace ℂ (Fiber d m w) => ‖z‖ ^ 2) := by fun_prop
    have hm : Measurable (fun Z : (∀ w', EuclideanSpace ℂ (Fiber d m w')) => Z w) :=
      measurable_pi_apply w
    rw [← integral_norm_sq_stdComplexGaussianI (ι := Fiber d m w), ← (hpres w).map_eq,
      integral_map hm.aemeasurable hcont.aestronglyMeasurable]
  have htilde_norm_sq : ∀ Z,
      ‖ψTilde Ψ Z‖ ^ 2 = ∑ w : ActiveHist d m,
        (‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) * ‖Z w‖ ^ 2 := by
    intro Z
    dsimp only [ψTilde]
    rw [norm_sq_assembleFibers]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hD_pos : 0 < (Fintype.card (Fiber d m w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt hD_pos.le, div_eq_mul_inv]
  have hint_tilde_sq : Integrable (fun Z => ‖ψTilde Ψ Z‖ ^ 2) μG := by
    simp_rw [htilde_norm_sq]
    exact integrable_finsetSum _ fun w _ => (hint_Zw_sq w).const_mul _
  have hmean_tilde_sq : ∫ Z, ‖ψTilde Ψ Z‖ ^ 2 ∂μG = 1 := by
    simp_rw [htilde_norm_sq]
    rw [integral_finsetSum _ fun w _ => (hint_Zw_sq w).const_mul _]
    have hterm : ∀ w : ActiveHist d m,
        ∫ Z, (‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) * ‖Z w‖ ^ 2 ∂μG =
          ‖fiberSlice w Ψ.1‖ ^ 2 := by
      intro w
      have hD_ne : (Fintype.card (Fiber d m w) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr Fintype.card_pos).ne'
      rw [integral_const_mul, hmean_Zw_sq w, div_mul_cancel₀ _ hD_ne]
    simp_rw [hterm]
    rw [sum_norm_sq_fiberSlice, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
  have hdiff_norm_sq : ∀ Z,
      ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2 = ∑ w : ActiveHist d m,
        ‖fiberSlice w Ψ.1‖ ^ 2 *
          ‖(genProjSphere (Z w) : EuclideanSpace ℂ (Fiber d m w)) -
            ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • Z w‖ ^ 2 := by
    intro Z
    have hsub : (ψUnit Ψ Z).1 - ψTilde Ψ Z =
        assembleFibers (fun w => ‖fiberSlice w Ψ.1‖ •
          ((genProjSphere (Z w) : EuclideanSpace ℂ (Fiber d m w)) -
            ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • Z w)) := by
      ext idx
      simp [ψUnit, assembleUnitFibers, ψTilde, smul_sub, smul_smul]
    rw [hsub, norm_sq_assembleFibers]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_pow]
  have hint_diff_w : ∀ w : ActiveHist d m,
      Integrable (fun Z : (∀ w', EuclideanSpace ℂ (Fiber d m w')) =>
        ‖(genProjSphere (Z w) : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • Z w‖ ^ 2) μG := by
    intro w
    have h1d : Integrable (fun z : EuclideanSpace ℂ (Fiber d m w) =>
        ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • z‖ ^ 2)
        (stdComplexGaussianI (Fiber d m w)) := by
      set D : ℝ := (Fintype.card (Fiber d m w) : ℝ)
      have hmeas_sub : Measurable (fun z : EuclideanSpace ℂ (Fiber d m w) =>
          (genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) - ((Real.sqrt D)⁻¹ : ℝ) • z) :=
        ((continuous_subtype_val (p := fun v : EuclideanSpace ℂ (Fiber d m w) =>
          v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1)).measurable.comp
            measurable_genProjSphere).sub
          ((continuous_const_smul ((Real.sqrt D)⁻¹ : ℝ)).measurable)
      have hmeas_sq : Measurable (fun z : EuclideanSpace ℂ (Fiber d m w) =>
          ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
            ((Real.sqrt D)⁻¹ : ℝ) • z‖ ^ 2) :=
        ((continuous_norm (E := EuclideanSpace ℂ (Fiber d m w))).pow 2).measurable.comp hmeas_sub
      refine ((integrable_const (2 : ℝ)).add
        (integrable_norm_sq_stdComplexGaussianI.const_mul (2 / D))).mono'
        hmeas_sq.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hD_pos : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
      have htri : ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt D)⁻¹ : ℝ) • z‖ ≤ 1 + (Real.sqrt D)⁻¹ * ‖z‖ := by
        calc
          ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) - ((Real.sqrt D)⁻¹ : ℝ) • z‖
              ≤ ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w))‖ +
                  ‖((Real.sqrt D)⁻¹ : ℝ) • z‖ := norm_sub_le _ _
          _ = 1 + (Real.sqrt D)⁻¹ * ‖z‖ := by
                rw [mem_sphere_zero_iff_norm.mp (genProjSphere z).2, norm_smul,
                  Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsq2 : (1 + (Real.sqrt D)⁻¹ * ‖z‖) ^ 2 ≤ 2 + (2 / D) * ‖z‖ ^ 2 := by
        have hcs : 0 ≤ (1 - (Real.sqrt D)⁻¹ * ‖z‖) ^ 2 := sq_nonneg _
        have hinv_sq : ((Real.sqrt D)⁻¹) ^ 2 = 1 / D := by
          rw [inv_pow, Real.sq_sqrt hD_pos.le, one_div]
        have hid : (1 + (Real.sqrt D)⁻¹ * ‖z‖) ^ 2 + (1 - (Real.sqrt D)⁻¹ * ‖z‖) ^ 2 =
            2 + 2 * (((Real.sqrt D)⁻¹) ^ 2) * ‖z‖ ^ 2 := by ring
        rw [hinv_sq, mul_one_div] at hid
        linarith
      dsimp only [Pi.add_apply]
      nlinarith [norm_nonneg ((genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
        ((Real.sqrt D)⁻¹ : ℝ) • z)]
    exact (hpres w).integrable_comp_of_integrable h1d
  have hint_diff_sq : Integrable (fun Z => ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2) μG := by
    simp_rw [hdiff_norm_sq]
    exact integrable_finsetSum _ fun w _ => (hint_diff_w w).const_mul _
  have hmean_diff_le : ∫ Z, ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2 ∂μG ≤
      ∑ w : ActiveHist d m, ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ) := by
    simp_rw [hdiff_norm_sq]
    rw [integral_finsetSum _ fun w _ => (hint_diff_w w).const_mul _]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [integral_const_mul, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have hm : Measurable (fun Z : (∀ w', EuclideanSpace ℂ (Fiber d m w')) => Z w) :=
      measurable_pi_apply w
    have hmeas_g : Measurable (fun z : EuclideanSpace ℂ (Fiber d m w) =>
        ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • z‖ ^ 2) :=
      ((continuous_norm (E := EuclideanSpace ℂ (Fiber d m w))).pow 2).measurable.comp
        (((continuous_subtype_val (p := fun v : EuclideanSpace ℂ (Fiber d m w) =>
          v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fiber d m w)) 1)).measurable.comp
            measurable_genProjSphere).sub
          ((continuous_const_smul _).measurable))
    have heval : ∫ Z, ‖(genProjSphere (Z w) : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • Z w‖ ^ 2 ∂μG =
        ∫ z, ‖(genProjSphere z : EuclideanSpace ℂ (Fiber d m w)) -
          ((Real.sqrt (Fintype.card (Fiber d m w) : ℝ))⁻¹ : ℝ) • z‖ ^ 2
          ∂(stdComplexGaussianI (Fiber d m w)) := by
      conv_rhs => rw [← (hpres w).map_eq]
      exact (integral_map hm.aemeasurable
        (by rw [(hpres w).map_eq]; exact hmeas_g.aestronglyMeasurable)).symm
    rw [heval, ← one_div (Fintype.card (Fiber d m w) : ℝ)]
    exact integral_norm_proj_sub_scaled_sq_le (ι := Fiber d m w)
  have hint_lhs1 : Integrable (fun Z => bornTestFun Bm f (ψUnit Ψ Z)) μG :=
    Integrable.of_bound
      ((continuous_bornTestFun Bm hf_bdd hf_lip).measurable.comp
        (measurable_ψUnit Ψ)).aestronglyMeasurable
      1 (ae_of_all _ fun Z => by
        simpa [Real.norm_eq_abs] using abs_bornTestFun_le_one Bm hf_bdd (ψUnit Ψ Z))
  have hint_lhs2 : Integrable (fun Z => bornVecFun Bm f (ψTilde Ψ Z)) μG :=
    hint_tilde_sq.mono'
      ((continuous_bornVecFun Bm hf_bdd hf_lip).measurable.comp
        (measurable_ψTilde Ψ)).aestronglyMeasurable
      (ae_of_all _ fun Z => by
        rw [Real.norm_eq_abs]
        exact abs_bornVecFun_le_norm_sq Bm hf_bdd (ψTilde Ψ Z))
  rw [← integral_sub hint_lhs1 hint_lhs2]
  set R : ℝ := ∑ w : ActiveHist d m,
    ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  set Δ : ℝ := Real.sqrt (∫ Z, ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2 ∂μG)
  have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ_le : Δ ≤ Real.sqrt R := Real.sqrt_le_sqrt hmean_diff_le
  have hΔ_sq : Δ ^ 2 = ∫ Z, ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2 ∂μG :=
    Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · have hint0 : ∫ Z, ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2 ∂μG = 0 := by
      rw [← hΔ_sq, ← hΔ0]; ring
    have hae0 : (fun Z => ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2) =ᵐ[μG] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_diff_sq).mp hint0
    have hae_diff0 : (fun Z =>
        bornTestFun Bm f (ψUnit Ψ Z) - bornVecFun Bm f (ψTilde Ψ Z)) =ᵐ[μG] 0 := by
      filter_upwards [hae0] with Z hZ
      simp only [Pi.zero_apply] at hZ ⊢
      have hn0 : ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ = 0 := sq_eq_zero_iff.mp hZ
      have heqZ : (ψUnit Ψ Z).1 = ψTilde Ψ Z := sub_eq_zero.mp (norm_eq_zero.mp hn0)
      dsimp only [bornTestFun]
      rw [heqZ, sub_self]
    rw [integral_congr_ae hae_diff0]
    simp only [Pi.zero_apply, integral_zero, abs_zero]
    positivity
  · let g1 : (∀ w, EuclideanSpace ℂ (Fiber d m w)) → ℝ := fun _ => Δ / 2
    let g2 : (∀ w, EuclideanSpace ℂ (Fiber d m w)) → ℝ :=
      fun Z => (3 * Δ / 2) * ‖ψTilde Ψ Z‖ ^ 2
    let g3 : (∀ w, EuclideanSpace ℂ (Fiber d m w)) → ℝ :=
      fun Z => (2 / Δ) * ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖ ^ 2
    let g : (∀ w, EuclideanSpace ℂ (Fiber d m w)) → ℝ := fun Z => (g1 Z + g2 Z) + g3 Z
    have hg1 : Integrable g1 μG := integrable_const (Δ / 2)
    have hg2 : Integrable g2 μG := hint_tilde_sq.const_mul (3 * Δ / 2)
    have hg3 : Integrable g3 μG := hint_diff_sq.const_mul (2 / Δ)
    have hpt : ∀ Z,
        |bornTestFun Bm f (ψUnit Ψ Z) - bornVecFun Bm f (ψTilde Ψ Z)| ≤ g Z := by
      intro Z
      have hlip := abs_bornVecFun_sub_le Bm hf_bdd hf_lip (ψUnit Ψ Z).1 (ψTilde Ψ Z)
      rw [mem_sphere_zero_iff_norm.mp (ψUnit Ψ Z).2] at hlip
      set y := ‖ψTilde Ψ Z‖
      set u := ‖(ψUnit Ψ Z).1 - ψTilde Ψ Z‖
      have ham1 : 1 * u ≤ (Δ / 2) + (1 / (2 * Δ)) * u ^ 2 := by
        have hsq : 0 ≤ (Δ - u) ^ 2 := sq_nonneg _
        have hpos2 : 0 < 2 * Δ := by positivity
        have : (Δ / 2) + (1 / (2 * Δ)) * u ^ 2 - 1 * u = (Δ - u) ^ 2 / (2 * Δ) := by
          field_simp [hΔ_pos.ne']; ring
        linarith [div_nonneg hsq hpos2.le]
      have ham2 : y * u ≤ (Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * u ^ 2 := by
        have hsq : 0 ≤ (Δ * y - u) ^ 2 := sq_nonneg _
        have hpos2 : 0 < 2 * Δ := by positivity
        have : (Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * u ^ 2 - y * u =
            (Δ * y - u) ^ 2 / (2 * Δ) := by
          field_simp [hΔ_pos.ne']; ring
        linarith [div_nonneg hsq hpos2.le]
      dsimp only [bornTestFun, g, g1, g2, g3]
      calc
        |bornVecFun Bm f (ψUnit Ψ Z).1 - bornVecFun Bm f (ψTilde Ψ Z)|
            ≤ (1 + 3 * y) * u := hlip
        _ = 1 * u + 3 * (y * u) := by ring
        _ ≤ ((Δ / 2) + (1 / (2 * Δ)) * u ^ 2) +
              3 * ((Δ / 2) * y ^ 2 + (1 / (2 * Δ)) * u ^ 2) := by linarith
        _ = ((Δ / 2) + (3 * Δ / 2) * y ^ 2) + (2 / Δ) * u ^ 2 := by
              field_simp [hΔ_pos.ne']; ring
    have hg_int_eq : ∫ Z, g Z ∂μG = 4 * Δ := by
      change ∫ Z, ((g1 + g2) Z + g3 Z) ∂μG = 4 * Δ
      rw [integral_add (hg1.add hg2) hg3]
      change (∫ Z, (g1 Z + g2 Z) ∂μG) + ∫ Z, g3 Z ∂μG = 4 * Δ
      rw [integral_add hg1 hg2]
      dsimp only [g1, g2, g3]
      rw [integral_const, integral_const_mul, integral_const_mul, hmean_tilde_sq, ← hΔ_sq]
      simp only [probReal_univ, smul_eq_mul, one_mul, mul_one]
      field_simp [hΔ_pos.ne']
      ring
    calc
      |∫ Z, (bornTestFun Bm f (ψUnit Ψ Z) - bornVecFun Bm f (ψTilde Ψ Z)) ∂μG|
          ≤ ∫ Z, |bornTestFun Bm f (ψUnit Ψ Z) - bornVecFun Bm f (ψTilde Ψ Z)| ∂μG :=
            abs_integral_le_integral_abs
      _ ≤ ∫ Z, g Z ∂μG :=
            integral_mono (hint_lhs1.sub hint_lhs2).abs ((hg1.add hg2).add hg3) hpt
      _ = 4 * Δ := hg_int_eq
      _ ≤ 4 * Real.sqrt R := by linarith

/-- Empirical single-copy letter distribution `X(Ψ)` induced on `Fin d` by `Ψ ∈ 𝕊(ℂ^{d * tensorPowDim d m})`. -/
noncomputable def empFreq {d m : ℕ} (Ψ : UnitSphere (d * tensorPowDim d m)) (a : Fin d) : ℝ :=
  ∑ idx : Fin (d * tensorPowDim d m),
    ‖Ψ.1.ofLp idx‖ ^ 2 * ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ))

theorem empFreq_nonneg {d m : ℕ} (Ψ : UnitSphere (d * tensorPowDim d m)) (a : Fin d) :
    0 ≤ empFreq Ψ a :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)

theorem sum_empFreq {d m : ℕ} (Ψ : UnitSphere (d * tensorPowDim d m)) :
    ∑ a : Fin d, empFreq Ψ a = 1 := by
  dsimp only [empFreq]
  rw [Finset.sum_comm]
  have hrow : ∀ idx : Fin (d * tensorPowDim d m),
      ∑ a : Fin d, ‖Ψ.1.ofLp idx‖ ^ 2 * ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ)) =
        ‖Ψ.1.ofLp idx‖ ^ 2 := by
    intro idx
    rw [← Finset.mul_sum, ← Finset.sum_div]
    have hsum : (∑ a : Fin d, (histOfIdx d m idx a : ℝ)) = ((m + 2 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum]
      exact congr_arg Nat.cast (sum_histOfTuple (totTupleEquiv d m idx))
    have hN_ne : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hsum, div_self hN_ne, mul_one]
  simp_rw [hrow]
  rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]

/--Assembling independent fiber Gaussians `fiberGaussianPi d m` produces `stdComplexGaussian`
on the full space `ℂ^{d * tensorPowDim d m}`. -/
theorem map_assembleFibers_fiberGaussianPi (d m : ℕ) :
    (fiberGaussianPi d m).map (assembleFibers (d := d) (m := m)) =
      stdComplexGaussian (d * tensorPowDim d m) := by
  have : IsProbabilityMeasure
      ((fiberGaussianPi d m).map (assembleFibers (d := d) (m := m))) :=
    ⟨by rw [Measure.map_apply measurable_assembleFibers MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  apply Measure.ext_of_charFun
  ext T
  rw [stdComplexGaussian_eq_I, charFun_stdComplexGaussianI, charFun_apply,
    integral_map measurable_assembleFibers.aemeasurable (by fun_prop)]
  have hinner_sum : ∀ Z : (∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)),
      inner ℝ (assembleFibers Z) T =
        ∑ w : ActiveHist d m, inner ℝ (Z w) (fiberSlice w T) := by
    intro Z
    rw [real_inner_eq_re_complex_inner]
    simp_rw [real_inner_eq_re_complex_inner]
    rw [← Complex.re_sum]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    rw [← sum_over_fibers]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with ⟨idx, hidx⟩
    have hw : activeHistOf d m idx = w := Subtype.ext hidx
    subst hw
    rfl
  let X : ActiveHist d m → (∀ w : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w)) → ℂ :=
    fun w Z => Complex.exp (((inner ℝ (Z w) (fiberSlice w T) : ℝ) : ℂ) * Complex.I)
  have hindX : iIndepFun X (fiberGaussianPi d m) := by
    dsimp only [fiberGaussianPi, X]
    exact (iIndepFun_pi (μ := fun w : ActiveHist d m => stdComplexGaussianI (Fiber d m w))
      (fun _ => measurable_id.aemeasurable)).comp
      (fun w z => Complex.exp (((inner ℝ z (fiberSlice w T) : ℝ) : ℂ) * Complex.I))
      (fun _ => by fun_prop)
  have hmeasX : ∀ w : ActiveHist d m, AEStronglyMeasurable (X w) (fiberGaussianPi d m) := by
    intro w
    have hcont : Continuous (fun z : EuclideanSpace ℂ (Fiber d m w) =>
        Complex.exp (((inner ℝ z (fiberSlice w T) : ℝ) : ℂ) * Complex.I)) := by fun_prop
    exact (hcont.measurable.comp (measurable_pi_apply w)).aestronglyMeasurable
  have hevalX : ∀ w : ActiveHist d m,
      ∫ Z, X w Z ∂(fiberGaussianPi d m) =
        Complex.exp (- ((‖fiberSlice w T‖ ^ 2 : ℝ) : ℂ) / 4) := by
    intro w
    have hpres := MeasureTheory.measurePreserving_eval
      (fun w' : ActiveHist d m => stdComplexGaussianI (Fiber d m w')) w
    have hm : Measurable
        (fun Z : (∀ w' : ActiveHist d m, EuclideanSpace ℂ (Fiber d m w')) => Z w) :=
      measurable_pi_apply w
    have hcont : Continuous (fun z : EuclideanSpace ℂ (Fiber d m w) =>
        Complex.exp (((inner ℝ z (fiberSlice w T) : ℝ) : ℂ) * Complex.I)) := by fun_prop
    have h1 : ∫ Z, X w Z ∂(fiberGaussianPi d m) =
        charFun (stdComplexGaussianI (Fiber d m w)) (fiberSlice w T) := by
      rw [charFun_apply]
      conv_rhs => rw [← hpres.map_eq]
      exact (integral_map hm.aemeasurable
        (by rw [hpres.map_eq]; exact hcont.aestronglyMeasurable)).symm
    rw [h1, charFun_stdComplexGaussianI]
  have hexp_prod' : ∀ Z,
      Complex.exp (((inner ℝ (assembleFibers Z) T : ℝ) : ℂ) * Complex.I) =
        ∏ w : ActiveHist d m, X w Z := by
    intro Z
    rw [hinner_sum Z]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp_prod']
  rw [hindX.integral_fun_prod_eq_prod_integral hmeasX]
  change (∏ w : ActiveHist d m, ∫ Z, X w Z ∂(fiberGaussianPi d m)) = _
  simp_rw [hevalX]
  rw [← Complex.exp_sum]
  congr 1
  have hsum_norm := sum_norm_sq_fiberSlice T
  rw [← hsum_norm]
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- **Sub-lemma C3 (Exact Gaussian Law of `ψTilde Ψ Z` Under DFT Product Contractions)**:
For every fixed `Ψ : UnitSphere (d * tensorPowDim d m)` and any measurable `f : UnitSphere d → ℝ`,
`∫ Z, bornVecFun (dftProdFrame d m) f (ψTilde Ψ Z) ∂(fiberGaussianPi d m) =
  ∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag (empFreq Ψ) (empFreq_nonneg Ψ) (sum_empFreq Ψ)))`. -/
theorem integral_ψTilde_eq_gapMeasure_empFreq {d : ℕ} [NeZero d] (m : ℕ)
    (Ψ : UnitSphere (d * tensorPowDim d m))
    {f : UnitSphere d → ℝ} (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f) :
    ∫ Z, bornVecFun (dftProdFrame d m) f (ψTilde Ψ Z) ∂(fiberGaussianPi d m) =
      ∫ ψ, f ψ ∂(gapMeasure
        (DensityMatrix.diag (empFreq Ψ) (empFreq_nonneg Ψ) (sum_empFreq Ψ))) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let s : Fin (d * tensorPowDim d m) → ℝ := fun idx =>
    ‖fiberSlice (activeHistOf d m idx) Ψ.1‖ *
      (Real.sqrt (Fintype.card (Fiber d m (activeHistOf d m idx)) : ℝ))⁻¹
  have hs_nn : ∀ idx, 0 ≤ s idx := fun _ =>
    mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have htilde_eq : ψTilde Ψ = matApply (diagMat s) ∘ assembleFibers := by
    ext1 Z; ext idx
    simp [ψTilde, matApply, diagMat, Matrix.mulVec_diagonal, s, Complex.real_smul]
  have hmap_tilde : (fiberGaussianPi d m).map (ψTilde Ψ) =
      complexGaussian (diagMat (fun idx => (s idx) ^ 2)) := by
    rw [htilde_eq, ← Measure.map_map (measurable_matApply _) measurable_assembleFibers,
      map_assembleFibers_fiberGaussianPi]
    unfold complexGaussian
    have hsqrt : CFC.sqrt (diagMat (fun idx => (s idx) ^ 2)) = diagMat s := by
      rw [cfc_sqrt_diagMat (fun idx => sq_nonneg (s idx))]
      congr 1; ext1 idx
      exact Real.sqrt_sq (hs_nn idx)
    rw [hsqrt]
  have hs_sum_a : ∀ a : Fin d,
      ∑ k : Fin (tensorPowDim d m), (s (finProdFinEquiv (a, k))) ^ 2 = empFreq Ψ a := by
    intro a
    have hsys_filter : ∑ k : Fin (tensorPowDim d m), (s (finProdFinEquiv (a, k))) ^ 2 =
        ∑ idx : Fin (d * tensorPowDim d m),
          if sysIdx idx = a then (s idx) ^ 2 else 0 := by
      rw [← finProdFinEquiv.sum_comp
        (fun idx => if sysIdx idx = a then (s idx) ^ 2 else 0), Fintype.sum_prod_type]
      simp only [sysIdx_finProdFinEquiv]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    rw [hsys_filter, ← sum_over_fibers]
    have hfiber_s : ∀ w : ActiveHist d m,
        ∑ x : Fiber d m w, (if sysIdx x.1 = a then (s x.1) ^ 2 else 0) =
          ‖fiberSlice w Ψ.1‖ ^ 2 * ((w.1 a : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
      intro w
      have hD_pos : 0 < (Fintype.card (Fiber d m w) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hN_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
      have hs_const : ∀ x : Fiber d m w,
          (s x.1) ^ 2 = ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ) := by
        intro x
        rcases x with ⟨idx, hidx⟩
        have hw : activeHistOf d m idx = w := Subtype.ext hidx
        dsimp only [s]
        rw [hw, mul_pow, inv_pow, Real.sq_sqrt hD_pos.le, div_eq_mul_inv]
      have hcongr : ∑ x : Fiber d m w, (if sysIdx x.1 = a then (s x.1) ^ 2 else 0) =
          ∑ x : Fiber d m w,
            (‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) *
              (if sysIdx x.1 = a then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hs_const x]
        split_ifs <;> ring
      rw [hcongr, ← Finset.mul_sum]
      have hcard_cast : (∑ x : Fiber d m w, (if sysIdx x.1 = a then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hcard_cast]
      have hinc : ((m + 2 : ℕ) : ℝ) *
          ((Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card : ℝ) =
          (Fintype.card (Fiber d m w) : ℝ) * (w.1 a : ℝ) := by
        exact_mod_cast card_fiber_sysIdx_mul_eq w a
      have hrat : ((Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card : ℝ) /
          (Fintype.card (Fiber d m w) : ℝ) = (w.1 a : ℝ) / ((m + 2 : ℕ) : ℝ) := by
        rw [div_eq_div_iff hD_pos.ne' hN_pos.ne']
        linarith
      calc
        (‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) *
            ((Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card : ℝ)
            = ‖fiberSlice w Ψ.1‖ ^ 2 *
                (((Finset.univ.filter fun x : Fiber d m w => sysIdx x.1 = a).card : ℝ) /
                  (Fintype.card (Fiber d m w) : ℝ)) := by ring
        _ = ‖fiberSlice w Ψ.1‖ ^ 2 * ((w.1 a : ℝ) / ((m + 2 : ℕ) : ℝ)) := by rw [hrat]
    simp_rw [hfiber_s]
    dsimp only [empFreq]
    rw [← sum_over_fibers]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [x.2]; rfl
  let α : ℝ := (1 / (d : ℝ)) ^ (m + 1)
  have hα_pos : 0 < α := pow_pos (div_pos one_pos hd_pos) _
  let Bm := dftProdFrame d m
  have hmap_j : ∀ j : Fin (tensorPowDim d m),
      ((fiberGaussianPi d m).map (ψTilde Ψ)).map (partialInnerRight (Bm j)) =
        complexGaussian (α • diagMat (empFreq Ψ)) := by
    intro j
    rw [hmap_tilde]
    have : IsProbabilityMeasure
        ((complexGaussian (diagMat (fun idx => (s idx) ^ 2))).map
          (partialInnerRight (Bm j))) :=
      ⟨by rw [Measure.map_apply (measurable_partialInnerRight _) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hpsd_rhs : (α • diagMat (empFreq Ψ)).PosSemidef := by
      have heq : α • diagMat (empFreq Ψ) = diagMat (fun a => α * empFreq Ψ a) := by
        ext a₁ a₂
        by_cases h12 : a₁ = a₂
        · subst h12; simp [diagMat, Complex.real_smul]
        · simp [diagMat, Matrix.diagonal_apply_ne _ h12]
      rw [heq]
      exact posSemidef_diagMat (fun a => mul_nonneg hα_pos.le (empFreq_nonneg Ψ a))
    apply eq_complexGaussian_of_charFun hpsd_rhs
    intro t
    rw [charFun_apply, integral_map (measurable_partialInnerRight (Bm j)).aemeasurable (by fun_prop)]
    have hadj : ∀ Φ : CHilbert (d * tensorPowDim d m),
        inner ℝ (partialInnerRight (Bm j) Φ) t = inner ℝ Φ (kronVec t (Bm j)) := by
      intro Φ
      rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner]
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Pi.star_apply, partialInnerRight_apply, star_sum, star_mul', star_star,
        kronVec_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hadj, ← charFun_apply,
      charFun_complexGaussian (posSemidef_diagMat (fun idx => sq_nonneg (s idx)))
        (kronVec t (Bm j))]
    congr 2
    have hquad_lhs : (inner ℂ (kronVec t (Bm j))
        (matApply (diagMat (fun idx => (s idx) ^ 2)) (kronVec t (Bm j)))).re =
        α * ∑ a : Fin d, ‖t.ofLp a‖ ^ 2 * empFreq Ψ a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, matApply_ofLp, diagMat, Matrix.mulVec_diagonal, Complex.re_sum,
        Pi.star_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have hrow_a : ∀ a : Fin d,
          ∑ k : Fin (tensorPowDim d m),
            ((((s (finProdFinEquiv (a, k))) ^ 2 : ℝ) : ℂ) *
              (kronVec t (Bm j)).ofLp (finProdFinEquiv (a, k)) *
              star ((kronVec t (Bm j)).ofLp (finProdFinEquiv (a, k)))).re =
          α * (‖t.ofLp a‖ ^ 2 * empFreq Ψ a) := by
        intro a
        have hterm_k : ∀ k : Fin (tensorPowDim d m),
            ((((s (finProdFinEquiv (a, k))) ^ 2 : ℝ) : ℂ) *
              (kronVec t (Bm j)).ofLp (finProdFinEquiv (a, k)) *
              star ((kronVec t (Bm j)).ofLp (finProdFinEquiv (a, k)))).re =
            α * ‖t.ofLp a‖ ^ 2 * (s (finProdFinEquiv (a, k))) ^ 2 := by
          intro k
          rw [kronVec_apply, star_mul']
          have hnorm_c : ((((s (finProdFinEquiv (a, k))) ^ 2 : ℝ) : ℂ) *
              (t.ofLp a * (Bm j).ofLp k) *
              (star (t.ofLp a) * star ((Bm j).ofLp k))) =
              ((((s (finProdFinEquiv (a, k))) ^ 2 *
                ‖t.ofLp a‖ ^ 2 * ‖(Bm j).ofLp k‖ ^ 2 : ℝ)) : ℂ) := by
            have ht : t.ofLp a * star (t.ofLp a) = ((‖t.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
            have hB : (Bm j).ofLp k * star ((Bm j).ofLp k) =
                ((‖(Bm j).ofLp k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
            calc
              (((s (finProdFinEquiv (a, k))) ^ 2 : ℝ) : ℂ) *
                  (t.ofLp a * (Bm j).ofLp k) * (star (t.ofLp a) * star ((Bm j).ofLp k))
                  = (((s (finProdFinEquiv (a, k))) ^ 2 : ℝ) : ℂ) *
                      (t.ofLp a * star (t.ofLp a)) *
                      ((Bm j).ofLp k * star ((Bm j).ofLp k)) := by ring
              _ = ((((s (finProdFinEquiv (a, k))) ^ 2 *
                    ‖t.ofLp a‖ ^ 2 * ‖(Bm j).ofLp k‖ ^ 2 : ℝ)) : ℂ) := by
                    rw [ht, hB]; push_cast; ring
          rw [hnorm_c, Complex.ofReal_re]
          have hdft : ‖(Bm j).ofLp k‖ ^ 2 = α := norm_sq_dftProdFrame_apply m j k
          rw [hdft]; ring
        simp_rw [hterm_k, ← Finset.mul_sum, hs_sum_a a]
        ring
      simp_rw [hrow_a, ← Finset.mul_sum]
    have hquad_rhs : (inner ℂ t (matApply (α • diagMat (empFreq Ψ)) t)).re =
        α * ∑ a : Fin d, ‖t.ofLp a‖ ^ 2 * empFreq Ψ a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, matApply_ofLp, Matrix.smul_mulVec, diagMat, Matrix.mulVec_diagonal,
        Pi.smul_apply, Complex.real_smul, Complex.re_sum, Pi.star_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have ht : t.ofLp a * star (t.ofLp a) = ((‖t.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      have hmul : (α : ℂ) * ((empFreq Ψ a : ℂ) * t.ofLp a) * star (t.ofLp a) =
          (((α * (‖t.ofLp a‖ ^ 2 * empFreq Ψ a) : ℝ)) : ℂ) := by
        calc
          (α : ℂ) * ((empFreq Ψ a : ℂ) * t.ofLp a) * star (t.ofLp a)
              = (α : ℂ) * (empFreq Ψ a : ℂ) * (t.ofLp a * star (t.ofLp a)) := by ring
          _ = (((α * (‖t.ofLp a‖ ^ 2 * empFreq Ψ a) : ℝ)) : ℂ) := by
                rw [ht]; push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [hquad_lhs, hquad_rhs]
  have hF_cont : Continuous (homogExt f) := continuous_homogExt_of_lipschitz hf_bdd hf_lip
  have hBV_cont : Continuous (bornVecFun Bm f) := continuous_bornVecFun Bm hf_bdd hf_lip
  rw [← integral_map (measurable_ψTilde Ψ).aemeasurable hBV_cont.aestronglyMeasurable]
  dsimp only [bornVecFun]
  rw [integral_finsetSum]
  · set ρ_emp := DensityMatrix.diag (empFreq Ψ) (empFreq_nonneg Ψ) (sum_empFreq Ψ)
    have hterm_j : ∀ j : Fin (tensorPowDim d m),
        ∫ Φ, homogExt f (partialInnerRight (Bm j) Φ) ∂((fiberGaussianPi d m).map (ψTilde Ψ)) =
          α * ∫ ψ, f ψ ∂(gapMeasure ρ_emp) := by
      intro j
      rw [← integral_map (measurable_partialInnerRight (Bm j)).aemeasurable
        hF_cont.aestronglyMeasurable, hmap_j j]
      have hα_sq : α = (Real.sqrt α) ^ 2 := (Real.sq_sqrt hα_pos.le).symm
      rw [hα_sq,
        ← complexGaussian_map_smul_nonneg (posSemidef_diagMat (empFreq_nonneg Ψ))
          (Real.sqrt_nonneg α),
        integral_map (continuous_const_smul (Real.sqrt α)).measurable.aemeasurable
          hF_cont.aestronglyMeasurable]
      simp_rw [homogExt_smul_nonneg f (Real.sqrt_nonneg α), ← hα_sq]
      rw [integral_const_mul, integral_gapMeasure_eq_homogExt ρ_emp hf_lip.continuous.measurable]
      rfl
    simp_rw [hterm_j]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_tensorPowDim, nsmul_eq_mul,
      ← mul_assoc]
    have hcancel : ((d ^ (m + 1) : ℕ) : ℝ) * α = 1 := by
      dsimp only [α]
      push_cast
      rw [← mul_pow, mul_one_div_cancel hd_pos.ne', one_pow]
    rw [hcancel, one_mul]
  · intro j _
    rw [hmap_tilde]
    refine (integrable_norm_sq_complexGaussian _).mono'
      (hF_cont.comp (continuous_partialInnerRight (Bm j))).aestronglyMeasurable
      (ae_of_all _ fun Φ => ?_)
    rw [Real.norm_eq_abs, homogExt, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hle1 : ‖partialInnerRight (Bm j) Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
      rw [← sum_norm_sq_partialInnerRight Bm Φ]
      exact Finset.single_le_sum (f := fun k => ‖partialInnerRight (Bm k) Φ‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    calc
      ‖partialInnerRight (Bm j) Φ‖ ^ 2 * |f (projSphere (partialInnerRight (Bm j) Φ))|
          ≤ ‖partialInnerRight (Bm j) Φ‖ ^ 2 * 1 := by gcongr; exact hf_bdd _
      _ ≤ ‖Φ‖ ^ 2 := by linarith

/-- **Main Finite-`m` Non-Asymptotic DFT Product-Basis Coupling Theorem**:
For any diagonal density matrix `diag p`, any `m : ℕ` (`N = m + 2`), any `1`-Lipschitz
`[-1, 1]`-valued `f`, any probability measure `μ_sys` on `𝕊(ℂ^d)`, and any probability measure `ν`
on `𝕊(ℂ^{d * tensorPowDim d m})` satisfying:
* Born heredity discrepancy `|∫ f ∂μ_sys - ∫ f ∂(bornConditionalMeasure (dftProdFrame d m) ν)| ≤ ε₃`,
* Block-unitary covariance discrepancy `≤ 4 * ε₂` on `bornTestFun (dftProdFrame d m) f`,
* Total `ℓ¹` diagonal first-moment discrepancy `≤ ε₁_tot`,
we have
`|∫ f ∂μ_sys - ∫ f ∂GAP(diag p)| ≤ ε₃ + 4 * ε₂ +
  4 * √((∑ a, (p a)^{m + 2}) + 1 / (m + 2) + ε₁_tot) +
  4 * √(√(d * (1 / (m + 2) + 2 * ε₁_tot)))`. -/
theorem abs_integral_sub_gapMeasure_of_dft_heredity_le {d : ℕ} [NeZero d]
    {p : Fin d → ℝ} (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1) (m : ℕ)
    (μ_sys : Measure (UnitSphere d)) [IsProbabilityMeasure μ_sys]
    (ν : Measure (UnitSphere (d * tensorPowDim d m))) [IsProbabilityMeasure ν]
    {f : UnitSphere d → ℝ}
    (hf_bdd : ∀ ψ, |f ψ| ≤ 1) (hf_lip : LipschitzWith 1 f)
    {ε₁_tot ε₂ ε₃ : ℝ}
    (hhered : |(∫ ψ, f ψ ∂μ_sys) -
      (∫ ψ, f ψ ∂(bornConditionalMeasure (dftProdFrame d m) ν))| ≤ ε₃)
    (hcov : ∀ U : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ),
      |(∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ ∂(ν.map (unitarySphereAct (blockUnitary U)))) -
        (∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ ∂ν)| ≤ 4 * ε₂)
    (hmom : (∑ idx : Fin (d * tensorPowDim d m),
      |(∫ Ψ : UnitSphere (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) -
        (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))|) ≤ ε₁_tot) :
    |(∫ ψ, f ψ ∂μ_sys) -
      (∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum)))| ≤
      ε₃ + 4 * ε₂ +
        4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁_tot) +
        4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot))) := by
  let Bm := dftProdFrame d m
  let Gf := bornTestFun Bm f
  have hGf_cont : Continuous Gf := continuous_bornTestFun Bm hf_bdd hf_lip
  have hGf_bdd : ∀ Ψ, |Gf Ψ| ≤ 1 := abs_bornTestFun_le_one Bm hf_bdd
  have hborn_eq : ∫ ψ, f ψ ∂(bornConditionalMeasure Bm ν) = ∫ Ψ, Gf Ψ ∂ν :=
    integral_bornConditionalMeasure Bm ν hf_lip.continuous.measurable ⟨1, hf_bdd⟩
  -- 1. Fubini over `fiberHaarPi d m × ν`
  have hpair_cont : Continuous
      (fun q : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) ×
        UnitSphere (d * tensorPowDim d m) =>
          Gf (unitarySphereAct (blockUnitary q.1) q.2)) :=
    hGf_cont.comp
      (continuous_unitarySphereAct_pair.comp
        ((continuous_blockUnitary.comp continuous_fst).prodMk continuous_snd))
  have hpair_meas : Measurable
      (fun q : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) ×
        UnitSphere (d * tensorPowDim d m) =>
          Gf (unitarySphereAct (blockUnitary q.1) q.2)) :=
    hpair_cont.measurable
  have hpair_int : Integrable
      (fun q : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ) ×
        UnitSphere (d * tensorPowDim d m) =>
          Gf (unitarySphereAct (blockUnitary q.1) q.2))
      ((fiberHaarPi d m).prod ν) :=
    Integrable.of_bound hpair_meas.aestronglyMeasurable 1
      (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hGf_bdd _)
  have hfub : ∫ U, (∫ Ψ, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂ν) ∂(fiberHaarPi d m) =
      ∫ Ψ, (∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) ∂ν :=
    (integral_prod _ hpair_int).symm.trans (integral_prod_symm _ hpair_int)
  -- 2. Block-unitary covariance discrepancy `≤ 4 * ε₂`
  have hstep_cov : |(∫ Ψ, Gf Ψ ∂ν) -
      ∫ Ψ, (∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) ∂ν| ≤ 4 * ε₂ := by
    rw [← hfub]
    have hconst : ∫ Ψ, Gf Ψ ∂ν = ∫ _U, (∫ Ψ, Gf Ψ ∂ν) ∂(fiberHaarPi d m) := by simp
    have hint_U : Integrable (fun U => ∫ Ψ, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂ν)
        (fiberHaarPi d m) := hpair_int.integral_prod_left
    conv_lhs => rw [hconst, ← integral_sub (integrable_const _) hint_U]
    calc
      |∫ U, ((∫ Ψ, Gf Ψ ∂ν) - ∫ Ψ, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂ν)
          ∂(fiberHaarPi d m)|
          ≤ ∫ U, |(∫ Ψ, Gf Ψ ∂ν) - ∫ Ψ, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂ν|
              ∂(fiberHaarPi d m) := abs_integral_le_integral_abs
      _ ≤ ∫ _U, (4 * ε₂) ∂(fiberHaarPi d m) := by
            refine integral_mono ((integrable_const _).sub hint_U).abs (integrable_const _)
              fun U => ?_
            rw [abs_sub_comm,
              ← integral_map (measurable_unitarySphereAct (blockUnitary U)).aemeasurable
                hGf_cont.aestronglyMeasurable]
            exact hcov U
      _ = 4 * ε₂ := by simp
  -- 3. Pointwise in `Ψ`, replace Haar fiber average by `GAP(diag (empFreq Ψ))` up to radial error
  let R : UnitSphere (d * tensorPowDim d m) → ℝ := fun Ψ =>
    ∑ w : ActiveHist d m, ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)
  let I_emp : UnitSphere (d * tensorPowDim d m) → ℝ := fun Ψ =>
    ∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag (empFreq Ψ) (empFreq_nonneg Ψ) (sum_empFreq Ψ)))
  have hR_cont : Continuous R := by
    refine continuous_finsetSum Finset.univ fun w _ => ?_
    have hslice_cont : Continuous (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
        fiberSlice w Ψ.1) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun x => ?_)
      exact (PiLp.continuous_apply 2 _ x.1).comp continuous_subtype_val
    exact ((continuous_norm.comp hslice_cont).pow 2).div_const _
  have hR_nn : ∀ Ψ, 0 ≤ R Ψ := fun _ =>
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hR_le1 : ∀ Ψ, R Ψ ≤ 1 := by
    intro Ψ
    calc
      R Ψ ≤ ∑ w : ActiveHist d m, ‖fiberSlice w Ψ.1‖ ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hD_ge1 : (1 : ℝ) ≤ (Fintype.card (Fiber d m w) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Fiber d m w)
        exact div_le_self (sq_nonneg _) hD_ge1
      _ = 1 := by rw [sum_norm_sq_fiberSlice, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
  have hI_emp_cont : Continuous I_emp := by
    rw [Metric.continuous_iff]
    intro Ψ₀ ε hε
    have heF_cont : ∀ a : Fin d, Continuous (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
        empFreq Ψ a) := fun a =>
      continuous_finsetSum Finset.univ fun idx _ =>
        (((continuous_norm.comp ((PiLp.continuous_apply 2 _ idx).comp
          continuous_subtype_val)).pow 2).mul continuous_const)
    have hsum_cont : Continuous (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
        ∑ a : Fin d, |empFreq Ψ a - empFreq Ψ₀ a|) :=
      continuous_finsetSum Finset.univ fun a _ =>
        ((heF_cont a).sub continuous_const).abs
    have h0 : (∑ a : Fin d, |empFreq Ψ₀ a - empFreq Ψ₀ a|) = 0 := by simp
    have hnhds := hsum_cont.tendsto Ψ₀
    rw [h0, Metric.tendsto_nhds_nhds] at hnhds
    obtain ⟨δ, hδ_pos, hδ⟩ := hnhds ((ε / 5) ^ 2) (by positivity)
    refine ⟨δ, hδ_pos, fun Ψ hΨ => ?_⟩
    have hl1_lt : ∑ a : Fin d, |empFreq Ψ a - empFreq Ψ₀ a| < (ε / 5) ^ 2 := by
      have h := hδ hΨ
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h
    rw [Real.dist_eq]
    calc
      |I_emp Ψ - I_emp Ψ₀|
          ≤ 4 * Real.sqrt (∑ a : Fin d, |empFreq Ψ a - empFreq Ψ₀ a|) :=
            abs_integral_gapMeasure_diag_sub_le_l1
              (empFreq_nonneg Ψ) (sum_empFreq Ψ) (empFreq_nonneg Ψ₀) (sum_empFreq Ψ₀)
              hf_bdd hf_lip
      _ ≤ 4 * Real.sqrt ((ε / 5) ^ 2) := by
            gcongr
      _ = (4 / 5) * ε := by
            rw [Real.sqrt_sq (by positivity)]; ring
      _ < ε := by linarith
  have hI_emp_bdd : ∀ Ψ, |I_emp Ψ| ≤ 1 := by
    intro Ψ
    dsimp only [I_emp]
    calc
      |∫ ψ, f ψ ∂(gapMeasure _)| ≤ ∫ ψ, |f ψ| ∂(gapMeasure _) := abs_integral_le_integral_abs
      _ ≤ ∫ _ψ, (1 : ℝ) ∂(gapMeasure _) :=
            integral_mono
              (Integrable.of_bound hf_lip.continuous.abs.aestronglyMeasurable 1
                (ae_of_all _ fun _ => by simp [hf_bdd]))
              (integrable_const 1) (fun _ => hf_bdd _)
      _ = 1 := by simp
  have hpt_rad : ∀ Ψ : UnitSphere (d * tensorPowDim d m),
      |(∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) - I_emp Ψ| ≤
        4 * Real.sqrt (R Ψ) := by
    intro Ψ
    dsimp only [I_emp]
    rw [integral_blockUnitary_haar_eq_gaussian Ψ hGf_cont,
      ← integral_ψTilde_eq_gapMeasure_empFreq m Ψ hf_bdd hf_lip]
    exact abs_integral_ψUnit_sub_ψTilde_le m Ψ hf_bdd hf_lip
  -- 4. Bound `∫ Ψ, 4 * √(R Ψ) ∂ν`
  let monoIdx : Fin d → Fin (d * tensorPowDim d m) :=
    fun a => (totTupleEquiv d m).symm (fun _ => a)
  have hmono_inj : Function.Injective monoIdx := by
    intro a₁ a₂ h12
    have hfun : (fun _ : Fin (m + 2) => a₁) = (fun _ : Fin (m + 2) => a₂) := by
      simpa [monoIdx] using congr_arg (totTupleEquiv d m) h12
    exact congr_fun hfun 0
  have hR_pt_le : ∀ Ψ : UnitSphere (d * tensorPowDim d m),
      R Ψ ≤ (∑ a : Fin d, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2) + 1 / ((m + 2 : ℕ) : ℝ) := by
    intro Ψ
    classical
    let isMono : ActiveHist d m → Prop := fun w => ∃ a : Fin d, w.1 a = m + 2
    have hsplit : R Ψ =
        (∑ w ∈ Finset.univ.filter isMono,
          ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) +
        (∑ w ∈ Finset.univ.filter (fun w => ¬ isMono w),
          ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) := by
      dsimp only [R]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ isMono _).symm
    have hnonmono_le :
        (∑ w ∈ Finset.univ.filter (fun w => ¬ isMono w),
          ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) ≤
        1 / ((m + 2 : ℕ) : ℝ) := by
      have hN_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
      calc
        (∑ w ∈ Finset.univ.filter (fun w => ¬ isMono w),
            ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ))
            ≤ ∑ w ∈ Finset.univ.filter (fun w => ¬ isMono w),
                ‖fiberSlice w Ψ.1‖ ^ 2 / ((m + 2 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun w hw => ?_
              have hnot : ¬ ∃ a : Fin d, w.1 a = m + 2 := (Finset.mem_filter.mp hw).2
              have hlt : ∀ a : Fin d, w.1 a < m + 2 := by
                intro a
                obtain ⟨⟨idx₀, hidx₀⟩⟩ := instNonemptyFiber w
                have hle : w.1 a ≤ m + 2 := by
                  rw [← hidx₀, ← sum_histOfTuple (totTupleEquiv d m idx₀)]
                  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
                exact lt_of_le_of_ne hle (fun heq => hnot ⟨a, heq⟩)
              have hcard_ge : ((m + 2 : ℕ) : ℝ) ≤ (Fintype.card (Fiber d m w) : ℝ) := by
                exact_mod_cast card_fiber_ge_of_nonmono w hlt
              exact div_le_div_of_nonneg_left (sq_nonneg _) hN_pos hcard_ge
        _ = (∑ w ∈ Finset.univ.filter (fun w => ¬ isMono w), ‖fiberSlice w Ψ.1‖ ^ 2) /
              ((m + 2 : ℕ) : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ (∑ w : ActiveHist d m, ‖fiberSlice w Ψ.1‖ ^ 2) / ((m + 2 : ℕ) : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hN_pos.le
              exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
        _ = 1 / ((m + 2 : ℕ) : ℝ) := by
              rw [sum_norm_sq_fiberSlice, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
    have hmono_le :
        (∑ w ∈ Finset.univ.filter isMono,
          ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ)) ≤
        ∑ a : Fin d, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 := by
      calc
        (∑ w ∈ Finset.univ.filter isMono,
            ‖fiberSlice w Ψ.1‖ ^ 2 / (Fintype.card (Fiber d m w) : ℝ))
            ≤ ∑ w ∈ Finset.univ.filter isMono, ‖fiberSlice w Ψ.1‖ ^ 2 := by
              refine Finset.sum_le_sum fun w _ => ?_
              have hD_ge1 : (1 : ℝ) ≤ (Fintype.card (Fiber d m w) : ℝ) := by
                exact_mod_cast Fintype.card_pos (α := Fiber d m w)
              exact div_le_self (sq_nonneg _) hD_ge1
        _ = ∑ w ∈ Finset.univ.filter isMono, ∑ x : Fiber d m w, ‖Ψ.1.ofLp x.1‖ ^ 2 := by
              refine Finset.sum_congr rfl fun w _ => EuclideanSpace.norm_sq_eq _
        _ ≤ ∑ a : Fin d, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 := by
              have hsub_idx : ∀ w ∈ Finset.univ.filter isMono, ∀ x : Fiber d m w,
                  x.1 ∈ Finset.univ.image monoIdx := by
                intro w hw x
                obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hw).2
                rw [Finset.mem_image]
                exact ⟨a, Finset.mem_univ a, (fiber_eq_singleton_of_mono ha x).symm⟩
              have h1 : (∑ w ∈ Finset.univ.filter isMono,
                  ∑ x : Fiber d m w, ‖Ψ.1.ofLp x.1‖ ^ 2) =
                  ∑ idx : Fin (d * tensorPowDim d m),
                    if activeHistOf d m idx ∈ Finset.univ.filter isMono then
                      ‖Ψ.1.ofLp idx‖ ^ 2 else 0 := by
                rw [← sum_over_fibers, Finset.sum_filter]
                refine Finset.sum_congr rfl fun w _ => ?_
                by_cases hmw : isMono w
                · have hmem : w ∈ Finset.univ.filter isMono :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmw⟩
                  have hmw' : ∃ a : Fin d, w.1 a = m + 2 := hmw
                  simp only [hmw', ↓reduceIte]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  have hx_w : activeHistOf d m x.1 = w := Subtype.ext x.2
                  rw [hx_w]
                  simp only [hmem, ↓reduceIte]
                · have hmw' : ¬ ∃ a : Fin d, w.1 a = m + 2 := hmw
                  simp only [hmw', ↓reduceIte]
                  refine (Finset.sum_eq_zero fun x _ => ?_).symm
                  have hx_w : activeHistOf d m x.1 = w := Subtype.ext x.2
                  have hnot : w ∉ Finset.univ.filter isMono := fun h =>
                    hmw (Finset.mem_filter.mp h).2
                  rw [hx_w]
                  simp only [hnot, ↓reduceIte]
              rw [h1, ← Finset.sum_filter,
                ← Finset.sum_image (f := fun idx => ‖Ψ.1.ofLp idx‖ ^ 2)
                  (fun _ _ _ _ h => hmono_inj h)]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
              intro idx hidx
              have hmem_w : activeHistOf d m idx ∈ Finset.univ.filter isMono :=
                (Finset.mem_filter.mp hidx).2
              exact hsub_idx (activeHistOf d m idx) hmem_w ⟨idx, rfl⟩
    linarith
  have hint_coord_sq : ∀ idx : Fin (d * tensorPowDim d m),
      Integrable (fun Ψ : UnitSphere (d * tensorPowDim d m) => ‖Ψ.1.ofLp idx‖ ^ 2) ν :=
    fun idx => Integrable.of_bound
      (((continuous_norm.comp ((PiLp.continuous_apply 2 _ idx).comp
        continuous_subtype_val)).pow 2).aestronglyMeasurable)
      1 (ae_of_all _ fun Ψ => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 : ‖Ψ.1.ofLp idx‖ ^ 2 ≤ ‖Ψ.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun k => ‖Ψ.1.ofLp k‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
        rwa [mem_sphere_zero_iff_norm.mp Ψ.2, one_pow] at h1)
  have hR_int_le : ∫ Ψ, R Ψ ∂ν ≤
      (∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁_tot := by
    have hR_int : Integrable R ν :=
      Integrable.of_bound hR_cont.aestronglyMeasurable 1
        (ae_of_all _ fun Ψ => by rw [Real.norm_of_nonneg (hR_nn Ψ)]; exact hR_le1 Ψ)
    have hmono_int : Integrable (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
        (∑ a : Fin d, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2) + 1 / ((m + 2 : ℕ) : ℝ)) ν :=
      (integrable_finsetSum _ fun a _ => hint_coord_sq (monoIdx a)).add (integrable_const _)
    have h1 : ∫ Ψ, R Ψ ∂ν ≤
        (∑ a : Fin d, ∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) + 1 / ((m + 2 : ℕ) : ℝ) := by
      calc
        ∫ Ψ, R Ψ ∂ν ≤ ∫ Ψ, ((∑ a : Fin d, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2) +
            1 / ((m + 2 : ℕ) : ℝ)) ∂ν := integral_mono hR_int hmono_int hR_pt_le
        _ = (∑ a : Fin d, ∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) + 1 / ((m + 2 : ℕ) : ℝ) := by
              rw [integral_add (integrable_finsetSum _ fun a _ => hint_coord_sq (monoIdx a))
                (integrable_const _),
                integral_finsetSum _ fun a _ => hint_coord_sq (monoIdx a), integral_const]
              simp
    have hmono_prod : ∀ a : Fin d,
        ∏ t : Fin (m + 2), p (totTupleEquiv d m (monoIdx a) t) = (p a) ^ (m + 2) := by
      intro a
      dsimp only [monoIdx]
      rw [Equiv.apply_symm_apply]
      simp
    have hmono_err : (∑ a : Fin d, ∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) ≤
        (∑ a : Fin d, (p a) ^ (m + 2)) + ε₁_tot := by
      have hpt_a : ∀ a : Fin d,
          ∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν ≤
            (p a) ^ (m + 2) +
              |(∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) -
                (∏ t : Fin (m + 2), p (totTupleEquiv d m (monoIdx a) t))| := by
        intro a
        rw [hmono_prod a]
        linarith [le_abs_self ((∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) - (p a) ^ (m + 2))]
      calc
        (∑ a : Fin d, ∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν)
            ≤ (∑ a : Fin d, (p a) ^ (m + 2)) +
                ∑ a : Fin d,
                  |(∫ Ψ, ‖Ψ.1.ofLp (monoIdx a)‖ ^ 2 ∂ν) -
                    (∏ t : Fin (m + 2), p (totTupleEquiv d m (monoIdx a) t))| := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun a _ => hpt_a a
        _ ≤ (∑ a : Fin d, (p a) ^ (m + 2)) + ε₁_tot := by
              gcongr
              rw [← Finset.sum_image
                (f := fun idx : Fin (d * tensorPowDim d m) =>
                  |(∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) -
                    (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))|)
                (fun _ _ _ _ h => hmono_inj h)]
              exact (Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans hmom
    linarith
  have hstep_rad :
      |(∫ Ψ, (∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) ∂ν) -
        ∫ Ψ, I_emp Ψ ∂ν| ≤
      4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁_tot) := by
    have hint_haar_Ψ : Integrable
        (fun Ψ => ∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) ν :=
      hpair_int.swap.integral_prod_left
    have hint_Iemp : Integrable I_emp ν :=
      Integrable.of_bound hI_emp_cont.aestronglyMeasurable 1
        (ae_of_all _ fun Ψ => by simpa [Real.norm_eq_abs] using hI_emp_bdd Ψ)
    have hR_int : Integrable R ν :=
      Integrable.of_bound hR_cont.aestronglyMeasurable 1
        (ae_of_all _ fun Ψ => by rw [Real.norm_of_nonneg (hR_nn Ψ)]; exact hR_le1 Ψ)
    have hsqrtR_int : Integrable (fun Ψ => 4 * Real.sqrt (R Ψ)) ν :=
      Integrable.of_bound ((Real.continuous_sqrt.comp hR_cont).const_mul 4).aestronglyMeasurable
        4 (ae_of_all _ fun Ψ => by
          rw [Real.norm_of_nonneg (by positivity)]
          calc
            4 * Real.sqrt (R Ψ) ≤ 4 * Real.sqrt 1 := by gcongr; exact hR_le1 Ψ
            _ = 4 := by simp)
    rw [← integral_sub hint_haar_Ψ hint_Iemp]
    calc
      |∫ Ψ, ((∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) - I_emp Ψ) ∂ν|
          ≤ ∫ Ψ, |(∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) -
              I_emp Ψ| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ Ψ, 4 * Real.sqrt (R Ψ) ∂ν :=
            integral_mono (hint_haar_Ψ.sub hint_Iemp).abs hsqrtR_int hpt_rad
      _ = 4 * ∫ Ψ, Real.sqrt (R Ψ) ∂ν := integral_const_mul _ _
      _ ≤ 4 * Real.sqrt (∫ Ψ, R Ψ ∂ν) :=
            mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hR_nn hR_int) (by norm_num)
      _ ≤ 4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁_tot) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_int_le) (by norm_num)
  -- 5. Bound `|∫ Ψ, I_emp Ψ ∂ν - ∫ ψ, f ψ ∂GAP(diag p)|` via multinomial variance
  set I_p : ℝ := ∫ ψ, f ψ ∂(gapMeasure (DensityMatrix.diag p hp_nn hp_sum))
  let V : UnitSphere (d * tensorPowDim d m) → ℝ := fun Ψ =>
    (d : ℝ) * ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2
  have hV_nn : ∀ Ψ, 0 ≤ V Ψ := fun _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hV_cont : Continuous V := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun a _ => ?_)
    have heF : Continuous (fun Ψ : UnitSphere (d * tensorPowDim d m) => empFreq Ψ a) :=
      continuous_finsetSum Finset.univ fun idx _ =>
        (((continuous_norm.comp ((PiLp.continuous_apply 2 _ idx).comp
          continuous_subtype_val)).pow 2).mul continuous_const)
    exact (heF.sub continuous_const).pow 2
  have hV_le : ∀ Ψ, V Ψ ≤ 2 * (d : ℝ) := by
    intro Ψ
    dsimp only [V]
    have h2 : ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2 ≤ 2 := by
      have hterm_le : ∀ a : Fin d, (empFreq Ψ a - p a) ^ 2 ≤ empFreq Ψ a + p a := by
        intro a
        have he1 : empFreq Ψ a ≤ 1 := by
          rw [← sum_empFreq Ψ]
          exact Finset.single_le_sum (fun b _ => empFreq_nonneg Ψ b) (Finset.mem_univ a)
        have hp1 : p a ≤ 1 := by
          rw [← hp_sum]
          exact Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)
        nlinarith [empFreq_nonneg Ψ a, hp_nn a]
      calc
        ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2 ≤ ∑ a : Fin d, (empFreq Ψ a + p a) :=
          Finset.sum_le_sum fun a _ => hterm_le a
        _ = 2 := by rw [Finset.sum_add_distrib, sum_empFreq, hp_sum]; norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hV_int : Integrable V ν :=
    Integrable.of_bound hV_cont.aestronglyMeasurable (2 * (d : ℝ))
      (ae_of_all _ fun Ψ => by rw [Real.norm_of_nonneg (hV_nn Ψ)]; exact hV_le Ψ)
  have hpt_emp : ∀ Ψ : UnitSphere (d * tensorPowDim d m),
      |I_emp Ψ - I_p| ≤ 4 * Real.sqrt (Real.sqrt (V Ψ)) := by
    intro Ψ
    have hl1 := abs_integral_gapMeasure_diag_sub_le_l1
      (empFreq_nonneg Ψ) (sum_empFreq Ψ) hp_nn hp_sum hf_bdd hf_lip
    have hcs_l1 : ∑ a : Fin d, |empFreq Ψ a - p a| ≤ Real.sqrt (V Ψ) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin d => (1 : ℝ)) (fun a : Fin d => |empFreq Ψ a - p a|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hsq
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    exact hl1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcs_l1) (by norm_num))
  have hV_int_le : ∫ Ψ, V Ψ ∂ν ≤ (d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot) := by
    have hjensen : ∀ (Ψ : UnitSphere (d * tensorPowDim d m)) (a : Fin d),
        (empFreq Ψ a - p a) ^ 2 ≤
          ∑ idx : Fin (d * tensorPowDim d m),
            ‖Ψ.1.ofLp idx‖ ^ 2 *
              ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2 := by
      intro Ψ a
      have hdiff_eq : empFreq Ψ a - p a =
          ∑ idx : Fin (d * tensorPowDim d m),
            ‖Ψ.1.ofLp idx‖ *
              (‖Ψ.1.ofLp idx‖ * ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a)) := by
        have hnorm1 : ∑ idx : Fin (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
        dsimp only [empFreq]
        conv_lhs => rw [← one_mul (p a), ← hnorm1, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      rw [hdiff_eq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun idx : Fin (d * tensorPowDim d m) => ‖Ψ.1.ofLp idx‖)
        (fun idx : Fin (d * tensorPowDim d m) =>
          ‖Ψ.1.ofLp idx‖ * ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a))
      have hnorm1 : ∑ idx : Fin (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp Ψ.2, one_pow]
      rw [hnorm1, one_mul] at hcs
      refine hcs.trans ?_
      refine le_of_eq (Finset.sum_congr rfl fun idx _ => by ring)
    have hcoeff_sum_le2 : ∀ idx : Fin (d * tensorPowDim d m),
        ∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2 ≤ 2 := by
      intro idx
      have hN_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
      have hq_sum : ∑ a : Fin d, (histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 := by
        dsimp only [histOfIdx]
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_histOfTuple, div_self hN_pos.ne']
      calc
        ∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2
            ≤ ∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) + p a) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have hq_nn : 0 ≤ (histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
              have hq1 : (histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
                rw [← hq_sum]
                exact Finset.single_le_sum
                  (f := fun b : Fin d => (histOfIdx d m idx b : ℝ) / ((m + 2 : ℕ) : ℝ))
                  (fun _ _ => by positivity) (Finset.mem_univ a)
              have hp1 : p a ≤ 1 := by
                rw [← hp_sum]
                exact Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)
              nlinarith [hp_nn a]
        _ = 2 := by rw [Finset.sum_add_distrib, hq_sum, hp_sum]; norm_num
    have hsum_var_le :
        ∫ Ψ, (∑ a : Fin d, (empFreq Ψ a - p a) ^ 2) ∂ν ≤
          1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot := by
      let W : UnitSphere (d * tensorPowDim d m) → ℝ := fun Ψ =>
        ∑ idx : Fin (d * tensorPowDim d m),
          ‖Ψ.1.ofLp idx‖ ^ 2 *
            (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2)
      have hW_int : Integrable W ν :=
        integrable_finsetSum _ fun idx _ => (hint_coord_sq idx).mul_const _
      have hsubV_int : Integrable
          (fun Ψ : UnitSphere (d * tensorPowDim d m) => ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2) ν :=
        integrable_finsetSum _ fun a _ => by
          have heF : Continuous (fun Ψ : UnitSphere (d * tensorPowDim d m) => empFreq Ψ a) :=
            continuous_finsetSum Finset.univ fun idx _ =>
              (((continuous_norm.comp ((PiLp.continuous_apply 2 _ idx).comp
                continuous_subtype_val)).pow 2).mul continuous_const)
          exact Integrable.of_bound ((heF.sub continuous_const).pow 2).aestronglyMeasurable 4
            (ae_of_all _ fun Ψ => by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have he1 : empFreq Ψ a ≤ 1 := by
                rw [← sum_empFreq Ψ]
                exact Finset.single_le_sum (fun b _ => empFreq_nonneg Ψ b) (Finset.mem_univ a)
              have hp1 : p a ≤ 1 := by
                rw [← hp_sum]
                exact Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)
              nlinarith [empFreq_nonneg Ψ a, hp_nn a])
      have hpt_W : ∀ Ψ, ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2 ≤ W Ψ := by
        intro Ψ
        calc
          ∑ a : Fin d, (empFreq Ψ a - p a) ^ 2
              ≤ ∑ a : Fin d, ∑ idx : Fin (d * tensorPowDim d m),
                  ‖Ψ.1.ofLp idx‖ ^ 2 *
                    ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2 :=
                Finset.sum_le_sum fun a _ => hjensen Ψ a
          _ = W Ψ := by
                dsimp only [W]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun idx _ => (Finset.mul_sum _ _ _).symm
      have hW_eval : ∫ Ψ, W Ψ ∂ν ≤ 1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot := by
        dsimp only [W]
        rw [integral_finsetSum _ fun idx _ => (hint_coord_sq idx).mul_const _]
        simp_rw [integral_mul_const]
        have hsplit_idx : ∀ idx : Fin (d * tensorPowDim d m),
            (∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) *
              (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2) ≤
            (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)) *
              (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2) +
            2 * |(∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) -
              (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))| := by
          intro idx
          set c_idx := ∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2
          have hc_nn : 0 ≤ c_idx := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hc_le2 : c_idx ≤ 2 := hcoeff_sum_le2 idx
          set m_idx := ∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν
          set p_idx := ∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)
          have h1 : (m_idx - p_idx) * c_idx ≤ |m_idx - p_idx| * c_idx :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hc_nn
          have h2 : |m_idx - p_idx| * c_idx ≤ |m_idx - p_idx| * 2 :=
            mul_le_mul_of_nonneg_left hc_le2 (abs_nonneg _)
          linarith
        have hexact_sum :
            (∑ idx : Fin (d * tensorPowDim d m),
              (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)) *
                (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2)) ≤
            1 / ((m + 2 : ℕ) : ℝ) := by
          have hswap :
              (∑ idx : Fin (d * tensorPowDim d m),
                (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)) *
                  (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2)) =
              ∑ a : Fin d, p a * (1 - p a) / ((m + 2 : ℕ) : ℝ) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => sum_multinomial_var_eq hp_sum m a
          rw [hswap, ← Finset.sum_div]
          have hN_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
          refine div_le_div_of_nonneg_right ?_ hN_pos.le
          rw [← hp_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          have hp1 : p a ≤ 1 := by
            rw [← hp_sum]
            exact Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)
          nlinarith [hp_nn a]
        calc
          ∑ idx : Fin (d * tensorPowDim d m),
              (∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) *
                (∑ a : Fin d, ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2)
              ≤ (∑ idx : Fin (d * tensorPowDim d m),
                  (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t)) *
                    (∑ a : Fin d,
                      ((histOfIdx d m idx a : ℝ) / ((m + 2 : ℕ) : ℝ) - p a) ^ 2)) +
                2 * ∑ idx : Fin (d * tensorPowDim d m),
                  |(∫ Ψ, ‖Ψ.1.ofLp idx‖ ^ 2 ∂ν) -
                    (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))| := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_le_sum fun idx _ => hsplit_idx idx
          _ ≤ 1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot := by
                linarith [hexact_sum, hmom]
      exact (integral_mono hsubV_int hW_int hpt_W).trans hW_eval
    dsimp only [V]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hsum_var_le (Nat.cast_nonneg _)
  have hstep_emp : |(∫ Ψ, I_emp Ψ ∂ν) - I_p| ≤
      4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot))) := by
    have hint_Iemp : Integrable I_emp ν :=
      Integrable.of_bound hI_emp_cont.aestronglyMeasurable 1
        (ae_of_all _ fun Ψ => by simpa [Real.norm_eq_abs] using hI_emp_bdd Ψ)
    have hsqrtV_int : Integrable (fun Ψ => Real.sqrt (V Ψ)) ν :=
      Integrable.of_bound (Real.continuous_sqrt.comp hV_cont).aestronglyMeasurable
        (Real.sqrt (2 * (d : ℝ)))
        (ae_of_all _ fun Ψ => by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          exact Real.sqrt_le_sqrt (hV_le Ψ))
    have hsqrt2V_int : Integrable (fun Ψ => 4 * Real.sqrt (Real.sqrt (V Ψ))) ν :=
      Integrable.of_bound
        ((Real.continuous_sqrt.comp (Real.continuous_sqrt.comp hV_cont)).const_mul
          4).aestronglyMeasurable
        (4 * Real.sqrt (Real.sqrt (2 * (d : ℝ))))
        (ae_of_all _ fun Ψ => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hV_le Ψ))) (by norm_num))
    have hconst_Ip : I_p = ∫ _Ψ, I_p ∂ν := by simp
    conv_lhs => rw [hconst_Ip, ← integral_sub hint_Iemp (integrable_const I_p)]
    calc
      |∫ Ψ, (I_emp Ψ - I_p) ∂ν|
          ≤ ∫ Ψ, |I_emp Ψ - I_p| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ Ψ, 4 * Real.sqrt (Real.sqrt (V Ψ)) ∂ν :=
            integral_mono (hint_Iemp.sub (integrable_const I_p)).abs hsqrt2V_int hpt_emp
      _ = 4 * ∫ Ψ, Real.sqrt (Real.sqrt (V Ψ)) ∂ν := integral_const_mul _ _
      _ ≤ 4 * Real.sqrt (∫ Ψ, Real.sqrt (V Ψ) ∂ν) :=
            mul_le_mul_of_nonneg_left
              (integral_sqrt_le_sqrt_integral (fun _ => Real.sqrt_nonneg _) hsqrtV_int)
              (by norm_num)
      _ ≤ 4 * Real.sqrt (Real.sqrt (∫ Ψ, V Ψ ∂ν)) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (integral_sqrt_le_sqrt_integral hV_nn hV_int))
              (by norm_num)
      _ ≤ 4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot))) :=
            mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hV_int_le)) (by norm_num)
  -- 6. Combine the 4 triangle-inequality pieces!
  rw [hborn_eq] at hhered
  set A₀ := ∫ ψ, f ψ ∂μ_sys
  set A₁ := ∫ Ψ, Gf Ψ ∂ν
  set A₂ := ∫ Ψ, (∫ U, Gf (unitarySphereAct (blockUnitary U) Ψ) ∂(fiberHaarPi d m)) ∂ν
  set A₃ := ∫ Ψ, I_emp Ψ ∂ν
  calc
    |A₀ - I_p| ≤ |A₀ - A₁| + |A₁ - A₂| + |A₂ - A₃| + |A₃ - I_p| := by
      have hsplit : A₀ - I_p = ((A₀ - A₁) + (A₁ - A₂)) + ((A₂ - A₃) + (A₃ - I_p)) := by ring
      rw [hsplit]
      have h12 := abs_add_le ((A₀ - A₁) + (A₁ - A₂)) ((A₂ - A₃) + (A₃ - I_p))
      have h1 := abs_add_le (A₀ - A₁) (A₁ - A₂)
      have h2 := abs_add_le (A₂ - A₃) (A₃ - I_p)
      linarith
    _ ≤ ε₃ + 4 * ε₂ +
          4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ) + ε₁_tot) +
          4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ) + 2 * ε₁_tot))) := by
      linarith [hhered, hstep_cov, hstep_rad, hstep_emp]

/-! ## Part D: Finite-Dimensional Self-Copy DFT Uniqueness Theorems Without Continuity -/

/-- **Finite-Dimensional Uniqueness Under Self-Copy DFT Product-Basis Heredity Alone**:
Without any continuity or measurability assumption on `ρ ↦ μ(ρ)`, any family `μ` satisfying
(1) first moment, (2) unitary covariance, and (3) Born-rule heredity restricted **solely to
homogeneous self-copies `ρ ⊗ ρ^{⊗(m+1)}` measured in the single fixed canonical DFT product basis
`dftProdFrame d m`** (`IsSelfCopyDFTHereditaryCovariantFamily`) equals `gapMeasure` identically
across all finite dimensions `d ≥ 1` and all density operators `ρ : DensityMatrix d`. -/
theorem eq_gapMeasure_of_isSelfCopyDFTHereditaryCovariantFamily {μ : MeasureFamily}
    (hμ : IsSelfCopyDFTHereditaryCovariantFamily μ) {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    μ ρ = gapMeasure ρ := by
  obtain ⟨U, p, hp_nn, hp_sum, rfl⟩ := DensityMatrix.exists_unitary_conj_diag ρ
  set ρ_diag := DensityMatrix.diag p hp_nn hp_sum
  suffices hdiag : μ ρ_diag = gapMeasure ρ_diag by
    rw [← hμ.unitary_covariant ρ_diag U, ← gapMeasure_map_unitary ρ_diag U, hdiag]
  by_cases hpure : ∃ a₀ : Fin d, p a₀ = 1
  · obtain ⟨a₀, ha₀⟩ := hpure
    exact eq_gapMeasure_of_pure_diag hμ.toIsCovariantFirstMomentFamily hp_nn hp_sum ha₀
  · simp only [not_exists] at hpure
    have hp_lt1 : ∀ a : Fin d, p a < 1 := by
      intro a
      have hle1 : p a ≤ 1 := by
        rw [← hp_sum]
        exact Finset.single_le_sum (fun b _ => hp_nn b) (Finset.mem_univ a)
      exact lt_of_le_of_ne hle1 (hpure a)
    have : IsProbabilityMeasure (μ ρ_diag) := hμ.isProb ρ_diag
    apply unitSphere_measure_ext_of_lipschitz
    intro f hf_bdd hf_lip
    have hbound_m : ∀ m : ℕ,
        |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))| ≤
          4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ)) +
            4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)))) := by
      intro m
      set ρ_tot := ρ_diag.kron (tensorPowDensity ρ_diag m)
      have : IsProbabilityMeasure (μ ρ_tot) := hμ.isProb ρ_tot
      have hhered0 : |(∫ ψ, f ψ ∂(μ ρ_diag)) -
          (∫ ψ, f ψ ∂(bornConditionalMeasure (dftProdFrame d m) (μ ρ_tot)))| ≤ 0 := by
        have hh := hμ.self_dft_hereditary ρ_diag m
        rw [hh, sub_self, abs_zero]
      have hcov0 : ∀ V : (∀ w : ActiveHist d m, Matrix.unitaryGroup (Fiber d m w) ℂ),
          |(∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ
              ∂((μ ρ_tot).map (unitarySphereAct (blockUnitary V)))) -
            (∫ Ψ, bornTestFun (dftProdFrame d m) f Ψ ∂(μ ρ_tot))| ≤ 4 * 0 := by
        intro V
        rw [hμ.unitary_covariant ρ_tot (blockUnitary V),
          conj_blockUnitary_kron_tensorPow_diag p hp_nn hp_sum m V, sub_self, abs_zero, mul_zero]
      have hmom0 : (∑ idx : Fin (d * tensorPowDim d m),
          |(∫ Ψ : UnitSphere (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 ∂(μ ρ_tot)) -
            (∏ t : Fin (m + 2), p (totTupleEquiv d m idx t))|) ≤ 0 := by
        have hterm0 : ∀ idx : Fin (d * tensorPowDim d m),
            ∫ Ψ : UnitSphere (d * tensorPowDim d m), ‖Ψ.1.ofLp idx‖ ^ 2 ∂(μ ρ_tot) =
              ∏ t : Fin (m + 2), p (totTupleEquiv d m idx t) := by
          intro idx
          have hc := congr_arg Complex.re (hμ.first_moment ρ_tot idx idx)
          have hint : Integrable
              (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
                Ψ.1.ofLp idx * star (Ψ.1.ofLp idx)) (μ ρ_tot) :=
            Integrable.of_bound
              ((((PiLp.continuous_apply 2 _ idx).comp continuous_subtype_val).mul
                (continuous_star.comp ((PiLp.continuous_apply 2 _ idx).comp
                  continuous_subtype_val))).aestronglyMeasurable)
              1 (ae_of_all _ fun Ψ => by
                rw [norm_mul, norm_star, ← sq]
                have h1 : ‖Ψ.1.ofLp idx‖ ^ 2 ≤ ‖Ψ.1‖ ^ 2 := by
                  rw [EuclideanSpace.norm_sq_eq]
                  exact Finset.single_le_sum (f := fun k => ‖Ψ.1.ofLp k‖ ^ 2)
                    (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
                rwa [mem_sphere_zero_iff_norm.mp Ψ.2, one_pow] at h1)
          have hre := Complex.reCLM.integral_comp_comm hint
          simp only [Complex.reCLM_apply] at hre
          have heq : (fun Ψ : UnitSphere (d * tensorPowDim d m) =>
              (Ψ.1.ofLp idx * star (Ψ.1.ofLp idx)).re) =
              fun Ψ => ‖Ψ.1.ofLp idx‖ ^ 2 := by
            ext1 Ψ
            rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          rw [← heq, hre, hc, kron_tensorPowDensity_diag_mat p hp_nn hp_sum m idx idx]
          simp only [↓reduceIte]
          have hcast : (∏ t : Fin (m + 2), (p (totTupleEquiv d m idx t) : ℂ)) =
              (((∏ t : Fin (m + 2), p (totTupleEquiv d m idx t) : ℝ)) : ℂ) := by
            push_cast; rfl
          rw [hcast, Complex.ofReal_re]
        simp_rw [hterm0, sub_self, abs_zero, Finset.sum_const_zero, le_refl]
      have h := abs_integral_sub_gapMeasure_of_dft_heredity_le hp_nn hp_sum m
        (μ ρ_diag) (μ ρ_tot) hf_bdd hf_lip hhered0 hcov0 hmom0
      simpa using h
    -- Send `m → ∞`!
    have hlim_inv : Tendsto (fun m : ℕ => 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcomp := h1.comp (Filter.tendsto_add_atTop_nat 1)
      convert hcomp using 1
      ext1 m
      simp only [Function.comp_apply]
      push_cast; ring_nf
    have hlim_pow : Tendsto (fun m : ℕ => ∑ a : Fin d, (p a) ^ (m + 2)) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin d)))]
      refine tendsto_finsetSum Finset.univ fun a _ => ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (hp_nn a) (hp_lt1 a)).comp
        (Filter.tendsto_add_atTop_nat 2)
    have hlim_rhs : Tendsto (fun m : ℕ =>
        4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ)) +
          4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ))))) atTop (𝓝 0) := by
      have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      have h1 : Tendsto (fun m : ℕ =>
          4 * Real.sqrt ((∑ a : Fin d, (p a) ^ (m + 2)) + 1 / ((m + 2 : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        have := hsqrt0.comp (by simpa using hlim_pow.add hlim_inv)
        simpa using this.const_mul 4
      have h2 : Tendsto (fun m : ℕ =>
          4 * Real.sqrt (Real.sqrt ((d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ)))))
          atTop (𝓝 0) := by
        have hm1 : Tendsto (fun m : ℕ => (d : ℝ) * (1 / ((m + 2 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa using hlim_inv.const_mul (d : ℝ)
        have := hsqrt0.comp (hsqrt0.comp hm1)
        simpa using this.const_mul 4
      simpa using h1.add h2
    have hle0 : |(∫ ψ, f ψ ∂(μ ρ_diag)) - (∫ ψ, f ψ ∂(gapMeasure ρ_diag))| ≤ 0 :=
      ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hbound_m)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- **Finite-Dimensional Uniqueness of the GAP (Scrooge) Measure Without Continuity**:
Every finite-dimensional hereditary covariant family `μ` (with **zero** continuity or regularity
hypothesis on `ρ ↦ μ(ρ)`) equals `gapMeasure` identically across all finite dimensions `d ≥ 1` and
all density matrices `ρ : DensityMatrix d`. -/
theorem eq_gapMeasure_of_isHereditaryCovariantFamily {μ : MeasureFamily}
    (hμ : IsHereditaryCovariantFamily μ) {d : ℕ} [NeZero d] (ρ : DensityMatrix d) :
    μ ρ = gapMeasure ρ :=
  eq_gapMeasure_of_isSelfCopyDFTHereditaryCovariantFamily
    hμ.toIsSelfCopyDFTHereditaryCovariantFamily ρ

/-- **Complete Characterization of Self-Copy DFT Hereditary Covariant Families (`ℂ^d`, `d ≥ 1`)**:
`IsSelfCopyDFTHereditaryCovariantFamily μ` holds if and only if `μ = gapMeasure` for all `d ≥ 1`
and all `ρ : DensityMatrix d`. -/
theorem isSelfCopyDFTHereditaryCovariantFamily_iff_eq_gapMeasure (μ : MeasureFamily) :
    IsSelfCopyDFTHereditaryCovariantFamily μ ↔
      (∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), μ ρ = gapMeasure ρ) := by
  constructor
  · intro hμ d _ ρ
    exact eq_gapMeasure_of_isSelfCopyDFTHereditaryCovariantFamily hμ ρ
  · intro heq
    have hgap := gapMeasure_isHereditaryCovariantFamily.toIsSelfCopyDFTHereditaryCovariantFamily
    refine
      { isProb := fun ρ => by rw [heq ρ]; exact hgap.isProb ρ
        first_moment := fun ρ i j => by rw [heq ρ]; exact hgap.first_moment ρ i j
        unitary_covariant := fun ρ U => by
          rw [heq ρ, heq (ρ.conj U)]; exact hgap.unitary_covariant ρ U
        self_dft_hereditary := fun ρ m => by
          rw [heq (ρ.kron (tensorPowDensity ρ m)), heq ρ]
          exact hgap.self_dft_hereditary ρ m }

/-- **Complete Characterization of Finite-Dimensional Hereditary Covariant Ensembles**:
`IsHereditaryCovariantFamily μ` holds if and only if `μ = gapMeasure` for all `d ≥ 1` and all
`ρ : DensityMatrix d`. -/
theorem isHereditaryCovariantFamily_iff_eq_gapMeasure (μ : MeasureFamily) :
    IsHereditaryCovariantFamily μ ↔
      (∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), μ ρ = gapMeasure ρ) := by
  constructor
  · intro hμ d _ ρ
    exact eq_gapMeasure_of_isHereditaryCovariantFamily hμ ρ
  · intro heq
    have hgap := gapMeasure_isHereditaryCovariantFamily
    refine
      { isProb := fun ρ => by rw [heq ρ]; exact hgap.isProb ρ
        first_moment := fun ρ i j => by rw [heq ρ]; exact hgap.first_moment ρ i j
        unitary_covariant := fun ρ U => by
          rw [heq ρ, heq (ρ.conj U)]; exact hgap.unitary_covariant ρ U
        hereditary := fun ρ₁ ρ₂ B => by
          rw [heq (ρ₁.kron ρ₂), heq ρ₁]; exact hgap.hereditary ρ₁ ρ₂ B }

end TruthMines.GapMeasureUniqueness

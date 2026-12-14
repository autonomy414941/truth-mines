/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Definitions for GAP (Scrooge) Measures and Hereditary Covariant Wave-Function Ensembles

This module formalizes the standard quantum-statistical-mechanical model of Goldstein, Lebowitz,
Tumulka, and Zanghì (*J. Stat. Phys.* **125**, 1193–1221, 2006; `Open Quantum Problems F20`):

* `CHilbert d` and `UnitSphere d`: the `d`-dimensional complex Hilbert space `ℂ^d`
  (`EuclideanSpace ℂ (Fin d)`) and its unit sphere `𝕊(ℂ^d) = {ψ ∈ ℂ^d : ‖ψ‖ = 1}`.
* `DensityMatrix d`: positive semidefinite `d × d` complex matrices of trace `1`, equipped with
  unitary conjugation `DensityMatrix.conj` and Kronecker tensor products `DensityMatrix.kron`.
* `OrthonormalFrame d` and `partialInnerRight`: orthonormal bases of `ℂ^d` and the partial inner
  product `⟨q | Ψ⟩₂ ∈ ℂ^{d₁}` of a bipartite vector `Ψ ∈ ℂ^{d₁ d₂}` with `q ∈ ℂ^{d₂}`.
* `bornConditionalMeasure B ν`: the Born-rule distribution of the normalized conditional wave
  function `⟨B_j | Ψ⟩₂ / ‖⟨B_j | Ψ⟩₂‖` when `Ψ ~ ν` on `𝕊(ℂ^{d₁ d₂})` and `j` is drawn with
  Born probability `‖⟨B_j | Ψ⟩₂‖²`.
* `stdComplexGaussian`, `complexGaussian`, `gaMeasure`, and `gapMeasure`: the centered complex
  Gaussian measure `G(ρ)`, the norm-square-adjusted measure `GA(ρ)(dφ) = ‖φ‖² G(ρ)(dφ)`, and the
  Gaussian Adjusted Projected (Scrooge) measure `GAP(ρ) = projSphere_* GA(ρ)` on `𝕊(ℂ^d)`.
* `IsCovariantFirstMomentFamily`, `IsHereditaryCovariantFamily`, and
  `IsProductHereditaryCovariantFamily`: the exact axiomatic properties (1) density-operator first
  moment, (2) unitary covariance, and (3) Born-rule conditional wave-function heredity (with
  **no** continuity or regularity hypothesis on `ρ ↦ μ(ρ)`), together with the product-basis
  sharpening highlighted in `Open Quantum Problems F20`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal

namespace TruthMines.GapMeasureUniqueness

/-! ## Finite-dimensional complex Hilbert space and unit sphere -/

/-- The `d`-dimensional complex Hilbert space `ℂ^d` with its standard `ℓ²` inner product. -/
abbrev CHilbert (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- The unit sphere `𝕊(ℂ^d) = {ψ ∈ ℂ^d : ‖ψ‖ = 1}`. -/
abbrev UnitSphere (d : ℕ) := Metric.sphere (0 : CHilbert d) 1

/-- Canonical reference unit vector `e₀ ∈ 𝕊(ℂ^d)` for `d ≥ 1`. -/
noncomputable def defaultUnitVec (d : ℕ) [NeZero d] : UnitSphere d :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, by simp⟩

/-- Radial normalization `v ↦ v / ‖v‖` from `ℂ^d` onto `𝕊(ℂ^d)` (sending `0` to
`defaultUnitVec d`, which carries zero Born/GA weight everywhere). -/
noncomputable def projSphere {d : ℕ} [NeZero d] (v : CHilbert d) : UnitSphere d :=
  if hv : v = 0 then defaultUnitVec d
  else ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

theorem projSphere_coe_of_ne_zero {d : ℕ} [NeZero d] {v : CHilbert d} (hv : v ≠ 0) :
    (projSphere v : CHilbert d) = (‖v‖⁻¹ : ℝ) • v := by
  simp [projSphere, hv]

@[simp]
theorem projSphere_unit {d : ℕ} [NeZero d] (ψ : UnitSphere d) :
    projSphere (ψ : CHilbert d) = ψ := by
  have hnorm : ‖(ψ : CHilbert d)‖ = 1 := mem_sphere_zero_iff_norm.mp ψ.2
  have hne : (ψ : CHilbert d) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  ext1
  rw [projSphere_coe_of_ne_zero hne, hnorm, inv_one, one_smul]

theorem projSphere_smul_pos {d : ℕ} [NeZero d] {r : ℝ} (hr : 0 < r) (v : CHilbert d) :
    projSphere (r • v) = projSphere v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hrv : r • v ≠ 0 := smul_ne_zero hr.ne' hv
    ext1
    rw [projSphere_coe_of_ne_zero hrv, projSphere_coe_of_ne_zero hv, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, mul_inv, smul_smul]
    congr 1
    field_simp [hr.ne']

@[fun_prop]
theorem measurable_projSphere {d : ℕ} [NeZero d] : Measurable (@projSphere d _) := by
  have hval : Measurable (fun v : CHilbert d => (projSphere v : CHilbert d)) := by
    have heq : (fun v : CHilbert d => (projSphere v : CHilbert d)) =
        fun v : CHilbert d =>
          if v = 0 then (defaultUnitVec d : CHilbert d) else (‖v‖⁻¹ : ℝ) • v := by
      ext1 v
      by_cases hv : v = 0 <;> simp [projSphere, hv]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  exact hval.subtype_mk

/-! ## Unitary action on `ℂ^d` and `𝕊(ℂ^d)` -/

/-- The unitary group `U(d)` of `d × d` complex unitary matrices. -/
abbrev UnitaryMat (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

/-- Action of a matrix `A : Matrix (Fin d₁) (Fin d₂) ℂ` on `CHilbert d₂` producing `CHilbert d₁`. -/
def matApply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℂ) (v : CHilbert d₂) : CHilbert d₁ :=
  WithLp.toLp 2 (A.mulVec v.ofLp)

@[simp]
theorem matApply_ofLp {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℂ) (v : CHilbert d₂) :
    (matApply A v).ofLp = A.mulVec v.ofLp := rfl

@[fun_prop]
theorem continuous_matApply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℂ) :
    Continuous (matApply A) := by
  have heq : matApply A = fun v : CHilbert d₂ =>
      WithLp.toLp 2 (fun i : Fin d₁ => ∑ j : Fin d₂, A i j * v.ofLp j) := rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d₁ => ℂ)).comp ?_
  exact continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
    continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin d₂ => ℂ) j)

@[fun_prop]
theorem measurable_matApply {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℂ) :
    Measurable (matApply A) :=
  (continuous_matApply A).measurable

theorem inner_matApply_left {d₁ d₂ : ℕ} (A : Matrix (Fin d₁) (Fin d₂) ℂ)
    (u : CHilbert d₂) (v : CHilbert d₁) :
    inner ℂ (matApply A u) v = inner ℂ u (matApply Aᴴ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [matApply_ofLp, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem norm_unitary_matApply {d : ℕ} (U : UnitaryMat d) (v : CHilbert d) :
    ‖matApply U.1 v‖ = ‖v‖ := by
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
  have hsq : (‖matApply U.1 v‖ ^ 2 : ℝ) = ‖v‖ ^ 2 := by
    have h1 : inner ℂ (matApply U.1 v) (matApply U.1 v) = inner ℂ v v := by
      rw [inner_matApply_left]
      have : matApply U.1ᴴ (matApply U.1 v) = v := by
        ext i
        simp [matApply, Matrix.mulVec_mulVec, hU]
      rw [this]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  nlinarith [norm_nonneg (matApply U.1 v), norm_nonneg v]

/-- Action of a unitary matrix `U ∈ U(d)` on the unit sphere `𝕊(ℂ^d)`. -/
def unitarySphereAct {d : ℕ} (U : UnitaryMat d) (ψ : UnitSphere d) : UnitSphere d :=
  ⟨matApply U.1 ψ.1, by
    rw [mem_sphere_zero_iff_norm, norm_unitary_matApply]
    exact mem_sphere_zero_iff_norm.mp ψ.2⟩

@[simp]
theorem unitarySphereAct_coe {d : ℕ} (U : UnitaryMat d) (ψ : UnitSphere d) :
    (unitarySphereAct U ψ : CHilbert d) = matApply U.1 ψ.1 := rfl

@[fun_prop]
theorem continuous_unitarySphereAct {d : ℕ} (U : UnitaryMat d) :
    Continuous (unitarySphereAct U) :=
  ((continuous_matApply U.1).comp continuous_subtype_val).subtype_mk _

@[fun_prop]
theorem measurable_unitarySphereAct {d : ℕ} (U : UnitaryMat d) :
    Measurable (unitarySphereAct U) :=
  (continuous_unitarySphereAct U).measurable

theorem projSphere_unitary_matApply {d : ℕ} [NeZero d] (U : UnitaryMat d)
    {v : CHilbert d} (hv : v ≠ 0) :
    projSphere (matApply U.1 v) = unitarySphereAct U (projSphere v) := by
  have hUv : matApply U.1 v ≠ 0 := by
    intro h0
    have hn : ‖v‖ = 0 := by rw [← norm_unitary_matApply U v, h0, norm_zero]
    exact hv (norm_eq_zero.mp hn)
  ext1
  rw [projSphere_coe_of_ne_zero hUv, unitarySphereAct_coe, projSphere_coe_of_ne_zero hv,
    norm_unitary_matApply]
  ext i
  simp [matApply, Matrix.mulVec_smul]

/-! ## Density matrices, unitary conjugation, and Kronecker tensor products -/

/-- Reindexed Kronecker product of matrices along `finProdFinEquiv : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂)`. -/
def kronMatrix {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  (A ⊗ₖ B).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

@[simp]
theorem kronMatrix_apply {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (p q : Fin d₁ × Fin d₂) :
    kronMatrix A B (finProdFinEquiv p) (finProdFinEquiv q) = A p.1 q.1 * B p.2 q.2 := by
  simp [kronMatrix, Matrix.kroneckerMap_apply]

theorem posSemidef_conj_unitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (U : UnitaryMat d) :
    (U.1 * A * U.1ᴴ).PosSemidef := by
  simpa [Matrix.mul_assoc] using hA.mul_mul_conjTranspose_same U.1

theorem posSemidef_kronMatrix {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronMatrix A B).PosSemidef := by
  exact (hA.kronecker hB).submatrix finProdFinEquiv.symm

theorem trace_kronMatrix {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (kronMatrix A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← finProdFinEquiv.sum_comp]
  simp only [kronMatrix_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- A quantum density operator on `ℂ^d`: a `d × d` positive semidefinite complex matrix of
trace `1`. -/
structure DensityMatrix (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  posSemidef : mat.PosSemidef
  trace_one : mat.trace = 1

@[ext]
theorem DensityMatrix.ext {d : ℕ} {ρ₁ ρ₂ : DensityMatrix d} (h : ρ₁.mat = ρ₂.mat) :
    ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr

/-- Unitary conjugation `ρ ↦ U ρ U*` of a density matrix. -/
def DensityMatrix.conj {d : ℕ} (U : UnitaryMat d) (ρ : DensityMatrix d) : DensityMatrix d where
  mat := U.1 * ρ.mat * U.1ᴴ
  posSemidef := posSemidef_conj_unitary ρ.posSemidef U
  trace_one := by
    have hU : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp U.2
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ρ.trace_one]

/-- Tensor product `ρ₁ ⊗ ρ₂` of density matrices on `ℂ^{d₁} ⊗ ℂ^{d₂} ≅ ℂ^{d₁ d₂}`. -/
def DensityMatrix.kron {d₁ d₂ : ℕ} (ρ₁ : DensityMatrix d₁) (ρ₂ : DensityMatrix d₂) :
    DensityMatrix (d₁ * d₂) where
  mat := kronMatrix ρ₁.mat ρ₂.mat
  posSemidef := posSemidef_kronMatrix ρ₁.posSemidef ρ₂.posSemidef
  trace_one := by rw [trace_kronMatrix, ρ₁.trace_one, ρ₂.trace_one, one_mul]

/-! ## Orthonormal bases, partial inner products, and Born-rule conditional wave functions -/

/-- An orthonormal basis of `ℂ^d`. -/
abbrev OrthonormalFrame (d : ℕ) := OrthonormalBasis (Fin d) ℂ (CHilbert d)

/-- Tensor product of two vectors `u ∈ ℂ^{d₁}` and `v ∈ ℂ^{d₂}` in `ℂ^{d₁ d₂}`. -/
def kronVec {d₁ d₂ : ℕ} (u : CHilbert d₁) (v : CHilbert d₂) : CHilbert (d₁ * d₂) :=
  WithLp.toLp 2 (fun k => u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2)

@[simp]
theorem kronVec_apply {d₁ d₂ : ℕ} (u : CHilbert d₁) (v : CHilbert d₂) (i : Fin d₁) (j : Fin d₂) :
    (kronVec u v).ofLp (finProdFinEquiv (i, j)) = u.ofLp i * v.ofLp j := by
  unfold kronVec
  change u.ofLp (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1 *
      v.ofLp (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = u.ofLp i * v.ofLp j
  rw [Equiv.symm_apply_apply]

theorem inner_kronVec {d₁ d₂ : ℕ} (u₁ u₂ : CHilbert d₁) (v₁ v₂ : CHilbert d₂) :
    inner ℂ (kronVec u₁ v₁) (kronVec u₂ v₂) = inner ℂ u₁ u₂ * inner ℂ v₁ v₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, kronVec_apply, star_mul']
  ring

/-- Product orthonormal basis `B₁ ⊗ B₂` of `ℂ^{d₁ d₂}`. -/
noncomputable def OrthonormalFrame.kron {d₁ d₂ : ℕ}
    (B₁ : OrthonormalFrame d₁) (B₂ : OrthonormalFrame d₂) :
    OrthonormalFrame (d₁ * d₂) :=
  let v : Fin (d₁ * d₂) → CHilbert (d₁ * d₂) := fun k =>
    kronVec (B₁ (finProdFinEquiv.symm k).1) (B₂ (finProdFinEquiv.symm k).2)
  have hon : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    dsimp only [v]
    rw [inner_kronVec, orthonormal_iff_ite.mp B₁.orthonormal,
      orthonormal_iff_ite.mp B₂.orthonormal]
    by_cases h1 : (finProdFinEquiv.symm k₁).1 = (finProdFinEquiv.symm k₂).1
    · by_cases h2 : (finProdFinEquiv.symm k₁).2 = (finProdFinEquiv.symm k₂).2
      · have hk : k₁ = k₂ := finProdFinEquiv.symm.injective (Prod.ext h1 h2)
        simp only [hk, ↓reduceIte, mul_one]
      · have hk : k₁ ≠ k₂ := fun h => h2 (congr_arg Prod.snd (congr_arg _ h))
        simp only [h1, h2, hk, ↓reduceIte, mul_zero]
    · have hk : k₁ ≠ k₂ := fun h => h1 (congr_arg Prod.fst (congr_arg _ h))
      simp only [h1, hk, ↓reduceIte, zero_mul]
  OrthonormalBasis.mk hon
    (by
      by_cases hpos : 0 < d₁ * d₂
      · have : Nonempty (Fin (d₁ * d₂)) := Fin.pos_iff_nonempty.mp hpos
        rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank]
        simp
      · have hzero : d₁ * d₂ = 0 := Nat.eq_zero_of_not_pos hpos
        intro w _
        have hw : w = 0 := by
          ext k
          exact Fin.elim0 (hzero ▸ k)
        rw [hw]
        exact Submodule.zero_mem _)

/-- Partial inner product `⟨q | Ψ⟩₂ ∈ ℂ^{d₁}` of `Ψ ∈ ℂ^{d₁ d₂}` with `q ∈ ℂ^{d₂}` on the
second tensor factor (`(⟨q | Ψ⟩₂)_i = ∑_j conj(q_j) Ψ_{i,j}`). -/
def partialInnerRight {d₁ d₂ : ℕ} (q : CHilbert d₂) (Ψ : CHilbert (d₁ * d₂)) : CHilbert d₁ :=
  WithLp.toLp 2 (fun i : Fin d₁ =>
    ∑ j : Fin d₂, star (q.ofLp j) * Ψ.ofLp (finProdFinEquiv (i, j)))

@[simp]
theorem partialInnerRight_apply {d₁ d₂ : ℕ} (q : CHilbert d₂) (Ψ : CHilbert (d₁ * d₂))
    (i : Fin d₁) :
    (partialInnerRight q Ψ).ofLp i =
      ∑ j : Fin d₂, star (q.ofLp j) * Ψ.ofLp (finProdFinEquiv (i, j)) := rfl

@[fun_prop]
theorem continuous_partialInnerRight {d₁ d₂ : ℕ} (q : CHilbert d₂) :
    Continuous (partialInnerRight (d₁ := d₁) q) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d₁ => ℂ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  exact continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin (d₁ * d₂) => ℂ)
    (finProdFinEquiv (i, j))))

@[fun_prop]
theorem measurable_partialInnerRight {d₁ d₂ : ℕ} (q : CHilbert d₂) :
    Measurable (partialInnerRight (d₁ := d₁) q) :=
  (continuous_partialInnerRight q).measurable

/-- Exact Born-rule conditional wave-function measure on `𝕊(ℂ^{d₁})` induced by measuring the
second factor `ℂ^{d₂}` in the orthonormal basis `B` on a random bipartite state `Ψ ~ ν`. -/
noncomputable def bornConditionalMeasure {d₁ d₂ : ℕ} [NeZero d₁]
    (B : OrthonormalFrame d₂) (ν : Measure (UnitSphere (d₁ * d₂))) :
    Measure (UnitSphere d₁) :=
  ∑ j : Fin d₂,
    (ν.withDensity (fun Ψ => ENNReal.ofReal (‖partialInnerRight (B j) Ψ.1‖ ^ 2))).map
      (fun Ψ => projSphere (partialInnerRight (B j) Ψ.1))

/-! ## Complex Gaussian, GA, and GAP (Scrooge) measures -/

/-- Standard circularly symmetric complex Gaussian measure `CN(0, I_d)` on `ℂ^d`, obtained by
rescaling `ProbabilityTheory.stdGaussian (CHilbert d)` by `1 / √2` so each complex coordinate has
independent `N(0, 1/2)` real and imaginary parts (`𝔼[|z_i|²] = 1`). -/
noncomputable def stdComplexGaussian (d : ℕ) : Measure (CHilbert d) :=
  (ProbabilityTheory.stdGaussian (CHilbert d)).map
    (fun x : CHilbert d => ((1 / Real.sqrt 2 : ℝ) • x))

/-- Centered complex Gaussian measure `G(A)` on `ℂ^d` with positive semidefinite covariance
matrix `A`, obtained by pushing `stdComplexGaussian d` through the positive square root
`CFC.sqrt A`. -/
noncomputable def complexGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Measure (CHilbert d) :=
  (stdComplexGaussian d).map (matApply (CFC.sqrt A))

/-- Gaussian Adjusted measure `GA(ρ)(dφ) = ‖φ‖² G(ρ)(dφ)` on `ℂ^d` (Goldstein, Lebowitz,
Tumulka, and Zanghì 2006, Eq. (12)). -/
noncomputable def gaMeasure {d : ℕ} (ρ : DensityMatrix d) : Measure (CHilbert d) :=
  (complexGaussian ρ.mat).withDensity (fun φ => ENNReal.ofReal (‖φ‖ ^ 2))

/-- **GAP (Gaussian Adjusted Projected / Scrooge) measure** `GAP(ρ) = projSphere_* GA(ρ)` on
`𝕊(ℂ^d)` (Jozsa, Robb, and Wootters 1994; Goldstein, Lebowitz, Tumulka, and Zanghì 2006,
Eq. (13)). -/
noncomputable def gapMeasure {d : ℕ} [NeZero d] (ρ : DensityMatrix d) : Measure (UnitSphere d) :=
  (gaMeasure ρ).map projSphere

/-! ## Axiomatic hereditary covariant families (`Open Quantum Problems F20`) -/

/-- An assignment `ρ ↦ μ(ρ)` of a Borel measure on `𝕊(ℂ^d)` to every finite-dimensional density
matrix `ρ : DensityMatrix d` (`d ≥ 1`). -/
abbrev MeasureFamily := ∀ {d : ℕ} [NeZero d], DensityMatrix d → Measure (UnitSphere d)

/-- Properties (1) and (2) of Goldstein–Lebowitz–Tumulka–Zanghì (2006):
* **(1) Density-operator recovery**: `∫_{𝕊(ℂ^d)} ψ_i conj(ψ_j) μ(ρ)(dψ) = ρ_{i,j}`;
* **(2) Unitary covariance**: `U_* μ(ρ) = μ(U ρ U*)` for every `U ∈ U(d)`;
with no continuity or regularity assumption on `ρ ↦ μ(ρ)`. -/
structure IsCovariantFirstMomentFamily (μ : MeasureFamily) : Prop where
  isProb : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d), IsProbabilityMeasure (μ ρ)
  first_moment : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (i j : Fin d),
    ∫ ψ : UnitSphere d, ψ.1.ofLp i * star (ψ.1.ofLp j) ∂(μ ρ) = ρ.mat i j
  unitary_covariant : ∀ {d : ℕ} [NeZero d] (ρ : DensityMatrix d) (U : UnitaryMat d),
    (μ ρ).map (unitarySphereAct U) = μ (ρ.conj U)

/-- **Full Hereditary Covariant Family** (Goldstein, Lebowitz, Tumulka, and Zanghì 2006, §6.2;
`Open Quantum Problems F20`): a family `μ` satisfying Properties (1) first moment, (2) unitary
covariance, and (3) Born-rule conditional wave-function heredity across all bipartite tensor
products `ρ₁ ⊗ ρ₂` and all orthonormal bases `B` of `ℂ^{d₂}`, **without any continuity
assumption** on `ρ ↦ μ(ρ)`. -/
structure IsHereditaryCovariantFamily (μ : MeasureFamily) : Prop
    extends IsCovariantFirstMomentFamily μ where
  hereditary : ∀ {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (ρ₁ : DensityMatrix d₁) (ρ₂ : DensityMatrix d₂) (B : OrthonormalFrame d₂),
    bornConditionalMeasure B (μ (ρ₁.kron ρ₂)) = μ ρ₁

/-! ## Iterated right-associated tensor powers and product orthonormal bases -/

/-- Dimension `d * d * ⋯ * d` (`m + 1` copies of `ℂ^d`, right-associated as `((d * d) * ⋯) * d` so
that `tensorPowDim d 0 = d` and `tensorPowDim d (m + 1) = tensorPowDim d m * d` definitionally). -/
def tensorPowDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | m + 1 => tensorPowDim d m * d

instance instNeZeroTensorPowDim (d m : ℕ) [NeZero d] : NeZero (tensorPowDim d m) := by
  induction m with
  | zero => simpa [tensorPowDim]
  | succ m ih =>
    rw [tensorPowDim]
    exact ⟨Nat.mul_ne_zero ih.out (NeZero.ne d)⟩

/-- Iterated `(m + 1)`-fold tensor power `ρ^{⊗(m+1)}` of a density matrix `ρ : DensityMatrix d`. -/
def tensorPowDensity {d : ℕ} (ρ : DensityMatrix d) : ∀ (m : ℕ), DensityMatrix (tensorPowDim d m)
  | 0 => ρ
  | m + 1 => (tensorPowDensity ρ m).kron ρ

/-- Iterated `(m + 1)`-fold product orthonormal basis `B 0 ⊗ B 1 ⊗ ⋯ ⊗ B m` on
`ℂ^{tensorPowDim d m}` built from single-copy orthonormal bases `B : Fin (m + 1) → OrthonormalFrame d`. -/
noncomputable def productOrthonormalFrame {d : ℕ} :
    ∀ {m : ℕ}, (Fin (m + 1) → OrthonormalFrame d) → OrthonormalFrame (tensorPowDim d m)
  | 0, B => B 0
  | _ + 1, B => (productOrthonormalFrame (Fin.init B)).kron (B (Fin.last _))

/-- **Product-Basis Hereditary Covariant Family** (`Open Quantum Problems F20`, product-basis
sharpening): requires heredity **only** when `ρ₁ ⊗ ρ^{⊗(m+1)}` is measured on its environment in a
product of single-copy orthonormal bases `B 0 ⊗ ⋯ ⊗ B m` (never entangled environment bases). -/
structure IsProductHereditaryCovariantFamily (μ : MeasureFamily) : Prop
    extends IsCovariantFirstMomentFamily μ where
  product_hereditary : ∀ {d₁ d : ℕ} [NeZero d₁] [NeZero d]
    (ρ₁ : DensityMatrix d₁) (ρ : DensityMatrix d) (m : ℕ)
    (B : Fin (m + 1) → OrthonormalFrame d),
    bornConditionalMeasure (productOrthonormalFrame B)
      (μ (ρ₁.kron (tensorPowDensity ρ m))) = μ ρ₁

/-- **Single-Copy Sequential Hereditary Covariant Family**: requires bipartite heredity
`bornConditionalMeasure B (μ (ρ_sys ⊗ ρ_env)) = μ ρ_sys` for single-step orthonormal bases `B`
of `ℂ^{d_env}` (which by sequential composition only ever tests product bases on multi-copy
environments, and conversely is immediately implied by `IsHereditaryCovariantFamily`). -/
theorem IsHereditaryCovariantFamily.toIsProductHereditaryCovariantFamily
    {μ : MeasureFamily} (hμ : IsHereditaryCovariantFamily μ) :
    IsProductHereditaryCovariantFamily μ where
  toIsCovariantFirstMomentFamily := hμ.toIsCovariantFirstMomentFamily
  product_hereditary := fun ρ₁ ρ m B =>
    hμ.hereditary ρ₁ (tensorPowDensity ρ m) (productOrthonormalFrame B)

end TruthMines.GapMeasureUniqueness

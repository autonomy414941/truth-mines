/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import TruthMines.Core.LinearAlgebra.PerronFrobenius.CollatzWielandt
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Perron–Frobenius Spectral Theory for Irreducible Nonnegative Matrices

This module proves the core spectral statements of the Perron–Frobenius theorem for an irreducible
nonnegative real matrix `A : Matrix n n ℝ`:

* **Spectral radius bound:** Every complex eigenvalue `μ` of `A.map Complex.ofReal` satisfies
  `‖μ‖ ≤ perronRoot A`, and `perronRoot A` lies in the spectrum of `A` (both over `ℝ` and `ℂ`).
* **Geometric simplicity:** The `perronRoot A`-eigenspace of `A` has dimension `1` over both `ℝ`
  and `ℂ`, spanned by any strictly positive Perron eigenvector.
* **Algebraic simplicity:** The Perron root is a simple root of the characteristic polynomial
  (`A.charpoly.rootMultiplicity (perronRoot A) = 1`, equivalently
  `(Polynomial.derivative A.charpoly).eval (perronRoot A) ≠ 0`), proved via biorthogonality
  `w ⬝ᵥ v > 0` and Mathlib's `LinearMap.finrank_maxGenEigenspace_eq`.
* **Strict monotonicity:** If `0 ≤ B ≤ A` entrywise with `B ≠ A` and `A` irreducible, then every
  complex eigenvalue `μ` of `B` satisfies `‖μ‖ < perronRoot A`; in particular,
  `perronRoot B < perronRoot A` when `B` is also irreducible.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  Chapter 8, Theorem 8.4.4 and Corollary 8.1.20.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer (2006),
  Chapter 1, Theorem 1.5.
-/

@[expose] public section

set_option autoImplicit false

open Matrix Module

namespace TruthMines.Core.LinearAlgebra.PerronFrobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

section ComplexSpectralBound

omit [DecidableEq n] in
private lemma norm_mulVec_le_mulVec_norm {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (z : n → ℂ) (i : n) :
    ‖((A.map Complex.ofReal) *ᵥ z) i‖ ≤ (A *ᵥ fun j => ‖z j‖) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply]
  calc ‖∑ j, (A i j : ℂ) * z j‖
      ≤ ∑ j, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
    _ = ∑ j, A i j * ‖z j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]

/-- Every complex eigenvalue `μ` of `A.map Complex.ofReal` has norm at most `perronRoot A`. -/
theorem norm_le_perronRoot_of_eigenvalue [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ z = μ • z) :
    ‖μ‖ ≤ perronRoot A := by
  let x : n → ℝ := fun i => ‖z i‖
  have hx_nn : ∀ i, 0 ≤ x i := fun i => norm_nonneg (z i)
  have hx0 : x ≠ 0 := by
    intro h0
    apply hz
    ext i
    have hi : ‖z i‖ = 0 := congrFun h0 i
    exact norm_eq_zero.mp hi
  refine le_perronRoot_of_smul_le_mulVec hA hx_nn hx0 fun i => ?_
  have hi : ((A.map Complex.ofReal) *ᵥ z) i = μ * z i := by
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig i
  calc ‖μ‖ * x i = ‖μ * z i‖ := (norm_mul μ (z i)).symm
    _ = ‖((A.map Complex.ofReal) *ᵥ z) i‖ := by rw [hi]
    _ ≤ (A *ᵥ x) i := norm_mulVec_le_mulVec_norm hA.nonneg z i

/-- If a complex eigenvector `z` of an irreducible matrix `A` has eigenvalue `μ` on the spectral
circle `‖μ‖ = perronRoot A`, then its entrywise modulus `fun i => ‖z i‖` is a strictly positive
Perron eigenvector of `A`. -/
theorem norm_eq_perronRoot_imp_abs_eigenvector [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (heig : (A.map Complex.ofReal) *ᵥ z = μ • z)
    (hnorm : ‖μ‖ = perronRoot A) :
    A *ᵥ (fun i => ‖z i‖) = perronRoot A • (fun i => ‖z i‖) ∧ (∀ i, 0 < ‖z i‖) := by
  let x : n → ℝ := fun i => ‖z i‖
  have hx_nn : ∀ i, 0 ≤ x i := fun i => norm_nonneg (z i)
  have hx0 : x ≠ 0 := by
    intro h0
    apply hz
    ext i
    exact norm_eq_zero.mp (congrFun h0 i)
  have hle : ∀ i, perronRoot A * x i ≤ (A *ᵥ x) i := by
    intro i
    have hi : ((A.map Complex.ofReal) *ᵥ z) i = μ * z i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig i
    calc perronRoot A * x i = ‖μ‖ * ‖z i‖ := by rw [hnorm]
      _ = ‖μ * z i‖ := (norm_mul μ (z i)).symm
      _ = ‖((A.map Complex.ofReal) *ᵥ z) i‖ := by rw [hi]
      _ ≤ (A *ᵥ x) i := norm_mulVec_le_mulVec_norm hA.nonneg z i
  have hAx : A *ᵥ x = perronRoot A • x := by
    by_contra hne
    have hlt := lt_perronRoot_of_smul_le_mulVec_ne hA hx_nn hx0 hle (Ne.symm hne)
    exact lt_irrefl _ hlt
  have hx_pos : ∀ i, 0 < x i :=
    pos_of_mulVec_le_smul hA hx_nn hx0
      (fun i => le_of_eq (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAx i))
  exact ⟨hAx, hx_pos⟩

/-- A scalar `μ` in a field `K` belongs to `spectrum K M` iff `M` has a nonzero `μ`-eigenvector. -/
lemma mem_spectrum_iff_exists_eigenvector {K : Type*} [Field K] (M : Matrix n n K) (μ : K) :
    μ ∈ spectrum K M ↔ ∃ z : n → K, z ≠ 0 ∧ M *ᵥ z = μ • z := by
  rw [← Matrix.spectrum_toLin' M, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff]
  constructor
  · intro hne
    obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    rw [Module.End.mem_eigenspace_iff] at hz_mem
    exact ⟨z, hz0, by simpa [Matrix.toLin'_apply] using hz_mem⟩
  · rintro ⟨z, hz0, heig⟩
    intro hbot
    have hz_mem : z ∈ Module.End.eigenspace M.toLin' μ := by
      rw [Module.End.mem_eigenspace_iff]
      simpa [Matrix.toLin'_apply] using heig
    rw [hbot, Submodule.mem_bot] at hz_mem
    exact hz0 hz_mem

/-- The Perron root of an irreducible matrix lies in its real spectrum. -/
theorem perronRoot_mem_spectrum [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    perronRoot A ∈ spectrum ℝ A := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  have hv0 : v ≠ 0 := by
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hv_pos i₀; simp [h0] at this
  exact (mem_spectrum_iff_exists_eigenvector A (perronRoot A)).mpr ⟨v, hv0, hv_eig⟩

/-- The Perron root of an irreducible matrix lies in the complex spectrum of `A.map Complex.ofReal`. -/
theorem perronRoot_mem_spectrum_complex [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    (perronRoot A : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  let vC : n → ℂ := fun i => (v i : ℂ)
  have hvC0 : vC ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have : (v i₀ : ℂ) = 0 := congrFun h0 i₀
    linarith [hv_pos i₀, Complex.ofReal_eq_zero.mp this]
  have hvC_eig : (A.map Complex.ofReal) *ᵥ vC = (perronRoot A : ℂ) • vC := by
    ext i
    simp only [mulVec, dotProduct, Matrix.map_apply, vC, Pi.smul_apply, smul_eq_mul]
    have hi : ∑ j, A i j * v j = perronRoot A * v i := by
      simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i
    calc ∑ j, (A i j : ℂ) * (v j : ℂ)
        = ((∑ j, A i j * v j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((perronRoot A * v i : ℝ) : ℂ) := by rw [hi]
      _ = (perronRoot A : ℂ) * (v i : ℂ) := by push_cast; rfl
  exact (mem_spectrum_iff_exists_eigenvector (A.map Complex.ofReal) _).mpr ⟨vC, hvC0, hvC_eig⟩

/-- Every element of `spectrum ℂ (A.map Complex.ofReal)` has norm at most `perronRoot A`. -/
theorem norm_le_perronRoot_of_mem_spectrum [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ perronRoot A := by
  obtain ⟨z, hz0, heig⟩ := (mem_spectrum_iff_exists_eigenvector (A.map Complex.ofReal) μ).mp hμ
  exact norm_le_perronRoot_of_eigenvalue hA hz0 heig

end ComplexSpectralBound

section GeometricAndAlgebraicSimplicity

variable [Nonempty n]

/-- Every complex eigenvector of `A.map Complex.ofReal` for `(perronRoot A : ℂ)` is a complex
scalar multiple of `Complex.ofReal ∘ v`. -/
theorem eq_smul_of_map_mulVec_eq_perronRoot {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v)
    {z : n → ℂ} (hz_eig : (A.map Complex.ofReal) *ᵥ z = (perronRoot A : ℂ) • z) :
    ∃ c : ℂ, z = c • (fun i => (v i : ℂ)) := by
  let xRe : n → ℝ := fun i => (z i).re
  let xIm : n → ℝ := fun i => (z i).im
  have hRe : A *ᵥ xRe = perronRoot A • xRe := by
    ext i
    have hi := congrArg Complex.re (congrFun hz_eig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Pi.smul_apply, smul_eq_mul] at hi
    simpa [mulVec, dotProduct, xRe, Pi.smul_apply, smul_eq_mul] using hi
  have hIm : A *ᵥ xIm = perronRoot A • xIm := by
    ext i
    have hi := congrArg Complex.im (congrFun hz_eig i)
    simp only [mulVec, dotProduct, Matrix.map_apply, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at hi
    simpa [mulVec, dotProduct, xIm, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨a, ha⟩ := eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig hRe
  obtain ⟨b, hb⟩ := eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig hIm
  refine ⟨⟨a, b⟩, ?_⟩
  funext i
  apply Complex.ext
  · have hai := congrFun ha i
    simp only [xRe, Pi.smul_apply, smul_eq_mul] at hai
    simp [hai]
  · have hbi := congrFun hb i
    simp only [xIm, Pi.smul_apply, smul_eq_mul] at hbi
    simp [hbi]

/-- The real eigenspace of `A` for `perronRoot A` is the `1`-dimensional line spanned by any
strictly positive Perron eigenvector `v`. -/
theorem eigenspace_perronRoot_eq_span {A : Matrix n n ℝ} (hA : A.IsIrreducible)
    {v : n → ℝ} (hv_pos : ∀ i, 0 < v i) (hv_eig : A *ᵥ v = perronRoot A • v) :
    Module.End.eigenspace A.toLin' (perronRoot A) = Submodule.span ℝ {v} := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨c, rfl⟩ := eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig
      (by simpa [Matrix.toLin'_apply] using hx)
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.toLin'_apply, mulVec_smul, hv_eig, smul_comm]

/-- Geometric simplicity over `ℝ`: the eigenspace of `A` for `perronRoot A` has dimension `1`. -/
theorem finrank_eigenspace_perronRoot {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    Module.finrank ℝ (Module.End.eigenspace A.toLin' (perronRoot A)) = 1 := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  have hv0 : v ≠ 0 := by
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hv_pos i₀; simp [h0] at this
  rw [eigenspace_perronRoot_eq_span hA hv_pos hv_eig, finrank_span_singleton hv0]

/-- Geometric simplicity over `ℂ`: the complex eigenspace of `A.map Complex.ofReal` for
`(perronRoot A : ℂ)` has dimension `1`. -/
theorem finrank_eigenspace_perronRoot_complex {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    Module.finrank ℂ (Module.End.eigenspace (A.map Complex.ofReal).toLin' (perronRoot A : ℂ)) = 1 := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  let vC : n → ℂ := fun i => (v i : ℂ)
  have hvC0 : vC ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have : (v i₀ : ℂ) = 0 := congrFun h0 i₀
    linarith [hv_pos i₀, Complex.ofReal_eq_zero.mp this]
  have hvC_eig : (A.map Complex.ofReal) *ᵥ vC = (perronRoot A : ℂ) • vC := by
    ext i
    simp only [mulVec, dotProduct, Matrix.map_apply, vC, Pi.smul_apply, smul_eq_mul]
    have hi : ∑ j, A i j * v j = perronRoot A * v i := by
      simpa [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hv_eig i
    calc ∑ j, (A i j : ℂ) * (v j : ℂ)
        = ((∑ j, A i j * v j : ℝ) : ℂ) := by push_cast; rfl
      _ = ((perronRoot A * v i : ℝ) : ℂ) := by rw [hi]
      _ = (perronRoot A : ℂ) * (v i : ℂ) := by push_cast; rfl
  have hspan : Module.End.eigenspace (A.map Complex.ofReal).toLin' (perronRoot A : ℂ) =
      Submodule.span ℂ {vC} := by
    ext z
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hz
      obtain ⟨c, rfl⟩ := eq_smul_of_map_mulVec_eq_perronRoot hA hv_pos hv_eig
        (by simpa [Matrix.toLin'_apply] using hz)
      exact ⟨c, rfl⟩
    · rintro ⟨c, rfl⟩
      rw [Matrix.toLin'_apply, mulVec_smul, hvC_eig, smul_comm]
  rw [hspan, finrank_span_singleton hvC0]

/-- The generalized eigenspace of an irreducible matrix `A` for `perronRoot A` collapses to the
ordinary eigenspace (no Jordan blocks of size `≥ 2`), by biorthogonality `w ⬝ᵥ v > 0`. -/
theorem maxGenEigenspace_perronRoot_eq_eigenspace {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    Module.End.maxGenEigenspace A.toLin' (perronRoot A) = Module.End.eigenspace A.toLin' (perronRoot A) := by
  obtain ⟨v, hv_pos, hv_eig⟩ := exists_pos_eigenvector_of_isIrreducible hA
  obtain ⟨w, hw_pos, hw_eig⟩ := exists_pos_left_eigenvector_of_isIrreducible hA
  have hwv_pos : 0 < w ⬝ᵥ v := by
    obtain ⟨i₀⟩ := ‹Nonempty n›
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_pos (hw_pos i₀) (hv_pos i₀))
      (Finset.single_le_sum (fun i _ => mul_nonneg (le_of_lt (hw_pos i)) (le_of_lt (hv_pos i)))
        (Finset.mem_univ i₀))
  refine le_antisymm ?_ Module.End.eigenspace_le_maxGenEigenspace
  intro u hu
  rw [Module.End.mem_maxGenEigenspace] at hu
  obtain ⟨k, hk⟩ := hu
  rw [Module.End.mem_eigenspace_iff]
  have hind : ∀ m : ℕ, ∀ x : n → ℝ,
      ((A.toLin' - perronRoot A • 1) ^ m) x = 0 → A *ᵥ x = perronRoot A • x := by
    intro m
    induction m with
    | zero =>
      intro x hx
      simp only [pow_zero, Module.End.one_apply] at hx
      simp [hx]
    | succ m ih =>
      intro x hx
      rw [pow_succ, Module.End.mul_apply] at hx
      set y : n → ℝ := (A.toLin' - perronRoot A • 1) x
      have hy_eig : A *ᵥ y = perronRoot A • y := ih y hx
      obtain ⟨c, hc⟩ := eq_smul_of_mulVec_eq_perronRoot hA hv_pos hv_eig hy_eig
      have hy_def : y = A *ᵥ x - perronRoot A • x := by
        simp [y, Matrix.toLin'_apply]
      have hdot : c * (w ⬝ᵥ v) = 0 := by
        calc c * (w ⬝ᵥ v)
            = w ⬝ᵥ (c • v) := by rw [dotProduct_smul, smul_eq_mul]
          _ = w ⬝ᵥ y := by rw [← hc]
          _ = w ⬝ᵥ (A *ᵥ x - perronRoot A • x) := by rw [hy_def]
          _ = w ⬝ᵥ (A *ᵥ x) - w ⬝ᵥ (perronRoot A • x) := by rw [dotProduct_sub]
          _ = (w ᵥ* A) ⬝ᵥ x - perronRoot A * (w ⬝ᵥ x) := by
              rw [dotProduct_mulVec, dotProduct_smul, smul_eq_mul]
          _ = (perronRoot A • w) ⬝ᵥ x - perronRoot A * (w ⬝ᵥ x) := by rw [hw_eig]
          _ = perronRoot A * (w ⬝ᵥ x) - perronRoot A * (w ⬝ᵥ x) := by
              rw [smul_dotProduct, smul_eq_mul]
          _ = 0 := sub_self _
      have hc0 : c = 0 := (mul_eq_zero.mp hdot).resolve_right (ne_of_gt hwv_pos)
      have hy0 : y = 0 := by rw [hc, hc0, zero_smul]
      exact sub_eq_zero.mp (hy_def.symm.trans hy0)
  simpa [Matrix.toLin'_apply] using hind k u hk

/-- **Algebraic simplicity:** For an irreducible nonnegative matrix `A`, `perronRoot A` is a
simple root of the characteristic polynomial `A.charpoly`. -/
theorem rootMultiplicity_charpoly_perronRoot {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    A.charpoly.rootMultiplicity (perronRoot A) = 1 := by
  rw [← Matrix.charpoly_toLin' A, ← LinearMap.finrank_maxGenEigenspace_eq,
    maxGenEigenspace_perronRoot_eq_eigenspace hA, finrank_eigenspace_perronRoot hA]

/-- Equivalently, the derivative of `A.charpoly` is nonzero at `perronRoot A`. -/
theorem eval_derivative_charpoly_perronRoot_ne_zero {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    (Polynomial.derivative A.charpoly).eval (perronRoot A) ≠ 0 := by
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hmult : A.charpoly.rootMultiplicity (perronRoot A) = 1 :=
    rootMultiplicity_charpoly_perronRoot hA
  have hdvd : (Polynomial.X - Polynomial.C (perronRoot A)) ^ 1 ∣ A.charpoly := by
    rw [← hmult]
    exact Polynomial.pow_rootMultiplicity_dvd A.charpoly (perronRoot A)
  rw [pow_one] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hq_ne : q.eval (perronRoot A) ≠ 0 := by
    intro hq0
    have hdvd_q : (Polynomial.X - Polynomial.C (perronRoot A)) ∣ q :=
      Polynomial.dvd_iff_isRoot.mpr hq0
    obtain ⟨r, hr⟩ := hdvd_q
    have hdvd2 : (Polynomial.X - Polynomial.C (perronRoot A)) ^ 2 ∣ A.charpoly := by
      refine ⟨r, ?_⟩
      rw [hq, hr]
      ring
    have hle2 : 2 ≤ A.charpoly.rootMultiplicity (perronRoot A) :=
      (Polynomial.le_rootMultiplicity_iff hne).mpr hdvd2
    omega
  have hderiv : Polynomial.derivative A.charpoly =
      q + (Polynomial.X - Polynomial.C (perronRoot A)) * Polynomial.derivative q := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  rw [hderiv]
  simp [hq_ne]

/-- Algebraic simplicity over `ℂ`: `(perronRoot A : ℂ)` is a simple root of the complex
characteristic polynomial `(A.map Complex.ofReal).charpoly`. -/
theorem rootMultiplicity_charpoly_perronRoot_complex {A : Matrix n n ℝ} (hA : A.IsIrreducible) :
    (A.map Complex.ofReal).charpoly.rootMultiplicity (perronRoot A : ℂ) = 1 := by
  have hmap : (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom := by
    change (A.map Complex.ofRealHom).charpoly = _
    exact Matrix.charpoly_map A Complex.ofRealHom
  have hne : (A.map Complex.ofReal).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hroot : (A.map Complex.ofReal).charpoly.IsRoot (perronRoot A : ℂ) :=
    (Matrix.mem_spectrum_iff_isRoot_charpoly).mp (perronRoot_mem_spectrum_complex hA)
  have hge1 : 1 ≤ (A.map Complex.ofReal).charpoly.rootMultiplicity (perronRoot A : ℂ) := by
    rw [Polynomial.le_rootMultiplicity_iff hne, pow_one]
    exact Polynomial.dvd_iff_isRoot.mpr hroot
  have hle1 : (A.map Complex.ofReal).charpoly.rootMultiplicity (perronRoot A : ℂ) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hdvd2 : (Polynomial.X - Polynomial.C (perronRoot A : ℂ)) ^ 2 ∣
        (A.map Complex.ofReal).charpoly :=
      (Polynomial.le_rootMultiplicity_iff hne).mp hgt
    obtain ⟨r, hr⟩ := hdvd2
    have hderiv0 : (Polynomial.derivative (A.map Complex.ofReal).charpoly).eval
        (perronRoot A : ℂ) = 0 := by
      have hd : Polynomial.derivative (A.map Complex.ofReal).charpoly =
          2 * (Polynomial.X - Polynomial.C (perronRoot A : ℂ)) * r +
            (Polynomial.X - Polynomial.C (perronRoot A : ℂ)) ^ 2 * Polynomial.derivative r := by
        rw [hr, Polynomial.derivative_mul, sq, Polynomial.derivative_mul,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero]
        ring
      rw [hd]
      simp
    have hderiv_map : (Polynomial.derivative (A.map Complex.ofReal).charpoly).eval
        (perronRoot A : ℂ) = Complex.ofRealHom ((Polynomial.derivative A.charpoly).eval (perronRoot A)) := by
      rw [hmap, Polynomial.derivative_map]; exact Polynomial.eval_map_apply Complex.ofRealHom (perronRoot A)
    rw [hderiv_map] at hderiv0
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_eq_zero] at hderiv0
    exact eval_derivative_charpoly_perronRoot_ne_zero hA hderiv0
  omega

end GeometricAndAlgebraicSimplicity

section Monotonicity

variable [Nonempty n]

/-- Weak monotonicity of the Perron root: if `A` and `B` are irreducible and `B ≤ A` entrywise,
then `perronRoot B ≤ perronRoot A`. -/
theorem perronRoot_le_of_le {A B : Matrix n n ℝ} (hA : A.IsIrreducible) (hB : B.IsIrreducible)
    (hBA : ∀ i j, B i j ≤ A i j) :
    perronRoot B ≤ perronRoot A := by
  obtain ⟨u, hu_pos, hu_eig⟩ := exists_pos_eigenvector_of_isIrreducible hB
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu_pos i)
  have hu0 : u ≠ 0 := by
    intro h0; obtain ⟨i₀⟩ := ‹Nonempty n›; have := hu_pos i₀; simp [h0] at this
  refine le_perronRoot_of_smul_le_mulVec hA hu_nn hu0 fun i => ?_
  calc perronRoot B * u i = (B *ᵥ u) i := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrFun hu_eig i).symm
    _ ≤ (A *ᵥ u) i := by
        simp only [mulVec, dotProduct]
        exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hu_nn j)

/-- **Strict monotonicity (spectral form):** If `A` is irreducible, `0 ≤ B ≤ A` entrywise, and
`B ≠ A`, then every complex eigenvalue `μ` of `B.map Complex.ofReal` satisfies
`‖μ‖ < perronRoot A`. -/
theorem norm_lt_perronRoot_of_le_ne {A B : Matrix n n ℝ} (hA : A.IsIrreducible)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) (hne : B ≠ A)
    {μ : ℂ} {z : n → ℂ} (hz : z ≠ 0) (heig : (B.map Complex.ofReal) *ᵥ z = μ • z) :
    ‖μ‖ < perronRoot A := by
  let x : n → ℝ := fun i => ‖z i‖
  have hx_nn : ∀ i, 0 ≤ x i := fun i => norm_nonneg (z i)
  have hx0 : x ≠ 0 := by
    intro h0
    apply hz
    ext i
    exact norm_eq_zero.mp (congrFun h0 i)
  have hBx : ∀ i, ‖μ‖ * x i ≤ (B *ᵥ x) i := by
    intro i
    have hi : ((B.map Complex.ofReal) *ᵥ z) i = μ * z i := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig i
    calc ‖μ‖ * x i = ‖μ * z i‖ := (norm_mul μ (z i)).symm
      _ = ‖((B.map Complex.ofReal) *ᵥ z) i‖ := by rw [hi]
      _ ≤ (B *ᵥ x) i := norm_mulVec_le_mulVec_norm hB_nn z i
  have hBAx : ∀ i, (B *ᵥ x) i ≤ (A *ᵥ x) i := by
    intro i
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hBA i j) (hx_nn j)
  have hAx : ∀ i, ‖μ‖ * x i ≤ (A *ᵥ x) i := fun i => le_trans (hBx i) (hBAx i)
  have hle : ‖μ‖ ≤ perronRoot A := le_perronRoot_of_smul_le_mulVec hA hx_nn hx0 hAx
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hAx_eq : A *ᵥ x = perronRoot A • x := by
      by_contra hAx_ne
      have hlt := lt_perronRoot_of_smul_le_mulVec_ne hA hx_nn hx0
        (fun i => heq ▸ hAx i) (Ne.symm hAx_ne)
      exact lt_irrefl _ hlt
    have hx_pos : ∀ i, 0 < x i :=
      pos_of_mulVec_le_smul hA hx_nn hx0
        (fun i => le_of_eq (by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAx_eq i))
    have hex : ∃ i₀ j₀, B i₀ j₀ < A i₀ j₀ := by
      by_contra hall
      push Not at hall
      apply hne
      ext i j
      exact le_antisymm (hBA i j) (hall i j)
    obtain ⟨i₀, j₀, hlt_entry⟩ := hex
    have hstrict : (B *ᵥ x) i₀ < (A *ᵥ x) i₀ := by
      simp only [mulVec, dotProduct]
      exact Finset.sum_lt_sum
        (fun j _ => mul_le_mul_of_nonneg_right (hBA i₀ j) (hx_nn j))
        ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_right hlt_entry (hx_pos j₀)⟩
    have h1 : perronRoot A * x i₀ ≤ (B *ᵥ x) i₀ := heq ▸ hBx i₀
    have h2 : (A *ᵥ x) i₀ = perronRoot A * x i₀ := by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun hAx_eq i₀
    linarith

/-- Strict monotonicity for the complex spectrum: if `A` is irreducible, `0 ≤ B ≤ A`, and `B ≠ A`,
then every `μ ∈ spectrum ℂ (B.map Complex.ofReal)` satisfies `‖μ‖ < perronRoot A`. -/
theorem norm_lt_perronRoot_of_mem_spectrum_of_le_ne {A B : Matrix n n ℝ} (hA : A.IsIrreducible)
    (hB_nn : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) (hne : B ≠ A)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ (B.map Complex.ofReal)) :
    ‖μ‖ < perronRoot A := by
  obtain ⟨z, hz0, heig⟩ := (mem_spectrum_iff_exists_eigenvector (B.map Complex.ofReal) μ).mp hμ
  exact norm_lt_perronRoot_of_le_ne hA hB_nn hBA hne hz0 heig

/-- **Strict monotonicity of the Perron root:** If `A` and `B` are irreducible with `B ≤ A`
entrywise and `B ≠ A`, then `perronRoot B < perronRoot A`. -/
theorem perronRoot_lt_of_le_ne {A B : Matrix n n ℝ} (hA : A.IsIrreducible) (hB : B.IsIrreducible)
    (hBA : ∀ i j, B i j ≤ A i j) (hne : B ≠ A) :
    perronRoot B < perronRoot A := by
  have hlt := norm_lt_perronRoot_of_mem_spectrum_of_le_ne hA hB.nonneg hBA hne
    (perronRoot_mem_spectrum_complex hB)
  rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (perronRoot_pos_of_isIrreducible hB))] at hlt
  exact hlt

end Monotonicity

end TruthMines.Core.LinearAlgebra.PerronFrobenius

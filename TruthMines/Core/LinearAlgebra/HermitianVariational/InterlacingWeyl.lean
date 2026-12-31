/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.HermitianVariational.CourantFischer
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Poincaré Separation, Cauchy Interlacing, and Weyl Eigenvalue Inequalities

This module proves three cornerstone spectral theorems for symmetric operators on
finite-dimensional inner product spaces over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and their Hermitian
matrix specializations (R. A. Horn & C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ.
Press, 2012, Theorems 4.3.1, 4.3.17, 4.3.28, and Corollary 4.3.37; R. Bhatia, *Matrix Analysis*,
GTM 169, Springer, 1997, Chapter III):

1. **Poincaré Separation / Isometric Compression Interlacing** (`poincare_separation`,
   `poincare_separation_submodule`): for any linear isometry `V : W →ₗᵢ[𝕜] E`
   (`m = finrank W ≤ finrank E = n`), the compressed symmetric operator
   `T_W = adjoint V ∘ T ∘ V` satisfies
   `λ_k(T) ≤ λ_k(T_W) ≤ λ_{k + n - m}(T)` for all `k : Fin m`.
2. **Cauchy Interlacing Theorem** (`cauchy_interlacing`, `cauchy_interlacing_codim_one`):
   for any Hermitian matrix `A : Matrix n n 𝕜` and any injection `f : m ↪ n`, the principal
   submatrix `B = A.submatrix f f` is Hermitian and satisfies
   `λ_k(A) ≤ λ_k(B) ≤ λ_{k + |n| - |m|}(A)` for all `k : Fin |m|`.
3. **Weyl's Eigenvalue Inequalities, Monotonicity, and Perturbation Bounds** (`weyl_lower`,
   `weyl_upper`, `weyl_monotone`, `weyl_perturbation_bounds`, `weyl_perturbation_spectral_radius`,
   `weyl_perturbation_opNorm`, plus Hermitian matrix versions `matrix_weyl_*`):
   for symmetric `A, B`:
   * `λ_i(A) + λ_j(B) ≤ λ_{i + j}(A + B)` (`i + j < n`),
   * `λ_{i + j - (n - 1)}(A + B) ≤ λ_i(A) + λ_j(B)` (`n - 1 ≤ i + j`),
   * `λ_k(A) ≤ λ_k(A + B)` when `B` is positive semidefinite,
   * `|λ_k(A + B) - λ_k(A)| ≤ max |λ_0(B)| |λ_{n-1}(B)| ≤ ‖B‖`.
-/

set_option autoImplicit false

open scoped InnerProductSpace Matrix ComplexOrder

@[expose] public section

namespace TruthMines.Core.LinearAlgebra.HermitianVariational

section Poincare

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- The compression `V† ∘ T ∘ V : W →ₗ[𝕜] W` of a linear map `T : E →ₗ[𝕜] E` along a linear
isometry `V : W →ₗᵢ[𝕜] E`. -/
noncomputable def compressOperator (T : E →ₗ[𝕜] E) (V : W →ₗᵢ[𝕜] E) : W →ₗ[𝕜] W :=
  LinearMap.adjoint V.toLinearMap ∘ₗ T ∘ₗ V.toLinearMap

/-- Compression of a symmetric operator along a linear isometry is symmetric. -/
theorem isSymmetric_compressOperator {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : W →ₗᵢ[𝕜] E) :
    (compressOperator T V).IsSymmetric :=
  hT.adjoint_conj V.toLinearMap

/-- Compression preserves the Rayleigh quotient: `R(V† T V, w) = R(T, V w)`. -/
theorem rayleighQuotient_compressOperator (T : E →ₗ[𝕜] E) (V : W →ₗᵢ[𝕜] E) (w : W) :
    rayleighQuotient (compressOperator T V) w = rayleighQuotient T (V w) := by
  rw [rayleighQuotient_eq_re_inner_div, rayleighQuotient_eq_re_inner_div, V.norm_map]
  congr 2
  exact LinearMap.adjoint_inner_left V.toLinearMap w (T (V w))

omit [FiniteDimensional 𝕜 W] in
theorem finrank_le_of_linearIsometry (V : W →ₗᵢ[𝕜] E) :
    Module.finrank 𝕜 W ≤ Module.finrank 𝕜 E :=
  LinearMap.finrank_le_finrank_of_injective V.injective

/-- Lower Poincaré separation inequality: `λ_k(T) ≤ λ_k(V† T V)`. -/
theorem poincare_separation_lower {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : W →ₗᵢ[𝕜] E)
    (k : Fin (Module.finrank 𝕜 W)) :
    sortedEigenvalues hT ⟨k.val, lt_of_lt_of_le k.isLt (finrank_le_of_linearIsometry V)⟩ ≤
      sortedEigenvalues (isSymmetric_compressOperator hT V) k := by
  have hTW := isSymmetric_compressOperator hT V
  obtain ⟨SW, hSW_dim, hSW_le⟩ := exists_submodule_rayleighQuotient_le hTW k
  let S : Submodule 𝕜 E := SW.map V.toLinearMap
  have hS_dim : Module.finrank 𝕜 S = k.val + 1 := by
    have hrange : LinearMap.range (V.toLinearMap.comp SW.subtype) = S := by
      ext x
      simp [S, LinearMap.mem_range, Submodule.mem_map]
    rw [← hrange, LinearMap.finrank_range_of_inj (fun a b h => Subtype.ext (V.injective h)), hSW_dim]
  obtain ⟨x, hxS, hx0, hle⟩ :=
    exists_nonzero_le_rayleighQuotient_of_finrank hT
      ⟨k.val, lt_of_lt_of_le k.isLt (finrank_le_of_linearIsometry V)⟩ hS_dim.ge
  rcases hxS with ⟨w, hwSW, rfl⟩
  have hw0 : w ≠ 0 := fun h => hx0 (by simp [h])
  calc
    sortedEigenvalues hT ⟨k.val, lt_of_lt_of_le k.isLt (finrank_le_of_linearIsometry V)⟩
        ≤ rayleighQuotient T (V w) := hle
    _ = rayleighQuotient (compressOperator T V) w := (rayleighQuotient_compressOperator T V w).symm
    _ ≤ sortedEigenvalues hTW k := hSW_le w hwSW hw0

/-- Upper Poincaré separation inequality: `λ_k(V† T V) ≤ λ_{k + n - m}(T)`. -/
theorem poincare_separation_upper {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : W →ₗᵢ[𝕜] E)
    (k : Fin (Module.finrank 𝕜 W)) :
    sortedEigenvalues (isSymmetric_compressOperator hT V) k ≤
      sortedEigenvalues hT
        ⟨k.val + (Module.finrank 𝕜 E - Module.finrank 𝕜 W), by
          have := k.isLt
          have := finrank_le_of_linearIsometry V
          omega⟩ := by
  have hnegT : (-T).IsSymmetric := by intro x y; simp [hT x y]
  have hlow := poincare_separation_lower hnegT V k.rev
  have hcomp_neg : compressOperator (-T) V = -compressOperator T V := by
    ext w
    simp [compressOperator]
  have hTW := isSymmetric_compressOperator hT V
  have hnegTW : (-compressOperator T V).IsSymmetric := by intro x y; simp [hTW x y]
  have heq :
      sortedEigenvalues (isSymmetric_compressOperator hnegT V) k.rev =
        sortedEigenvalues hnegTW k.rev := by
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [hcomp_neg]
  rw [heq, sortedEigenvalues_neg hT, sortedEigenvalues_neg hTW] at hlow
  have hidx1 : k.rev.rev = k := Fin.rev_rev k
  have hidx2 :
      (⟨k.rev.val, lt_of_lt_of_le k.rev.isLt (finrank_le_of_linearIsometry V)⟩ :
          Fin (Module.finrank 𝕜 E)).rev =
        ⟨k.val + (Module.finrank 𝕜 E - Module.finrank 𝕜 W), by
          have := k.isLt
          have := finrank_le_of_linearIsometry V
          omega⟩ := by
    ext
    have := k.isLt
    have := finrank_le_of_linearIsometry V
    simp only [Fin.val_rev]
    omega
  rw [hidx1, hidx2] at hlow
  linarith

/-- **Poincaré Separation Theorem / Isometric Compression Interlacing**
(Horn–Johnson Corollary 4.3.37 / Theorem 4.3.28):
for any linear isometry `V : W →ₗᵢ[𝕜] E` with `m = finrank W ≤ finrank E = n`, the compressed
symmetric operator `T_W = V† ∘ T ∘ V` satisfies
`λ_k(T) ≤ λ_k(T_W) ≤ λ_{k + n - m}(T)` for every `k : Fin m`. -/
theorem poincare_separation {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (V : W →ₗᵢ[𝕜] E)
    (k : Fin (Module.finrank 𝕜 W)) :
    sortedEigenvalues hT ⟨k.val, lt_of_lt_of_le k.isLt (finrank_le_of_linearIsometry V)⟩ ≤
        sortedEigenvalues (isSymmetric_compressOperator hT V) k ∧
      sortedEigenvalues (isSymmetric_compressOperator hT V) k ≤
        sortedEigenvalues hT
          ⟨k.val + (Module.finrank 𝕜 E - Module.finrank 𝕜 W), by
            have := k.isLt
            have := finrank_le_of_linearIsometry V
            omega⟩ :=
  ⟨poincare_separation_lower hT V k, poincare_separation_upper hT V k⟩

/-- **Subspace Compression Interlacing**: specialization of `poincare_separation` to the canonical
isometric inclusion `U.subtypeₗᵢ : U →ₗᵢ[𝕜] E` of any subspace `U : Submodule 𝕜 E`. -/
theorem poincare_separation_submodule {T : E →ₗ[𝕜] E} (hT : T.IsSymmetric) (U : Submodule 𝕜 E)
    (k : Fin (Module.finrank 𝕜 U)) :
    sortedEigenvalues hT
          ⟨k.val, lt_of_lt_of_le k.isLt (finrank_le_of_linearIsometry U.subtypeₗᵢ)⟩ ≤
        sortedEigenvalues (isSymmetric_compressOperator hT U.subtypeₗᵢ) k ∧
      sortedEigenvalues (isSymmetric_compressOperator hT U.subtypeₗᵢ) k ≤
        sortedEigenvalues hT
          ⟨k.val + (Module.finrank 𝕜 E - Module.finrank 𝕜 U), by
            have := k.isLt
            have := finrank_le_of_linearIsometry U.subtypeₗᵢ
            omega⟩ :=
  poincare_separation hT U.subtypeₗᵢ k

end Poincare

section CauchyInterlacing

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Compressing `A.toEuclideanLin` along Mathlib's zero-extension coordinate isometry
`LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f` yields the linear map of the principal submatrix
`(A.submatrix f f).toEuclideanLin`. -/
theorem compressOperator_toEuclideanLin_eq_submatrix (A : Matrix n n 𝕜) (f : m ↪ n) :
    compressOperator A.toEuclideanLin (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f) =
      (A.submatrix f f).toEuclideanLin := by
  let V : EuclideanSpace 𝕜 m →ₗᵢ[𝕜] EuclideanSpace 𝕜 n :=
    LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f
  refine LinearMap.ext fun x => ext_inner_right 𝕜 fun y => ?_
  change ⟪LinearMap.adjoint V.toLinearMap (A.toEuclideanLin (V x)), y⟫_𝕜 =
    ⟪(A.submatrix f f).toEuclideanLin x, y⟫_𝕜
  rw [LinearMap.adjoint_inner_left]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (V y).ofLp ⬝ᵥ star (A *ᵥ (V x).ofLp) = y.ofLp ⬝ᵥ star ((A.submatrix f f) *ᵥ x.ofLp)
  have hmul : ∀ j : n, (A *ᵥ (V x).ofLp) j = ∑ i : m, A j (f i) * x i := by
    intro j
    simp only [Matrix.mulVec, dotProduct]
    have hfun : (fun k : n => A j k * (V x).ofLp k) =
        Function.extend f (fun i : m => A j (f i) * x i) 0 := by
      funext k
      by_cases hk : ∃ i : m, f i = k
      · rcases hk with ⟨i, rfl⟩
        simp [V, f.injective.extend_apply]
      · have hk' : k ∉ Set.range f := hk
        simp [V, Function.extend_apply' _ _ _ hk']
    rw [hfun, Finset.sum_extend_zero_of_injective _ f.injective (fun _ => Finset.mem_univ _)]
  simp only [dotProduct, Pi.star_apply, hmul]
  have houter : (fun j : n => (V y).ofLp j * star (∑ i : m, A j (f i) * x i)) =
      Function.extend f (fun l : m => y l * star (∑ i : m, A (f l) (f i) * x i)) 0 := by
    funext j
    by_cases hj : ∃ l : m, f l = j
    · rcases hj with ⟨l, rfl⟩
      simp [V, f.injective.extend_apply]
    · have hj' : j ∉ Set.range f := hj
      simp [V, Function.extend_apply' _ _ _ hj']
  rw [houter, Finset.sum_extend_zero_of_injective _ f.injective (fun _ => Finset.mem_univ _)]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]

/-- **Cauchy Interlacing Theorem for Principal Submatrices**
(Horn–Johnson Theorem 4.3.28):
for any Hermitian matrix `A : Matrix n n 𝕜` and any injection `f : m ↪ n`, the principal submatrix
`B = A.submatrix f f` is Hermitian and its sorted eigenvalues satisfy
`λ_k(A) ≤ λ_k(B) ≤ λ_{k + |n| - |m|}(A)` for every `k : Fin (Fintype.card m)`. -/
theorem cauchy_interlacing {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n)
    (k : Fin (Fintype.card m)) :
    matrixSortedEigenvalues hA
          ⟨k.val, lt_of_lt_of_le k.isLt (Fintype.card_le_of_injective f f.injective)⟩ ≤
        matrixSortedEigenvalues (hA.submatrix f) k ∧
      matrixSortedEigenvalues (hA.submatrix f) k ≤
        matrixSortedEigenvalues hA
          ⟨k.val + (Fintype.card n - Fintype.card m), by
            have := k.isLt
            have := Fintype.card_le_of_injective f f.injective
            omega⟩ := by
  let V : EuclideanSpace 𝕜 m →ₗᵢ[𝕜] EuclideanSpace 𝕜 n := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hB := hA.submatrix f
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hpoinc := poincare_separation hsymA V (k.cast finrank_euclideanSpace.symm)
  have hcomp := compressOperator_toEuclideanLin_eq_submatrix A f
  have hBeq :
      sortedEigenvalues (isSymmetric_compressOperator hsymA V)
          (k.cast finrank_euclideanSpace.symm) =
        matrixSortedEigenvalues hB k := by
    rw [matrixSortedEigenvalues_eq_sortedEigenvalues hB k]
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [hcomp]
  rw [hBeq] at hpoinc
  refine ⟨?_, ?_⟩
  · have h1 := hpoinc.1
    rw [sortedEigenvalues_toEuclideanLin_eq hA] at h1
    exact h1
  · have h2 := hpoinc.2
    rw [sortedEigenvalues_toEuclideanLin_eq hA] at h2
    convert h2 using 2
    ext
    simp [finrank_euclideanSpace]

/-- **Codimension-1 Cauchy Interlacing Theorem** (bordering / single row-column deletion,
Horn–Johnson Theorem 4.3.17): when `|n| = |m| + 1`,
`λ_k(A) ≤ λ_k(A.submatrix f f) ≤ λ_{k + 1}(A)` for all `k : Fin |m|`. -/
theorem cauchy_interlacing_codim_one {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : m ↪ n)
    (hcard : Fintype.card n = Fintype.card m + 1) (k : Fin (Fintype.card m)) :
    matrixSortedEigenvalues hA ⟨k.val, by omega⟩ ≤
        matrixSortedEigenvalues (hA.submatrix f) k ∧
      matrixSortedEigenvalues (hA.submatrix f) k ≤
        matrixSortedEigenvalues hA ⟨k.val + 1, by omega⟩ := by
  have h := cauchy_interlacing hA f k
  refine ⟨h.1, ?_⟩
  convert h.2 using 2
  ext
  simp [hcard]

end CauchyInterlacing

section Weyl

variable {𝕜 : Type*} [RCLike 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Weyl's Lower Eigenvalue Inequality** (Horn–Johnson Theorem 4.3.1):
for symmetric operators `A, B : E →ₗ[𝕜] E` and `i, j : Fin (Module.finrank 𝕜 E)` with
`i + j < n`, `λ_i(A) + λ_j(B) ≤ λ_{i + j}(A + B)`. -/
theorem weyl_lower {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {i j : Fin (Module.finrank 𝕜 E)} (hij : i.val + j.val < Module.finrank 𝕜 E) :
    sortedEigenvalues hA i + sortedEigenvalues hB j ≤
      sortedEigenvalues (hA.add hB) ⟨i.val + j.val, hij⟩ := by
  let UA := Submodule.span 𝕜 ((sortedEigenvectorBasis hA) '' {r | i ≤ r})
  let UB := Submodule.span 𝕜 ((sortedEigenvectorBasis hB) '' {r | j ≤ r})
  have hUA : Module.finrank 𝕜 UA = Module.finrank 𝕜 E - i.val :=
    finrank_span_sortedEigenvectorBasis_ge hA i
  have hUB : Module.finrank 𝕜 UB = Module.finrank 𝕜 E - j.val :=
    finrank_span_sortedEigenvectorBasis_ge hB j
  have hUAB_dim :
      Module.finrank 𝕜 E - i.val - j.val ≤ Module.finrank 𝕜 (UA ⊓ UB : Submodule 𝕜 E) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq UA UB
    have hsup : Module.finrank 𝕜 (UA ⊔ UB : Submodule 𝕜 E) ≤ Module.finrank 𝕜 E :=
      Submodule.finrank_le _
    omega
  obtain ⟨S, hS_dim, hS_le⟩ :=
    exists_submodule_rayleighQuotient_le (hA.add hB) ⟨i.val + j.val, hij⟩
  have hlt :
      Module.finrank 𝕜 E < Module.finrank 𝕜 (UA ⊓ UB : Submodule 𝕜 E) + Module.finrank 𝕜 S := by
    dsimp only at hS_dim
    omega
  obtain ⟨x, hx, hx0⟩ := exists_nonzero_mem_inf_of_finrank_lt hlt
  have hxA : sortedEigenvalues hA i ≤ rayleighQuotient A x :=
    le_rayleighQuotient_of_mem_span_ge hA i hx.1.1 hx0
  have hxB : sortedEigenvalues hB j ≤ rayleighQuotient B x :=
    le_rayleighQuotient_of_mem_span_ge hB j hx.1.2 hx0
  have hxAB : rayleighQuotient (A + B) x ≤ sortedEigenvalues (hA.add hB) ⟨i.val + j.val, hij⟩ :=
    hS_le x hx.2 hx0
  rw [rayleighQuotient_add] at hxAB
  linarith

/-- **Weyl's Upper Eigenvalue Inequality** (Horn–Johnson Theorem 4.3.1):
for symmetric operators `A, B : E →ₗ[𝕜] E` and `i, j : Fin (Module.finrank 𝕜 E)` with
`n - 1 ≤ i + j`, `λ_{i + j - (n - 1)}(A + B) ≤ λ_i(A) + λ_j(B)`. -/
theorem weyl_upper {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    {i j : Fin (Module.finrank 𝕜 E)} (hij : Module.finrank 𝕜 E - 1 ≤ i.val + j.val) :
    sortedEigenvalues (hA.add hB)
        ⟨i.val + j.val - (Module.finrank 𝕜 E - 1), by
          have := i.isLt
          have := j.isLt
          omega⟩ ≤
      sortedEigenvalues hA i + sortedEigenvalues hB j := by
  have hnegA : (-A).IsSymmetric := by intro x y; simp [hA x y]
  have hnegB : (-B).IsSymmetric := by intro x y; simp [hB x y]
  have hnegAB : (-(A + B)).IsSymmetric := by rw [neg_add]; exact hnegA.add hnegB
  have hrev_lt : i.rev.val + j.rev.val < Module.finrank 𝕜 E := by
    have := i.isLt
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  have hlow := weyl_lower hnegA hnegB hrev_lt
  have heq :
      sortedEigenvalues (hnegA.add hnegB) ⟨i.rev.val + j.rev.val, hrev_lt⟩ =
        sortedEigenvalues hnegAB ⟨i.rev.val + j.rev.val, hrev_lt⟩ := by
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [neg_add]
  rw [heq, sortedEigenvalues_neg hA, sortedEigenvalues_neg hB,
    sortedEigenvalues_neg (hA.add hB)] at hlow
  rw [Fin.rev_rev, Fin.rev_rev] at hlow
  have hidx :
      (⟨i.rev.val + j.rev.val, hrev_lt⟩ : Fin (Module.finrank 𝕜 E)).rev =
        ⟨i.val + j.val - (Module.finrank 𝕜 E - 1), by
          have := i.isLt
          have := j.isLt
          omega⟩ := by
    ext
    have := i.isLt
    have := j.isLt
    simp only [Fin.val_rev]
    omega
  rw [hidx] at hlow
  linarith

/-- **Weyl's Monotonicity Theorem** (Horn–Johnson Corollary 4.3.12):
if `B` is symmetric and positive semidefinite (`∀ x, 0 ≤ RCLike.re ⟪x, B x⟫_𝕜`), then
`λ_k(A) ≤ λ_k(A + B)` for every `k`. -/
theorem weyl_monotone {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hB_psd : ∀ x : E, 0 ≤ RCLike.re ⟪x, B x⟫_𝕜)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hA k ≤ sortedEigenvalues (hA.add hB) k := by
  have hk0 : 0 < Module.finrank 𝕜 E := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hlow := weyl_lower hA hB (i := k) (j := ⟨0, hk0⟩) (by simp)
  have hB0 : 0 ≤ sortedEigenvalues hB ⟨0, hk0⟩ := by
    rw [← rayleighQuotient_sortedEigenvectorBasis hB ⟨0, hk0⟩,
      rayleighQuotient_eq_re_inner_right_div B]
    exact div_nonneg (hB_psd _) (sq_nonneg _)
  have hidx : (⟨k.val + 0, by simp⟩ : Fin (Module.finrank 𝕜 E)) = k := by
    ext; simp
  rw [hidx] at hlow
  linarith

/-- **Weyl's Two-Sided Eigenvalue Perturbation Bounds** (Horn–Johnson Corollary 4.3.15):
for every `k : Fin n`, `λ_k(A) + λ_0(B) ≤ λ_k(A + B) ≤ λ_k(A) + λ_{n - 1}(B)`. -/
theorem weyl_perturbation_bounds {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    sortedEigenvalues hA k +
          sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩ ≤
        sortedEigenvalues (hA.add hB) k ∧
      sortedEigenvalues (hA.add hB) k ≤
        sortedEigenvalues hA k +
          sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩ := by
  have hn : 0 < Module.finrank 𝕜 E := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  constructor
  · have h := weyl_lower hA hB (i := k) (j := ⟨0, hn⟩) (by simp)
    rwa [show (⟨k.val + 0, by simp⟩ : Fin (Module.finrank 𝕜 E)) = k from Fin.ext (by simp)] at h
  · have h := weyl_upper hA hB (i := k) (j := ⟨Module.finrank 𝕜 E - 1, by omega⟩) (by simp)
    rwa [show (⟨k.val + (Module.finrank 𝕜 E - 1) - (Module.finrank 𝕜 E - 1), by
      have := k.isLt; omega⟩ : Fin (Module.finrank 𝕜 E)) = k from Fin.ext (by simp)] at h

/-- **Weyl's Spectral-Radius Perturbation Bound**:
`|λ_k(A + B) - λ_k(A)| ≤ max |λ_0(B)| |λ_{n - 1}(B)|`. -/
theorem weyl_perturbation_spectral_radius {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric)
    (hB : B.IsSymmetric) (k : Fin (Module.finrank 𝕜 E)) :
    |sortedEigenvalues (hA.add hB) k - sortedEigenvalues hA k| ≤
      max |sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩|
        |sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩| := by
  obtain ⟨hlo, hhi⟩ := weyl_perturbation_bounds hA hB k
  rw [abs_le]
  constructor
  · have h1 : -|sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩| ≤
        sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩ :=
      neg_abs_le _
    have h2 : |sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩| ≤
        max |sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩|
          |sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩| :=
      le_max_left _ _
    linarith
  · have h1 : sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩ ≤
        |sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩| :=
      le_abs_self _
    have h2 : |sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩| ≤
        max |sortedEigenvalues hB ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt⟩|
          |sortedEigenvalues hB ⟨Module.finrank 𝕜 E - 1, by have := k.isLt; omega⟩| :=
      le_max_right _ _
    linarith

/-- **Weyl's Operator-Norm Stability Bound** (Horn–Johnson Theorem 4.3.1 / Corollary 4.3.15):
`|λ_k(A + B) - λ_k(A)| ≤ ‖B.toContinuousLinearMap‖`. -/
theorem weyl_perturbation_opNorm {A B : E →ₗ[𝕜] E} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (k : Fin (Module.finrank 𝕜 E)) :
    |sortedEigenvalues (hA.add hB) k - sortedEigenvalues hA k| ≤ ‖B.toContinuousLinearMap‖ := by
  refine le_trans (weyl_perturbation_spectral_radius hA hB k) ?_
  exact max_le (abs_sortedEigenvalues_le_opNorm hB _) (abs_sortedEigenvalues_le_opNorm hB _)

end Weyl

section MatrixWeyl

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Weyl's Lower Eigenvalue Inequality for Hermitian Matrices** (Horn–Johnson Theorem 4.3.1). -/
theorem matrix_weyl_lower {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : i.val + j.val < Fintype.card n) :
    matrixSortedEigenvalues hA i + matrixSortedEigenvalues hB j ≤
      matrixSortedEigenvalues (hA.add hB) ⟨i.val + j.val, hij⟩ := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hlow := weyl_lower hsymA hsymB
    (i := i.cast finrank_euclideanSpace.symm)
    (j := j.cast finrank_euclideanSpace.symm)
    (by simpa [finrank_euclideanSpace] using hij)
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA,
    matrixSortedEigenvalues_eq_sortedEigenvalues hB,
    matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
  have heq :
      sortedEigenvalues (hsymA.add hsymB)
          ⟨i.val + j.val, by simpa [finrank_euclideanSpace] using hij⟩ =
        sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))
          (Fin.cast finrank_euclideanSpace.symm ⟨i.val + j.val, hij⟩) := by
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [map_add]
  exact hlow.trans_eq heq

/-- **Weyl's Upper Eigenvalue Inequality for Hermitian Matrices** (Horn–Johnson Theorem 4.3.1). -/
theorem matrix_weyl_upper {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {i j : Fin (Fintype.card n)} (hij : Fintype.card n - 1 ≤ i.val + j.val) :
    matrixSortedEigenvalues (hA.add hB)
        ⟨i.val + j.val - (Fintype.card n - 1), by
          have := i.isLt
          have := j.isLt
          omega⟩ ≤
      matrixSortedEigenvalues hA i + matrixSortedEigenvalues hB j := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hup := weyl_upper hsymA hsymB
    (i := i.cast finrank_euclideanSpace.symm)
    (j := j.cast finrank_euclideanSpace.symm)
    (by simpa [finrank_euclideanSpace] using hij)
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues hA,
    matrixSortedEigenvalues_eq_sortedEigenvalues hB,
    matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB)]
  have heq :
      sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))
          (Fin.cast finrank_euclideanSpace.symm
            ⟨i.val + j.val - (Fintype.card n - 1), by have := i.isLt; have := j.isLt; omega⟩) =
        sortedEigenvalues (hsymA.add hsymB)
          ⟨i.val + j.val - (Module.finrank 𝕜 (EuclideanSpace 𝕜 n) - 1), by
            have := i.isLt; have := j.isLt; simp [finrank_euclideanSpace]; omega⟩ := by
    have hc :
        sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))
            (Fin.cast finrank_euclideanSpace.symm
              ⟨i.val + j.val - (Fintype.card n - 1), by have := i.isLt; have := j.isLt; omega⟩) =
          sortedEigenvalues (hsymA.add hsymB)
            (Fin.cast finrank_euclideanSpace.symm
              ⟨i.val + j.val - (Fintype.card n - 1), by have := i.isLt; have := j.isLt; omega⟩) := by
      refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
      rw [map_add]
    rw [hc]
    congr 1
    ext
    simp [finrank_euclideanSpace]
  exact heq.trans_le hup

/-- **Weyl's Monotonicity Theorem for Hermitian Matrices**: if `B.PosSemidef`, then
`λ_k(A) ≤ λ_k(A + B)` for every `k`. -/
theorem matrix_weyl_monotone {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (k : Fin (Fintype.card n)) :
    matrixSortedEigenvalues hA k ≤ matrixSortedEigenvalues (hA.add hB.isHermitian) k := by
  have hk0 : 0 < Fintype.card n := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hlow := matrix_weyl_lower hA hB.isHermitian (i := k) (j := ⟨0, hk0⟩) (by simp)
  have hB0 : 0 ≤ matrixSortedEigenvalues hB.isHermitian ⟨0, hk0⟩ := by
    rw [matrixSortedEigenvalues_eq_eigenvalues₀_rev]
    have heig := hB.eigenvalues_nonneg
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have h0 := heig (e (⟨0, hk0⟩ : Fin (Fintype.card n)).rev)
    simpa [Matrix.IsHermitian.eigenvalues, e] using h0
  have hidx : (⟨k.val + 0, by simp⟩ : Fin (Fintype.card n)) = k := by
    ext; simp
  rw [hidx] at hlow
  linarith

/-- **Weyl's Operator-Norm Perturbation Bound for Hermitian Matrices**:
`|λ_k(A + B) - λ_k(A)| ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem matrix_weyl_perturbation_opNorm {A B : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    |matrixSortedEigenvalues (hA.add hB) k - matrixSortedEigenvalues hA k| ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  have hsymA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hsymB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hbound := weyl_perturbation_opNorm hsymA hsymB (k.cast finrank_euclideanSpace.symm)
  rw [matrixSortedEigenvalues_eq_sortedEigenvalues (hA.add hB),
    matrixSortedEigenvalues_eq_sortedEigenvalues hA]
  have heq :
      sortedEigenvalues (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hA.add hB))
          (k.cast finrank_euclideanSpace.symm) =
        sortedEigenvalues (hsymA.add hsymB) (k.cast finrank_euclideanSpace.symm) := by
    refine sortedEigenvalues_eq_of_charpoly_eq _ _ rfl ?_ _
    rw [map_add]
  rwa [heq]

end MatrixWeyl

end TruthMines.Core.LinearAlgebra.HermitianVariational

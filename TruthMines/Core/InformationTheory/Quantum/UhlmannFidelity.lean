module

public import Mathlib.Analysis.MeanInequalities
public import TruthMines.Core.InformationTheory.Quantum.TraceDistance

/-!
# Polar Decomposition, Uhlmann's Purification Theorem, and Fidelity Data Processing

Shared formalization of Uhlmann fidelity, Uhlmann's purification theorem, and CPTP monotonicity of
fidelity under the `quantum-many-body-info` Core track:
- Spectral characterization `cfc_sqrt_eq_spectral` of Mathlib's `CFC.sqrt` on positive-semidefinite
  matrices and unitary polar decomposition `exists_unitary_polar_right` (`M = CFC.sqrt (M * Mᴴ) * W₀`
  with `W₀ ∈ Matrix.unitaryGroup`);
- Root fidelity `rootFidelity ρ σ = Tr √(√ρ σ √ρ)` and squared Uhlmann fidelity
  `uhlmannFidelity ρ σ = F(ρ, σ)²`;
- **Uhlmann's Purification Theorem (Uhlmann 1976)**: for every finite environment `ε` and all
  purification amplitudes `A, B : Matrix ι ε ℂ` (`A * Aᴴ = ρ`, `B * Bᴴ = σ`),
  `‖(Aᴴ * B).trace‖ ≤ rootFidelity ρ σ` (and `‖(Aᴴ * B).trace‖² ≤ uhlmannFidelity ρ σ`), with exact
  attainment on `ε = ι`;
- Symmetry `rootFidelity_symm`, `uhlmannFidelity_symm`, `[0, 1]` bounds, and faithfulness
  `rootFidelity ρ ρ = 1`;
- **Quantum Data-Processing Monotonicity of Uhlmann Fidelity**: every CPTP `QuantumChannel` satisfies
  `rootFidelity ρ σ ≤ rootFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ)` and
  `uhlmannFidelity ρ σ ≤ uhlmannFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ)`;
- **Fuchs–van de Graaf Upper Inequality (Fuchs & van de Graaf 1999)**:
  `traceDistance ρ σ ^ 2 + uhlmannFidelity ρ σ ≤ 1` and
  `traceDistance ρ σ ≤ Real.sqrt (1 - uhlmannFidelity ρ σ)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.Core.InformationTheory.Quantum

open TruthMines.Core.LinearAlgebra

/-! ## Positive-semidefinite square root and unitary polar decomposition -/

section PolarDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral decomposition of Mathlib's `CFC.sqrt A` for a positive-semidefinite matrix `A`. -/
theorem cfc_sqrt_eq_spectral {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
        (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A, hA.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hstar : (star hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) =
      (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := rfl
  rw [hstar]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [max_eq_left (hA.eigenvalues_nonneg i)]
  · simp [Matrix.diagonal, hij]

private theorem cfc_sqrt_isHermitian (A : Matrix ι ι ℂ) :
    (CFC.sqrt A).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian

private theorem cfc_sqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    CFC.sqrt A * CFC.sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

theorem trace_cfc_sqrt {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (CFC.sqrt A).trace =
      ∑ i : ι, ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.isHermitian.eigenvectorUnitary.2
  rw [cfc_sqrt_eq_spectral hA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, one_mul,
    Matrix.trace_diagonal]

theorem re_trace_cfc_sqrt_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ ((CFC.sqrt A).trace).re := by
  rw [trace_cfc_sqrt hA, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simp

theorem im_trace_cfc_sqrt_eq_zero {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    ((CFC.sqrt A).trace).im = 0 := by
  rw [trace_cfc_sqrt hA, Complex.im_sum]
  exact Finset.sum_eq_zero fun i _ => by simp

/-- **Right Polar Decomposition of a Complex Square Matrix**:
Every `M : Matrix ι ι ℂ` factors as `M = √(M Mᴴ) * W₀` for some unitary `W₀ ∈ Matrix.unitaryGroup ι ℂ`. -/
theorem exists_unitary_polar_right (M : Matrix ι ι ℂ) :
    ∃ W₀ : Matrix ι ι ℂ,
      W₀ ∈ Matrix.unitaryGroup ι ℂ ∧
      M = CFC.sqrt (M * Mᴴ) * W₀ := by
  let hP := Matrix.posSemidef_self_mul_conjTranspose M
  let U : Matrix ι ι ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hP.isHermitian.eigenvectorUnitary.2
  have hUU_left : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hUU_right : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  let lam : ι → ℝ := hP.isHermitian.eigenvalues
  let N : Matrix ι ι ℂ := Uᴴ * M
  have hNN : N * Nᴴ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) := by
    have hspec := hP.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
    rw [hstarU] at hspec
    calc N * Nᴴ = Uᴴ * (M * Mᴴ) * U := by
          simp [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) * Uᴴ) * U := by rw [← hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) := by rw [hUU_left, one_mul, mul_one]
  let toE : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι :=
    (EuclideanSpace.equiv ι ℂ).symm.toLinearEquiv
  let s : Set ι := {i | 0 < lam i}
  let v : ι → EuclideanSpace ℂ ι := fun i =>
    toE (fun j => (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * star (N i j))
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro x y
    have hx_pos : 0 < lam x.1 := x.2
    have hy_pos : 0 < lam y.1 := y.2
    have hv_apply : ∀ (i j : ι),
        (v i).ofLp j = (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * star (N i j) :=
      fun _ _ => rfl
    have hinner :
        inner ℂ (s.domRestrict v x) (s.domRestrict v y) =
          (((Real.sqrt (lam x.1))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt (lam y.1))⁻¹ : ℝ) : ℂ) * (N * Nᴴ) x.1 y.1 := by
      rw [PiLp.inner_apply]
      simp only [Set.domRestrict_apply, RCLike.inner_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hv_apply, Complex.star_def, map_mul,
        Complex.conj_ofReal, Complex.conj_conj]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hinner, hNN]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, Matrix.diagonal_apply_eq]
      change (((Real.sqrt (lam x.1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam x.1))⁻¹ : ℝ) : ℂ) *
          ((lam x.1 : ℝ) : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hsq : (Real.sqrt (lam x.1))⁻¹ * (Real.sqrt (lam x.1))⁻¹ * lam x.1 = 1 := by
        have hne : Real.sqrt (lam x.1) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
        calc (Real.sqrt (lam x.1))⁻¹ * (Real.sqrt (lam x.1))⁻¹ * lam x.1
            = (Real.sqrt (lam x.1))⁻¹ * (Real.sqrt (lam x.1))⁻¹ *
                (Real.sqrt (lam x.1) * Real.sqrt (lam x.1)) := by
                rw [Real.mul_self_sqrt hx_pos.le]
          _ = 1 := by field_simp [hne]
      rw [hsq, Complex.ofReal_one]
    · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rw [ite_eq_right hxy, Matrix.diagonal_apply_ne _ hne, mul_zero]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let Q : Matrix ι ι ℂ := Matrix.of fun j i => (b i) j
  have hQ_left : Qᴴ * Q = 1 := by
    ext i₁ i₂
    have ho : inner ℂ (b i₁) (b i₂) = if i₁ = i₂ then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp b.orthonormal i₁ i₂
    rw [PiLp.inner_apply] at ho
    rw [Matrix.one_apply, ← ho]
    simp only [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      RCLike.inner_apply, Complex.star_def]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hQ_mem : Q ∈ Matrix.unitaryGroup ι ℂ := (Matrix.mem_unitaryGroup_iff').mpr hQ_left
  have hQH_mem : Qᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    have hQr : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hQ_mem
    rw [Matrix.mem_unitaryGroup_iff']
    change (Qᴴ)ᴴ * Qᴴ = 1
    rwa [Matrix.conjTranspose_conjTranspose]
  have hN_eq :
      N = Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * Qᴴ := by
    ext i j
    rw [Matrix.diagonal_mul]
    rcases eq_or_lt_of_le (hP.eigenvalues_nonneg i) with hzero | hpos
    · have hlam0 : lam i = 0 := hzero.symm
      have hrow : ∑ k : ι, ‖N i k‖ ^ 2 = 0 := by
        have hdiag_i := congrFun (congrFun hNN i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          Function.comp_apply] at hdiag_i
        have hsum_c : (∑ k : ι, ((‖N i k‖ ^ 2 : ℝ) : ℂ)) = ((lam i : ℝ) : ℂ) := by
          convert hdiag_i using 1
          exact Finset.sum_congr rfl fun k _ => (complex_mul_star_eq_norm_sq (N i k)).symm
        rw [hlam0, Complex.ofReal_zero, ← Complex.ofReal_sum] at hsum_c
        exact Complex.ofReal_injective hsum_c
      have hNik : ‖N i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrow j (Finset.mem_univ j)
      have hN0 : N i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hNik)
      rw [hN0, hlam0, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    · have hbi : b i = v i := hb i hpos
      have hQji : Qᴴ i j = star ((v i) j) := by
        change star ((b i) j) = star ((v i) j)
        rw [hbi]
      rw [hQji]
      change N i j = ((Real.sqrt (lam i) : ℝ) : ℂ) *
        star ((((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * star (N i j))
      rw [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one,
        one_mul]
  let W₀ : Matrix ι ι ℂ := U * Qᴴ
  refine ⟨W₀, Submonoid.mul_mem _ hU_mem hQH_mem, ?_⟩
  rw [cfc_sqrt_eq_spectral hP]
  calc M = (U * Uᴴ) * M := by rw [hUU_right, one_mul]
    _ = U * N := by simp only [N, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * Qᴴ) := by rw [hN_eq]
    _ = U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * (Uᴴ * U) * Qᴴ := by
        rw [hUU_left, mul_one]; simp only [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * Uᴴ * W₀ := by
        simp only [W₀, Matrix.mul_assoc]

/-- Rectangular sub-isometry factorization: if `A : Matrix ι ε ℂ` satisfies `A * Aᴴ = ρ`, then
`A = √ρ * V` for some `V : Matrix ι ε ℂ` whose rows after any unitary rotation `W ∈ U(ι)` have
Euclidean norm at most `1`. -/
theorem exists_subisometry_factor_of_mul_conjTranspose {ε : Type*} [Fintype ε]
    (A : Matrix ι ε ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hAA : A * Aᴴ = ρ) :
    ∃ V : Matrix ι ε ℂ,
      A = CFC.sqrt ρ * V ∧
      ∀ {W : Matrix ι ι ℂ}, W ∈ Matrix.unitaryGroup ι ℂ →
        ∀ i : ι, ∑ e : ε, ‖(W * V) i e‖ ^ 2 ≤ 1 := by
  let U : Matrix ι ι ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hρ.isHermitian.eigenvectorUnitary.2
  have hUU_left : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU_mem
  have hUU_right : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU_mem
  let lam : ι → ℝ := hρ.isHermitian.eigenvalues
  let N : Matrix ι ε ℂ := Uᴴ * A
  have hNN : N * Nᴴ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) := by
    have hspec := hρ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hstarU : (star hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) = Uᴴ := rfl
    rw [hstarU] at hspec
    calc N * Nᴴ = Uᴴ * (A * Aᴴ) * U := by
          simp [N, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) * Uᴴ) * U := by
          rw [hAA, ← hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ lam) := by rw [hUU_left, one_mul, mul_one]
  let R : Matrix ι ε ℂ := Matrix.of fun i e =>
    if 0 < lam i then (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * N i e else 0
  have hDR : Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * R = N := by
    ext i e
    rw [Matrix.diagonal_mul]
    simp only [R, Matrix.of_apply]
    by_cases hpos : 0 < lam i
    · simp only [hpos, ↓reduceIte, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_mul]
    · simp only [hpos, ↓reduceIte, mul_zero]
      have hzero : lam i = 0 := le_antisymm (not_lt.mp hpos) (hρ.eigenvalues_nonneg i)
      have hrow : ∑ f : ε, ‖N i f‖ ^ 2 = 0 := by
        have hdiag_i := congrFun (congrFun hNN i) i
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          Function.comp_apply] at hdiag_i
        have hsum_c : (∑ f : ε, ((‖N i f‖ ^ 2 : ℝ) : ℂ)) = ((lam i : ℝ) : ℂ) := by
          convert hdiag_i using 1
          exact Finset.sum_congr rfl fun f _ => (complex_mul_star_eq_norm_sq (N i f)).symm
        rw [hzero, Complex.ofReal_zero, ← Complex.ofReal_sum] at hsum_c
        exact Complex.ofReal_injective hsum_c
      have hNif : ‖N i e‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hrow e (Finset.mem_univ e)
      exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hNif)).symm
  have hRR : R * Rᴴ = Matrix.diagonal (fun i => if 0 < lam i then (1 : ℂ) else 0) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, Matrix.of_apply]
    by_cases hi : 0 < lam i <;> by_cases hj : 0 < lam j
    · simp only [hi, hj, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
      have hpull :
          (∑ e : ε,
            (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * N i e *
              ((((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (N j e))) =
          (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam j))⁻¹ : ℝ) : ℂ) *
            (N * Nᴴ) i j := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hpull, hNN]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, hi, ↓reduceIte]
        change (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ) *
            ((lam i : ℝ) : ℂ) = 1
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have hne : Real.sqrt (lam i) ≠ 0 := (Real.sqrt_pos.mpr hi).ne'
        have hsq : (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ * lam i = 1 := by
          calc (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ * lam i
              = (Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹ *
                  (Real.sqrt (lam i) * Real.sqrt (lam i)) := by
                  rw [Real.mul_self_sqrt hi.le]
            _ = 1 := by field_simp [hne]
        rw [hsq, Complex.ofReal_one]
      · simp [Matrix.diagonal, hij]
    · have hne : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, Matrix.diagonal, hne]
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, Matrix.diagonal, hne]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, Matrix.diagonal, hij]
  let V : Matrix ι ε ℂ := U * R
  refine ⟨V, ?_, ?_⟩
  · rw [cfc_sqrt_eq_spectral hρ]
    calc A = (U * Uᴴ) * A := by rw [hUU_right, Matrix.one_mul]
      _ = U * N := by simp only [N, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * R) := by rw [← hDR]
      _ = U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * (Uᴴ * U) * R := by
          rw [hUU_left, mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)) * Uᴴ * V := by
          simp only [V, Matrix.mul_assoc]
  · intro W hW i
    let Z : Matrix ι ι ℂ := W * U
    have hZ : Z ∈ Matrix.unitaryGroup ι ℂ := Submonoid.mul_mem _ hW hU_mem
    have hWV : W * V = Z * R := by simp [Z, V, Matrix.mul_assoc]
    rw [hWV]
    have hdiag_i : ((Z * R * (Z * R)ᴴ) i i).re = ∑ e : ε, ‖(Z * R) i e‖ ^ 2 := by
      have h1 : (Z * R * (Z * R)ᴴ) i i = ∑ e : ε, ((‖(Z * R) i e‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun e _ => complex_mul_star_eq_norm_sq _
      rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [← hdiag_i]
    have hexpand :
        Z * R * (Z * R)ᴴ =
          Z * Matrix.diagonal (fun k => if 0 < lam k then (1 : ℂ) else 0) * Zᴴ := by
      calc Z * R * (Z * R)ᴴ = Z * (R * Rᴴ) * Zᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Z * Matrix.diagonal (fun k => if 0 < lam k then (1 : ℂ) else 0) * Zᴴ := by rw [hRR]
    rw [hexpand]
    have hval :
        ((Z * Matrix.diagonal (fun k => if 0 < lam k then (1 : ℂ) else 0) * Zᴴ) i i).re =
          ∑ k : ι, (if 0 < lam k then (1 : ℝ) else 0) * ‖Z i k‖ ^ 2 := by
      have h2 :
          (Z * Matrix.diagonal (fun k => if 0 < lam k then (1 : ℂ) else 0) * Zᴴ) i i =
            ∑ k : ι, (if 0 < lam k then (1 : ℂ) else 0) * ((‖Z i k‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · rw [Matrix.diagonal_apply_eq]
          calc Z i k * (if 0 < lam k then (1 : ℂ) else 0) * star (Z i k)
              = (if 0 < lam k then (1 : ℂ) else 0) * (Z i k * star (Z i k)) := by ring
            _ = (if 0 < lam k then (1 : ℂ) else 0) * ((‖Z i k‖ ^ 2 : ℝ) : ℂ) := by
                rw [complex_mul_star_eq_norm_sq]
        · intro k' _ hk'; simp [Matrix.diagonal, hk']
        · intro h; exact (h (Finset.mem_univ k)).elim
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : 0 < lam k
      · rw [ite_eq_left hk, one_mul, Complex.ofReal_re, ite_eq_left hk, one_mul]
      · rw [ite_eq_right hk, zero_mul, Complex.zero_re, ite_eq_right hk, zero_mul]
    rw [hval]
    calc ∑ k : ι, (if 0 < lam k then (1 : ℝ) else 0) * ‖Z i k‖ ^ 2
        ≤ ∑ k : ι, 1 * ‖Z i k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          by_cases hk : 0 < lam k <;> norm_num [hk]
      _ = ∑ k : ι, ‖Z i k‖ ^ 2 := by simp
      _ = 1 := unitary_row_normSq_sum hZ i

end PolarDecomposition

/-! ## Uhlmann's purification theorem and CPTP data-processing monotonicity -/

section UhlmannTheoremAndMonotonicity

/-- Unit-ball inner-product bound: if `∑ ‖x_e‖² ≤ 1` and `∑ ‖y_e‖² ≤ 1`, then
`‖∑ x_e * star y_e‖ ≤ 1`. -/
theorem norm_sum_mul_star_le_one {ε : Type*} [Fintype ε]
    {x y : ε → ℂ} (hx : ∑ e : ε, ‖x e‖ ^ 2 ≤ 1) (hy : ∑ e : ε, ‖y e‖ ^ 2 ≤ 1) :
    ‖∑ e : ε, x e * star (y e)‖ ≤ 1 := by
  have h1 : ‖∑ e : ε, x e * star (y e)‖ ≤ ∑ e : ε, ‖x e‖ * ‖y e‖ := by
    calc ‖∑ e : ε, x e * star (y e)‖
        ≤ ∑ e : ε, ‖x e * star (y e)‖ := norm_sum_le Finset.univ _
      _ = ∑ e : ε, ‖x e‖ * ‖y e‖ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [norm_mul, norm_star]
  have h2 : 2 * (∑ e : ε, ‖x e‖ * ‖y e‖) ≤ (∑ e : ε, ‖x e‖ ^ 2) + ∑ e : ε, ‖y e‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    nlinarith [sq_nonneg (‖x e‖ - ‖y e‖)]
  linarith

/-- Root Uhlmann fidelity `F(ρ, σ) = Tr √(√ρ σ √ρ)` between two quantum states `ρ, σ`,
defined directly via Mathlib's `CFC.sqrt`. -/
noncomputable def rootFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) : ℝ :=
  ((CFC.sqrt (CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat)).trace).re

/-- Squared Uhlmann fidelity `ℱ(ρ, σ) = F(ρ, σ)² = (Tr √(√ρ σ √ρ))²`. -/
noncomputable def uhlmannFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) : ℝ :=
  (rootFidelity ρ σ) ^ 2

theorem fidelitySandwich_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    (CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat).PosSemidef := by
  have h := σ.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt ρ.mat)
  rwa [(cfc_sqrt_isHermitian ρ.mat).eq] at h

theorem trace_cfc_sqrt_fidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    (CFC.sqrt (CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat)).trace =
      ((rootFidelity ρ σ : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]; rfl
  · rw [im_trace_cfc_sqrt_eq_zero (fidelitySandwich_posSemidef ρ σ), Complex.ofReal_im]

theorem rootFidelity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    0 ≤ rootFidelity ρ σ :=
  re_trace_cfc_sqrt_nonneg (fidelitySandwich_posSemidef ρ σ)

theorem uhlmannFidelity_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    0 ≤ uhlmannFidelity ρ σ :=
  sq_nonneg _

theorem norm_ofReal_rootFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    ‖((rootFidelity ρ σ : ℝ) : ℂ)‖ = rootFidelity ρ σ := by
  simp [abs_of_nonneg (rootFidelity_nonneg ρ σ)]

private theorem mul_cfc_sqrt_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    (CFC.sqrt ρ.mat * CFC.sqrt σ.mat) * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)ᴴ =
      CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat := by
  calc (CFC.sqrt ρ.mat * CFC.sqrt σ.mat) * (CFC.sqrt ρ.mat * CFC.sqrt σ.mat)ᴴ
      = CFC.sqrt ρ.mat * (CFC.sqrt σ.mat * (CFC.sqrt σ.mat)ᴴ) * (CFC.sqrt ρ.mat)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = CFC.sqrt ρ.mat * (CFC.sqrt σ.mat * CFC.sqrt σ.mat) * CFC.sqrt ρ.mat := by
        rw [(cfc_sqrt_isHermitian σ.mat).eq, (cfc_sqrt_isHermitian ρ.mat).eq]
    _ = CFC.sqrt ρ.mat * σ.mat * CFC.sqrt ρ.mat := by
        rw [cfc_sqrt_mul_self σ.posSemidef]

/-- **Uhlmann's Purification Theorem — Upper Bound (Uhlmann 1976)**:
For every finite environment `ε` and any matrix purifications `A, B : Matrix ι ε ℂ` satisfying
`A * Aᴴ = ρ.mat` and `B * Bᴴ = σ.mat`, the purification overlap satisfies
`‖(Aᴴ * B).trace‖ ≤ rootFidelity ρ σ`. -/
theorem norm_trace_purification_le_rootFidelity {ι ε : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ε]
    (ρ σ : DensityMatrix ι) (A B : Matrix ι ε ℂ)
    (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat) :
    ‖(Aᴴ * B).trace‖ ≤ rootFidelity ρ σ := by
  let Rρ : Matrix ι ι ℂ := CFC.sqrt ρ.mat
  let Rσ : Matrix ι ι ℂ := CFC.sqrt σ.mat
  obtain ⟨VA, hAVA, hVA_norm⟩ :=
    exists_subisometry_factor_of_mul_conjTranspose A ρ.posSemidef hA
  obtain ⟨VB, hBVB, hVB_norm⟩ :=
    exists_subisometry_factor_of_mul_conjTranspose B σ.posSemidef hB
  let M : Matrix ι ι ℂ := Rρ * Rσ
  obtain ⟨W₀, hW₀_mem, hMW₀⟩ := exists_unitary_polar_right M
  let hP := Matrix.posSemidef_self_mul_conjTranspose M
  have hMM : M * Mᴴ = Rρ * σ.mat * Rρ := mul_cfc_sqrt_mul_conjTranspose ρ σ
  let U : Matrix ι ι ℂ := (hP.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hP.isHermitian.eigenvectorUnitary.2
  have hUH_mem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Uᴴ)ᴴ * Uᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff).mp hU_mem
  let lam : ι → ℝ := hP.isHermitian.eigenvalues
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (lam i) : ℝ) : ℂ))
  let X : Matrix ι ε ℂ := Uᴴ * VA
  let Y : Matrix ι ε ℂ := (Uᴴ * W₀) * VB
  have hMW₀' : M = U * D * Uᴴ * W₀ := by
    rw [cfc_sqrt_eq_spectral hP] at hMW₀
    exact hMW₀
  have hAB_trace :
      (Aᴴ * B).trace = ∑ i : ι, ((Real.sqrt (lam i) : ℝ) : ℂ) * (Y * Xᴴ) i i := by
    have hAB : Aᴴ * B = Xᴴ * (D * Y) := by
      rw [hAVA, hBVB]
      change (Rρ * VA)ᴴ * (Rσ * VB) = (Uᴴ * VA)ᴴ * (D * ((Uᴴ * W₀) * VB))
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        (cfc_sqrt_isHermitian ρ.mat).eq]
      calc VAᴴ * Rρ * (Rσ * VB)
          = VAᴴ * M * VB := by simp only [M, Matrix.mul_assoc]
        _ = VAᴴ * (U * D * Uᴴ * W₀) * VB := by rw [hMW₀']
        _ = VAᴴ * U * (D * (Uᴴ * W₀ * VB)) := by simp only [Matrix.mul_assoc]
    rw [hAB, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag_apply, D, Matrix.diagonal_mul]
  have hRowX : ∀ i : ι, ∑ e : ε, ‖X i e‖ ^ 2 ≤ 1 := hVA_norm hUH_mem
  have hRowY : ∀ i : ι, ∑ e : ε, ‖Y i e‖ ^ 2 ≤ 1 :=
    hVB_norm (Submonoid.mul_mem _ hUH_mem hW₀_mem)
  have hDiag_le : ∀ i : ι, ‖(Y * Xᴴ) i i‖ ≤ 1 := by
    intro i
    change ‖∑ e : ε, Y i e * star (X i e)‖ ≤ 1
    exact norm_sum_mul_star_le_one (hRowY i) (hRowX i)
  have hRoot : rootFidelity ρ σ = ∑ i : ι, Real.sqrt (lam i) := by
    unfold rootFidelity
    change ((CFC.sqrt (Rρ * σ.mat * Rρ)).trace).re = _
    rw [← hMM, trace_cfc_sqrt hP, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  rw [hAB_trace, hRoot]
  calc ‖∑ i : ι, ((Real.sqrt (lam i) : ℝ) : ℂ) * (Y * Xᴴ) i i‖
      ≤ ∑ i : ι, ‖((Real.sqrt (lam i) : ℝ) : ℂ) * (Y * Xᴴ) i i‖ := norm_sum_le Finset.univ _
    _ = ∑ i : ι, Real.sqrt (lam i) * ‖(Y * Xᴴ) i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul]
        simp [abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ ∑ i : ι, Real.sqrt (lam i) * 1 := by
        refine Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hDiag_le i) (Real.sqrt_nonneg _)
    _ = ∑ i : ι, Real.sqrt (lam i) := by simp

theorem norm_sq_trace_purification_le_uhlmannFidelity {ι ε : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ε]
    (ρ σ : DensityMatrix ι) (A B : Matrix ι ε ℂ)
    (hA : A * Aᴴ = ρ.mat) (hB : B * Bᴴ = σ.mat) :
    ‖(Aᴴ * B).trace‖ ^ 2 ≤ uhlmannFidelity ρ σ := by
  unfold uhlmannFidelity
  have h := norm_trace_purification_le_rootFidelity ρ σ A B hA hB
  nlinarith [norm_nonneg (Aᴴ * B).trace]

/-- **Uhlmann's Purification Theorem — Attainment (Uhlmann 1976)**:
There exist square purification amplitudes `A₀, B₀ : Matrix ι ι ℂ` with `A₀ * A₀ᴴ = ρ.mat`,
`B₀ * B₀ᴴ = σ.mat`, and `(A₀ᴴ * B₀).trace = (rootFidelity ρ σ : ℂ)`. -/
theorem exists_purification_eq_rootFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    ∃ A₀ B₀ : Matrix ι ι ℂ,
      A₀ * A₀ᴴ = ρ.mat ∧
      B₀ * B₀ᴴ = σ.mat ∧
      (A₀ᴴ * B₀).trace = ((rootFidelity ρ σ : ℝ) : ℂ) := by
  let Rρ : Matrix ι ι ℂ := CFC.sqrt ρ.mat
  let Rσ : Matrix ι ι ℂ := CFC.sqrt σ.mat
  let M : Matrix ι ι ℂ := Rρ * Rσ
  obtain ⟨W₀, hW₀_mem, hMW₀⟩ := exists_unitary_polar_right M
  have hW₀_left : W₀ᴴ * W₀ = 1 := (Matrix.mem_unitaryGroup_iff').mp hW₀_mem
  have hW₀_right : W₀ * W₀ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW₀_mem
  let A₀ : Matrix ι ι ℂ := Rρ
  let B₀ : Matrix ι ι ℂ := Rσ * W₀ᴴ
  refine ⟨A₀, B₀, ?_, ?_, ?_⟩
  · change Rρ * Rρᴴ = ρ.mat
    rw [(cfc_sqrt_isHermitian ρ.mat).eq, cfc_sqrt_mul_self ρ.posSemidef]
  · change (Rσ * W₀ᴴ) * (Rσ * W₀ᴴ)ᴴ = σ.mat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Rσ * W₀ᴴ * (W₀ * Rσᴴ) = Rσ * (W₀ᴴ * W₀) * Rσᴴ := by simp only [Matrix.mul_assoc]
      _ = Rσ * Rσ := by
          rw [hW₀_left, mul_one, (cfc_sqrt_isHermitian σ.mat).eq]
      _ = σ.mat := cfc_sqrt_mul_self σ.posSemidef
  · have hMM : M * Mᴴ = Rρ * σ.mat * Rρ := mul_cfc_sqrt_mul_conjTranspose ρ σ
    have hLHS : A₀ᴴ * B₀ = M * W₀ᴴ := by
      change Rρᴴ * (Rσ * W₀ᴴ) = (Rρ * Rσ) * W₀ᴴ
      rw [(cfc_sqrt_isHermitian ρ.mat).eq, Matrix.mul_assoc]
    have hProd : A₀ᴴ * B₀ = CFC.sqrt (Rρ * σ.mat * Rρ) := by
      rw [hLHS, hMW₀, Matrix.mul_assoc, hW₀_right, mul_one, hMM]
    rw [hProd]
    exact trace_cfc_sqrt_fidelity ρ σ

/-- Vector-state form of **Uhlmann's Purification Upper Bound**: for any pure bipartite unit
vectors `ψ, φ : ι × ε → ℂ` whose left marginals are `ρ` and `σ`,
`‖∑ p, star (ψ p) * φ p‖ ≤ rootFidelity ρ σ`. -/
theorem norm_inner_vector_purification_le_rootFidelity {ι ε : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ε]
    (ρ σ : DensityMatrix ι) {ψ φ : ι × ε → ℂ}
    (hψ : ∑ p : ι × ε, ‖ψ p‖ ^ 2 = 1) (hφ : ∑ p : ι × ε, ‖φ p‖ ^ 2 = 1)
    (hψ_marg : (DensityMatrix.pureVec hψ).marginalLeft = ρ)
    (hφ_marg : (DensityMatrix.pureVec hφ).marginalLeft = σ) :
    ‖∑ p : ι × ε, star (ψ p) * φ p‖ ≤ rootFidelity ρ σ := by
  let A : Matrix ι ε ℂ := Matrix.of fun i e => ψ (i, e)
  let B : Matrix ι ε ℂ := Matrix.of fun i e => φ (i, e)
  have hA : A * Aᴴ = ρ.mat := by
    rw [← hψ_marg]
    ext i₁ i₂
    simp [A, Matrix.mul_apply, DensityMatrix.marginalLeft, DensityMatrix.pureVec,
      partialTraceRight_apply, Matrix.vecMulVec_apply]
  have hB : B * Bᴴ = σ.mat := by
    rw [← hφ_marg]
    ext i₁ i₂
    simp [B, Matrix.mul_apply, DensityMatrix.marginalLeft, DensityMatrix.pureVec,
      partialTraceRight_apply, Matrix.vecMulVec_apply]
  have hTr : (Aᴴ * B).trace = ∑ p : ι × ε, star (ψ p) * φ p := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [A, B, Matrix.trace, Matrix.mul_apply]
  rw [← hTr]
  exact norm_trace_purification_le_rootFidelity ρ σ A B hA hB

/-- Vector-state form of **Uhlmann's Purification Attainment**: there exist pure bipartite unit
vectors `ψ₀, φ₀ : ι × ι → ℂ` purifying `ρ` and `σ` such that
`∑ p, star (ψ₀ p) * φ₀ p = (rootFidelity ρ σ : ℂ)`. -/
theorem exists_vector_purification_eq_rootFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    ∃ (ψ₀ φ₀ : ι × ι → ℂ)
      (hψ₀ : ∑ p : ι × ι, ‖ψ₀ p‖ ^ 2 = 1)
      (hφ₀ : ∑ p : ι × ι, ‖φ₀ p‖ ^ 2 = 1),
      (DensityMatrix.pureVec hψ₀).marginalLeft = ρ ∧
      (DensityMatrix.pureVec hφ₀).marginalLeft = σ ∧
      (∑ p : ι × ι, star (ψ₀ p) * φ₀ p) = ((rootFidelity ρ σ : ℝ) : ℂ) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hTr₀⟩ := exists_purification_eq_rootFidelity ρ σ
  let ψ₀ : ι × ι → ℂ := fun p => A₀ p.1 p.2
  let φ₀ : ι × ι → ℂ := fun p => B₀ p.1 p.2
  have hnorm_mat : ∀ (C : Matrix ι ι ℂ) (τ : DensityMatrix ι),
      C * Cᴴ = τ.mat → ∑ p : ι × ι, ‖C p.1 p.2‖ ^ 2 = 1 := by
    intro C τ hC
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one, Fintype.sum_prod_type]
    have h1 : (∑ i : ι, ∑ j : ι, ((‖C i j‖ ^ 2 : ℝ) : ℂ)) = (C * Cᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => (complex_mul_star_eq_norm_sq (C i j)).symm
    rw [h1, hC, τ.trace_one]
  have hψ₀ : ∑ p : ι × ι, ‖ψ₀ p‖ ^ 2 = 1 := hnorm_mat A₀ ρ hA₀
  have hφ₀ : ∑ p : ι × ι, ‖φ₀ p‖ ^ 2 = 1 := hnorm_mat B₀ σ hB₀
  refine ⟨ψ₀, φ₀, hψ₀, hφ₀, ?_, ?_, ?_⟩
  · ext i₁ i₂
    rw [← hA₀]
    simp [ψ₀, DensityMatrix.marginalLeft, DensityMatrix.pureVec,
      partialTraceRight_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  · ext i₁ i₂
    rw [← hB₀]
    simp [φ₀, DensityMatrix.marginalLeft, DensityMatrix.pureVec,
      partialTraceRight_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  · rw [← hTr₀, Fintype.sum_prod_type, Finset.sum_comm]
    simp [ψ₀, φ₀, Matrix.trace, Matrix.mul_apply]

theorem rootFidelity_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    rootFidelity ρ σ = rootFidelity σ ρ := by
  have h_le : ∀ τ₁ τ₂ : DensityMatrix ι, rootFidelity τ₁ τ₂ ≤ rootFidelity τ₂ τ₁ := by
    intro τ₁ τ₂
    obtain ⟨A₀, B₀, hA₀, hB₀, hTr₀⟩ := exists_purification_eq_rootFidelity τ₁ τ₂
    have hconj : (B₀ᴴ * A₀).trace = star (A₀ᴴ * B₀).trace := by
      have h1 : B₀ᴴ * A₀ = (A₀ᴴ * B₀)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [h1]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, star_sum]
    have hnorm : ‖(B₀ᴴ * A₀).trace‖ = rootFidelity τ₁ τ₂ := by
      rw [hconj, norm_star, hTr₀, norm_ofReal_rootFidelity]
    rw [← hnorm]
    exact norm_trace_purification_le_rootFidelity τ₂ τ₁ B₀ A₀ hB₀ hA₀
  exact le_antisymm (h_le ρ σ) (h_le σ ρ)

theorem uhlmannFidelity_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    uhlmannFidelity ρ σ = uhlmannFidelity σ ρ := by
  simp [uhlmannFidelity, rootFidelity_symm]

theorem rootFidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    rootFidelity ρ σ ≤ 1 := by
  obtain ⟨ψ₀, φ₀, hψ₀, hφ₀, _, _, hInner⟩ := exists_vector_purification_eq_rootFidelity ρ σ
  have hswap : (∑ p : ι × ι, star (ψ₀ p) * φ₀ p) = ∑ p : ι × ι, φ₀ p * star (ψ₀ p) :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hle : ‖∑ p : ι × ι, φ₀ p * star (ψ₀ p)‖ ≤ 1 :=
    norm_sum_mul_star_le_one hφ₀.le hψ₀.le
  rw [← hswap, hInner, norm_ofReal_rootFidelity] at hle
  exact hle

theorem uhlmannFidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    uhlmannFidelity ρ σ ≤ 1 := by
  unfold uhlmannFidelity
  nlinarith [rootFidelity_nonneg ρ σ, rootFidelity_le_one ρ σ]

@[simp]
theorem rootFidelity_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    rootFidelity ρ ρ = 1 := by
  apply le_antisymm (rootFidelity_le_one ρ ρ)
  let Rρ : Matrix ι ι ℂ := CFC.sqrt ρ.mat
  have hRR : Rρ * Rρᴴ = ρ.mat := by
    rw [(cfc_sqrt_isHermitian ρ.mat).eq, cfc_sqrt_mul_self ρ.posSemidef]
  have hRR' : Rρᴴ * Rρ = ρ.mat := by
    rw [(cfc_sqrt_isHermitian ρ.mat).eq, cfc_sqrt_mul_self ρ.posSemidef]
  have hle := norm_trace_purification_le_rootFidelity ρ ρ Rρ Rρ hRR hRR
  rwa [hRR', ρ.trace_one, norm_one] at hle

@[simp]
theorem uhlmannFidelity_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : DensityMatrix ι) :
    uhlmannFidelity ρ ρ = 1 := by
  simp [uhlmannFidelity]

/-- **Quantum Data-Processing Monotonicity of Root Fidelity**:
Every completely positive trace-preserving quantum channel `Φ : QuantumChannel ι κ` satisfies
`rootFidelity ρ σ ≤ rootFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ)`. -/
theorem QuantumChannel.rootFidelity_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : QuantumChannel ι κ) (ρ σ : DensityMatrix ι) :
    rootFidelity ρ σ ≤ rootFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ) := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hTr₀⟩ := exists_purification_eq_rootFidelity ρ σ
  obtain ⟨r, V, _, hIso, hV⟩ :=
    (isCPTP_iff_exists_isometry_stinespring Φ.map).mp ⟨Φ.cp, Φ.tp⟩
  let A₁ : Matrix κ (Fin r × ι) ℂ := Matrix.of fun k p => (V * A₀) (k, p.1) p.2
  let B₁ : Matrix κ (Fin r × ι) ℂ := Matrix.of fun k p => (V * B₀) (k, p.1) p.2
  have hPur : ∀ (C₀ : Matrix ι ι ℂ) (τ : DensityMatrix ι),
      C₀ * C₀ᴴ = τ.mat →
      let C₁ : Matrix κ (Fin r × ι) ℂ := Matrix.of fun k p => (V * C₀) (k, p.1) p.2
      C₁ * C₁ᴴ = (Φ.applyDensity τ).mat := by
    intro C₀ τ hC₀ C₁
    change C₁ * C₁ᴴ = Φ.map τ.mat
    rw [hV τ.mat, ← hC₀]
    ext k₁ k₂
    have hassoc : V * (C₀ * C₀ᴴ) * Vᴴ = (V * C₀) * (V * C₀)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hassoc, partialTraceRight_apply]
    simp only [C₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
  have hA₁ : A₁ * A₁ᴴ = (Φ.applyDensity ρ).mat := hPur A₀ ρ hA₀
  have hB₁ : B₁ * B₁ᴴ = (Φ.applyDensity σ).mat := hPur B₀ σ hB₀
  have hTr₁ : (A₁ᴴ * B₁).trace = (A₀ᴴ * B₀).trace := by
    have h1 : (A₁ᴴ * B₁).trace = ((V * A₀)ᴴ * (V * B₀)).trace := by
      simp only [A₁, B₁, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
      calc (∑ t : Fin r, ∑ i : ι, ∑ k : κ,
              star (∑ j : ι, V (k, t) j * A₀ j i) * ∑ j : ι, V (k, t) j * B₀ j i)
          = ∑ i : ι, ∑ t : Fin r, ∑ k : κ,
              star (∑ j : ι, V (k, t) j * A₀ j i) * ∑ j : ι, V (k, t) j * B₀ j i :=
            Finset.sum_comm
        _ = ∑ i : ι, ∑ k : κ, ∑ t : Fin r,
              star (∑ j : ι, V (k, t) j * A₀ j i) * ∑ j : ι, V (k, t) j * B₀ j i :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, Matrix.conjTranspose_mul]
    have h2 : A₀ᴴ * Vᴴ * (V * B₀) = A₀ᴴ * (Vᴴ * V) * B₀ := by simp only [Matrix.mul_assoc]
    rw [h2, hIso, mul_one]
  have hle :=
    norm_trace_purification_le_rootFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ) A₁ B₁ hA₁ hB₁
  rwa [hTr₁, hTr₀, norm_ofReal_rootFidelity] at hle

/-- **Quantum Data-Processing Monotonicity of Uhlmann Fidelity**:
Every completely positive trace-preserving quantum channel `Φ : QuantumChannel ι κ` satisfies
`uhlmannFidelity ρ σ ≤ uhlmannFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ)`. -/
theorem QuantumChannel.uhlmannFidelity_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : QuantumChannel ι κ) (ρ σ : DensityMatrix ι) :
    uhlmannFidelity ρ σ ≤ uhlmannFidelity (Φ.applyDensity ρ) (Φ.applyDensity σ) := by
  unfold uhlmannFidelity
  have h := Φ.rootFidelity_le ρ σ
  nlinarith [rootFidelity_nonneg ρ σ]

theorem rootFidelity_le_marginalLeft {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : DensityMatrix (ι × κ)) :
    rootFidelity ρ σ ≤ rootFidelity ρ.marginalLeft σ.marginalLeft :=
  (QuantumChannel.ofPartialTraceRight ι κ).rootFidelity_le ρ σ

theorem rootFidelity_le_marginalRight {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : DensityMatrix (ι × κ)) :
    rootFidelity ρ σ ≤ rootFidelity ρ.marginalRight σ.marginalRight :=
  (QuantumChannel.ofPartialTraceLeft ι κ).rootFidelity_le ρ σ

theorem uhlmannFidelity_le_marginalLeft {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : DensityMatrix (ι × κ)) :
    uhlmannFidelity ρ σ ≤ uhlmannFidelity ρ.marginalLeft σ.marginalLeft :=
  (QuantumChannel.ofPartialTraceRight ι κ).uhlmannFidelity_le ρ σ

theorem uhlmannFidelity_le_marginalRight {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ σ : DensityMatrix (ι × κ)) :
    uhlmannFidelity ρ σ ≤ uhlmannFidelity ρ.marginalRight σ.marginalRight :=
  (QuantumChannel.ofPartialTraceLeft ι κ).uhlmannFidelity_le ρ σ

theorem rootFidelity_conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    rootFidelity (ρ.conjUnitary U hU) (σ.conjUnitary U hU) = rootFidelity ρ σ := by
  have hUH : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change (Uᴴ)ᴴ * Uᴴ = 1
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff).mp hU
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have happly : ∀ (V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) (τ : DensityMatrix ι),
      (QuantumChannel.conjUnitary V hV).applyDensity τ = τ.conjUnitary V hV := by
    intro V hV τ
    apply DensityMatrix.ext
    simp [QuantumChannel.applyDensity, QuantumChannel.conjUnitary,
      DensityMatrix.conjUnitary, krausSuperop_apply]
  have hinv : ∀ τ : DensityMatrix ι, (τ.conjUnitary U hU).conjUnitary Uᴴ hUH = τ := by
    intro τ
    apply DensityMatrix.ext
    dsimp [DensityMatrix.conjUnitary]
    rw [Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * (U * τ.mat * Uᴴ) * U = (Uᴴ * U) * τ.mat * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = τ.mat := by rw [hUU, one_mul, mul_one]
  apply le_antisymm
  · have h := (QuantumChannel.conjUnitary Uᴴ hUH).rootFidelity_le
      (ρ.conjUnitary U hU) (σ.conjUnitary U hU)
    rw [happly Uᴴ hUH, happly Uᴴ hUH, hinv ρ, hinv σ] at h
    exact h
  · simpa [happly U hU] using (QuantumChannel.conjUnitary U hU).rootFidelity_le ρ σ

theorem uhlmannFidelity_conjUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    uhlmannFidelity (ρ.conjUnitary U hU) (σ.conjUnitary U hU) = uhlmannFidelity ρ σ := by
  simp [uhlmannFidelity, rootFidelity_conjUnitary ρ σ U hU]

/-- **Fuchs–van de Graaf Quadratic Upper Bound (Fuchs & van de Graaf 1999)**:
For any finite-dimensional quantum states `ρ, σ : DensityMatrix ι`,
`traceDistance ρ σ ^ 2 + uhlmannFidelity ρ σ ≤ 1`. -/
theorem traceDistance_sq_add_uhlmannFidelity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    traceDistance ρ σ ^ 2 + uhlmannFidelity ρ σ ≤ 1 := by
  obtain ⟨ψ, φ, hψ, hφ, hψ_marg, hφ_marg, hInner⟩ :=
    exists_vector_purification_eq_rootFidelity ρ σ
  let Ψ : DensityMatrix (ι × ι) := DensityMatrix.pureVec hψ
  let Φ : DensityMatrix (ι × ι) := DensityMatrix.pureVec hφ
  have hTD_marg : traceDistance ρ σ ≤ traceDistance Ψ Φ := by
    rw [← hψ_marg, ← hφ_marg]
    exact traceDistance_marginalLeft_le Ψ Φ
  have hTD_sq : traceDistance ρ σ ^ 2 ≤ traceDistance Ψ Φ ^ 2 := by
    nlinarith [traceDistance_nonneg ρ σ]
  let hDiff : (Ψ.mat - Φ.mat).IsHermitian := Ψ.isHermitian.sub Φ.isHermitian
  let P : Matrix (ι × ι) (ι × ι) ℂ := hermitianPosProj hDiff
  let Q : Matrix (ι × ι) (ι × ι) ℂ := 1 - P
  have hP_herm : P.IsHermitian := (hermitianPosProj_posSemidef hDiff).isHermitian
  have hP_idem : P * P = P := hermitianPosProj_mul_self hDiff
  have hPQ : Pᴴ * Q = 0 := by
    rw [hP_herm.eq]
    dsimp [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
  let u : ι × ι → ℂ := P *ᵥ ψ
  let u' : ι × ι → ℂ := Q *ᵥ ψ
  let v : ι × ι → ℂ := P *ᵥ φ
  let v' : ι × ι → ℂ := Q *ᵥ φ
  have hdecomp : ∀ w : ι × ι → ℂ, ∀ p : ι × ι, (P *ᵥ w) p + (Q *ᵥ w) p = w p := by
    intro w p
    have hsum : P *ᵥ w + Q *ᵥ w = w := by
      rw [← Matrix.add_mulVec]
      dsimp [Q]
      rw [add_sub_cancel, Matrix.one_mulVec]
    exact congrFun hsum p
  have horth : ∀ w₁ w₂ : ι × ι → ℂ,
      ∑ p : ι × ι, star ((P *ᵥ w₁) p) * (Q *ᵥ w₂) p = 0 := by
    intro w₁ w₂
    have hcalc :
        (∑ p : ι × ι, star ((P *ᵥ w₁) p) * (Q *ᵥ w₂) p) =
          ∑ r : ι × ι, ∑ q : ι × ι, star (w₁ r) * (Pᴴ * Q) r q * w₂ q := by
      simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      calc (∑ p : ι × ι, (∑ r : ι × ι, star (P p r) * star (w₁ r)) * ∑ q : ι × ι, Q p q * w₂ q)
          = ∑ p : ι × ι, ∑ r : ι × ι, ∑ q : ι × ι,
              star (P p r) * star (w₁ r) * (Q p q * w₂ q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        _ = ∑ r : ι × ι, ∑ p : ι × ι, ∑ q : ι × ι,
              star (P p r) * star (w₁ r) * (Q p q * w₂ q) := Finset.sum_comm
        _ = ∑ r : ι × ι, ∑ q : ι × ι, ∑ p : ι × ι,
              star (P p r) * star (w₁ r) * (Q p q * w₂ q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : ι × ι, ∑ q : ι × ι,
              star (w₁ r) * (∑ p : ι × ι, star (P p r) * Q p q) * w₂ q := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
    rw [hcalc, hPQ]
    simp
  have horth_rev : ∀ w₁ w₂ : ι × ι → ℂ,
      ∑ p : ι × ι, star ((Q *ᵥ w₁) p) * (P *ᵥ w₂) p = 0 := by
    intro w₁ w₂
    have h0 := congrArg star (horth w₂ w₁)
    simp only [star_zero, star_sum, star_mul', star_star] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hpyth : ∀ (w : ι × ι → ℂ), ∑ p : ι × ι, ‖w p‖ ^ 2 = 1 →
      (∑ p : ι × ι, ‖(P *ᵥ w) p‖ ^ 2) + ∑ p : ι × ι, ‖(Q *ᵥ w) p‖ ^ 2 = 1 := by
    intro w hw
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_sum, ← hw, Complex.ofReal_sum]
    have hnorm_c : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z :=
      fun z => (complex_star_mul_eq_norm_sq z).symm
    simp_rw [hnorm_c]
    have hexp :
        (∑ p : ι × ι, star (w p) * w p) =
          (∑ p : ι × ι, star ((P *ᵥ w) p) * (P *ᵥ w) p) +
          (∑ p : ι × ι, star ((P *ᵥ w) p) * (Q *ᵥ w) p) +
          (∑ p : ι × ι, star ((Q *ᵥ w) p) * (P *ᵥ w) p) +
          (∑ p : ι × ι, star ((Q *ᵥ w) p) * (Q *ᵥ w) p) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← hdecomp w p, star_add]
      ring
    rw [hexp, horth w w, horth_rev w w]
    ring
  have hproj_hs : ∀ w : ι × ι → ℂ,
      (hsInner P (Matrix.vecMulVec w (star w))).re = ∑ p : ι × ι, ‖(P *ᵥ w) p‖ ^ 2 := by
    intro w
    have hc : hsInner P (Matrix.vecMulVec w (star w)) =
        ∑ p : ι × ι, ((‖(P *ᵥ w) p‖ ^ 2 : ℝ) : ℂ) := by
      have hPP : Pᴴ = Pᴴ * P := by rw [hP_herm.eq, hP_idem]
      unfold hsInner
      rw [hPP]
      simp_rw [← complex_star_mul_eq_norm_sq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      symm
      calc (∑ p : ι × ι, (∑ r : ι × ι, star (P p r) * star (w r)) * ∑ q : ι × ι, P p q * w q)
          = ∑ p : ι × ι, ∑ r : ι × ι, ∑ q : ι × ι,
              star (P p r) * star (w r) * (P p q * w q) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
        _ = ∑ r : ι × ι, ∑ p : ι × ι, ∑ q : ι × ι,
              star (P p r) * star (w r) * (P p q * w q) := Finset.sum_comm
        _ = ∑ r : ι × ι, ∑ q : ι × ι, ∑ p : ι × ι,
              star (P p r) * star (w r) * (P p q * w q) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : ι × ι, ∑ q : ι × ι,
              (∑ p : ι × ι, star (P p r) * P p q) * (w q * star (w r)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun p _ => by ring
    rw [hc, ← Complex.ofReal_sum, Complex.ofReal_re]
  let x : ℝ := Real.sqrt (∑ p : ι × ι, ‖u p‖ ^ 2)
  let x' : ℝ := Real.sqrt (∑ p : ι × ι, ‖u' p‖ ^ 2)
  let y : ℝ := Real.sqrt (∑ p : ι × ι, ‖v p‖ ^ 2)
  let y' : ℝ := Real.sqrt (∑ p : ι × ι, ‖v' p‖ ^ 2)
  have hx_sq : x ^ 2 = ∑ p : ι × ι, ‖u p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hx'_sq : x' ^ 2 = ∑ p : ι × ι, ‖u' p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy_sq : y ^ 2 = ∑ p : ι × ι, ‖v p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hy'_sq : y' ^ 2 = ∑ p : ι × ι, ‖v' p‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hx_sum : x ^ 2 + x' ^ 2 = 1 := by rw [hx_sq, hx'_sq]; exact hpyth ψ hψ
  have hy_sum : y ^ 2 + y' ^ 2 = 1 := by rw [hy_sq, hy'_sq]; exact hpyth φ hφ
  have hTD_eq : traceDistance Ψ Φ = x ^ 2 - y ^ 2 := by
    rw [← re_hsInner_posProj_sub_eq_traceDistance Ψ Φ]
    change (hsInner P (Ψ.mat - Φ.mat)).re = x ^ 2 - y ^ 2
    have hsub : hsInner P (Ψ.mat - Φ.mat) = hsInner P Ψ.mat - hsInner P Φ.mat := by
      simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]
    rw [hsub, Complex.sub_re, hx_sq, hy_sq]
    change (hsInner P (Matrix.vecMulVec ψ (star ψ))).re -
      (hsInner P (Matrix.vecMulVec φ (star φ))).re = _
    rw [hproj_hs ψ, hproj_hs φ]
  have hF_le : rootFidelity ρ σ ≤ x * y + x' * y' := by
    have hsplit :
        (∑ p : ι × ι, star (ψ p) * φ p) =
          (∑ p : ι × ι, star (u p) * v p) + ∑ p : ι × ι, star (u' p) * v' p := by
      have hexp :
          (∑ p : ι × ι, star (ψ p) * φ p) =
            (∑ p : ι × ι, star (u p) * v p) +
            (∑ p : ι × ι, star (u p) * v' p) +
            (∑ p : ι × ι, star (u' p) * v p) +
            (∑ p : ι × ι, star (u' p) * v' p) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← hdecomp ψ p, ← hdecomp φ p, star_add]
        dsimp [u, u', v, v']
        ring
      rw [hexp, horth ψ φ, horth_rev ψ φ]
      ring
    have hnormF : rootFidelity ρ σ = ‖∑ p : ι × ι, star (ψ p) * φ p‖ := by
      rw [hInner, norm_ofReal_rootFidelity]
    rw [hnormF, hsplit]
    calc ‖(∑ p : ι × ι, star (u p) * v p) + ∑ p : ι × ι, star (u' p) * v' p‖
        ≤ ‖∑ p : ι × ι, star (u p) * v p‖ + ‖∑ p : ι × ι, star (u' p) * v' p‖ :=
          norm_add_le _ _
      _ ≤ (∑ p : ι × ι, ‖u p‖ * ‖v p‖) + ∑ p : ι × ι, ‖u' p‖ * ‖v' p‖ := by
          refine add_le_add ?_ ?_
          · calc ‖∑ p : ι × ι, star (u p) * v p‖
                ≤ ∑ p : ι × ι, ‖star (u p) * v p‖ := norm_sum_le Finset.univ _
              _ = ∑ p : ι × ι, ‖u p‖ * ‖v p‖ := by
                  refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
          · calc ‖∑ p : ι × ι, star (u' p) * v' p‖
                ≤ ∑ p : ι × ι, ‖star (u' p) * v' p‖ := norm_sum_le Finset.univ _
              _ = ∑ p : ι × ι, ‖u' p‖ * ‖v' p‖ := by
                  refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ x * y + x' * y' :=
          add_le_add (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖u p‖) (fun p => ‖v p‖))
            (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => ‖u' p‖) (fun p => ‖v' p‖))
  have hF_sq : uhlmannFidelity ρ σ ≤ (x * y + x' * y') ^ 2 := by
    unfold uhlmannFidelity
    nlinarith [rootFidelity_nonneg ρ σ]
  have hid : (x ^ 2 - y ^ 2) ^ 2 + (x * y + x' * y') ^ 2 + (x * x' - y * y') ^ 2 = 1 := by
    calc (x ^ 2 - y ^ 2) ^ 2 + (x * y + x' * y') ^ 2 + (x * x' - y * y') ^ 2
        = 1 + (1 + x ^ 2 - y ^ 2) * (x ^ 2 + x' ^ 2 - 1) +
            (1 + y ^ 2 - x ^ 2) * (y ^ 2 + y' ^ 2 - 1) +
            (x ^ 2 + x' ^ 2 - 1) * (y ^ 2 + y' ^ 2 - 1) := by ring
      _ = 1 := by rw [hx_sum, hy_sum]; ring
  rw [hTD_eq] at hTD_sq
  nlinarith [sq_nonneg (x * x' - y * y')]

/-- **Fuchs–van de Graaf Upper Inequality (Fuchs & van de Graaf 1999)**:
`traceDistance ρ σ ≤ √(1 - uhlmannFidelity ρ σ)`. -/
theorem traceDistance_le_sqrt_one_sub_uhlmannFidelity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    traceDistance ρ σ ≤ Real.sqrt (1 - uhlmannFidelity ρ σ) := by
  apply Real.le_sqrt_of_sq_le
  linarith [traceDistance_sq_add_uhlmannFidelity_le_one ρ σ]

/-- Faithfulness of squared Uhlmann fidelity: `uhlmannFidelity ρ σ = 1 ↔ ρ = σ`. -/
theorem uhlmannFidelity_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    uhlmannFidelity ρ σ = 1 ↔ ρ = σ := by
  constructor
  · intro hF
    have hsq : traceDistance ρ σ ^ 2 ≤ 0 := by
      linarith [traceDistance_sq_add_uhlmannFidelity_le_one ρ σ]
    have hTD : traceDistance ρ σ = 0 := by
      nlinarith [sq_nonneg (traceDistance ρ σ)]
    exact (traceDistance_eq_zero_iff ρ σ).mp hTD
  · rintro rfl
    exact uhlmannFidelity_self ρ

/-- Faithfulness of root Uhlmann fidelity: `rootFidelity ρ σ = 1 ↔ ρ = σ`. -/
theorem rootFidelity_eq_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : DensityMatrix ι) :
    rootFidelity ρ σ = 1 ↔ ρ = σ := by
  rw [← uhlmannFidelity_eq_one_iff ρ σ]
  unfold uhlmannFidelity
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    nlinarith [rootFidelity_nonneg ρ σ]

end UhlmannTheoremAndMonotonicity

end TruthMines.Core.InformationTheory.Quantum

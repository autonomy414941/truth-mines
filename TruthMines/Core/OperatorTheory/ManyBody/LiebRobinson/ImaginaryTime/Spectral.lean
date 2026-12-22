module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Finite Hermitian spectral expansions for ground-state correlations
-/

@[expose] public section

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.Spectral

open Matrix NormedSpace
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

private theorem matrix_eigenvector (hH : H.IsHermitian) (j : n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) =
      ((hH.eigenvalues j : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  apply WithLp.ofLp_injective 2
  funext i
  change (H *ᵥ ⇑(hH.eigenvectorBasis j)) i =
    (hH.eigenvalues j : ℂ) * (hH.eigenvectorBasis j).ofLp i
  simpa only [Pi.smul_apply, Complex.real_smul] using congrFun (hH.mulVec_eigenvectorBasis j) i

private theorem matrix_exp_eigenvector (hH : H.IsHermitian) (z : ℂ) (j : n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (z • H)) (hH.eigenvectorBasis j) =
      Complex.exp (z * (hH.eigenvalues j : ℂ)) • hH.eigenvectorBasis j := by
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let W : (Matrix n n ℂ)ˣ := Unitary.toUnits hH.eigenvectorUnitary
  let eig : n → ℂ := fun k => (hH.eigenvalues k : ℂ)
  have hU : IsUnit U := ⟨W, rfl⟩
  have hUinv : U⁻¹ = star U := (Matrix.coe_units_inv W).symm
  have hHq : H = U * Matrix.diagonal eig * star U := hH.spectral_theorem
  have hz : z • H = U * Matrix.diagonal (fun k => z * eig k) * star U := by
    calc
      _ = z • (U * Matrix.diagonal eig * star U) := congrArg (fun M => z • M) hHq
      _ = _ := by rw [← smul_mul_assoc, ← mul_smul_comm, ← Matrix.diagonal_smul]; rfl
  have hmat : exp (z • H) =
      U * Matrix.diagonal (fun k => Complex.exp (z * eig k)) * star U := by
    rw [hz, ← hUinv, Matrix.exp_conj _ _ hU, hUinv, Matrix.exp_diagonal]
    simp only [Complex.exp_eq_exp_ℂ, Pi.exp_def]
  apply WithLp.ofLp_injective 2
  rw [Matrix.ofLp_toEuclideanCLM, hmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change U *ᵥ (Matrix.diagonal (fun k => Complex.exp (z * eig k)) *ᵥ
    (star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ⇑(hH.eigenvectorBasis j))) = _
  simp only [hH.star_eigenvectorUnitary_mulVec, Matrix.diagonal_mulVec_single, mul_one,
    U, WithLp.ofLp_smul, eig]
  have hc (c : ℂ) : Pi.single j c = c • (Pi.single j 1 : n → ℂ) := by
    funext i
    by_cases hi : i = j <;> simp [hi, Pi.smul_apply, smul_eq_mul]
  rw [hc, Matrix.mulVec_smul, hH.eigenvectorUnitary_mulVec]

private theorem exp_matrix_element (hH : H.IsHermitian) (z : ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (z • H)) y⟫_ℂ =
      ∑ j : n, (⟪x, hH.eigenvectorBasis j⟫_ℂ * ⟪hH.eigenvectorBasis j, y⟫_ℂ) *
        Complex.exp (z * (hH.eigenvalues j : ℂ)) := by
  nth_rw 1 [← hH.eigenvectorBasis.sum_repr' y]
  simp only [map_sum, map_smul, matrix_exp_eigenvector hH, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem spectral_coefficient_mass (hH : H.IsHermitian) (x y : EuclideanSpace ℂ n) :
    (∑ j : n, ‖⟪x, hH.eigenvectorBasis j⟫_ℂ * ⟪hH.eigenvectorBasis j, y⟫_ℂ‖)
      ≤ ‖x‖ * ‖y‖ := by
  let e := hH.eigenvectorBasis
  have hi (j : n) : ‖⟪x, e j⟫_ℂ‖ = ‖⟪e j, x⟫_ℂ‖ := by
    rw [← inner_conj_symm, RCLike.norm_conj]
  change (∑ j : n, ‖⟪x, e j⟫_ℂ * ⟪e j, y⟫_ℂ‖) ≤ _
  simp only [norm_mul, hi]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖⟪e j, x⟫_ℂ‖)
    (fun j => ‖⟪e j, y⟫_ℂ‖)).trans ?_
  have hx := e.orthonormal.sum_inner_products_le (s := Finset.univ) x
  have hy := e.orthonormal.sum_inner_products_le (s := Finset.univ) y
  apply mul_le_mul
  · exact (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (norm_nonneg x))
  · exact (Real.sqrt_le_sqrt hy).trans_eq (Real.sqrt_sq (norm_nonneg y))
  · positivity
  · positivity

private theorem ground_projection_zero_coefficient (hH : H.IsHermitian)
    (v : EuclideanSpace ℂ n)
    (hv : (Matrix.toEuclideanCLM (𝕜 := ℂ) H).ker.starProjection v = 0)
    (j : n) (hj : hH.eigenvalues j = 0) :
    ⟪v, hH.eigenvectorBasis j⟫_ℂ = 0 ∧ ⟪hH.eigenvectorBasis j, v⟫_ℂ = 0 := by
  have hm : hH.eigenvectorBasis j ∈ (Matrix.toEuclideanCLM (𝕜 := ℂ) H).ker := by
    change Matrix.toEuclideanCLM (𝕜 := ℂ) H (hH.eigenvectorBasis j) = 0
    rw [matrix_eigenvector hH, hj]
    simp
  have hp := (Matrix.toEuclideanCLM (𝕜 := ℂ) H).ker.starProjection_inner_eq_zero v
    (hH.eigenvectorBasis j) hm
  rw [hv, sub_zero] at hp
  exact ⟨hp, by rw [← inner_conj_symm, hp, map_zero]⟩


local notation "ℒ" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private theorem exp_fixes_ground (hH : H.IsHermitian) (x : EuclideanSpace ℂ n)
    (hx : ℒ H x = 0) (z : ℂ) : ℒ (exp (z • H)) x = x := by
  let e := hH.eigenvectorBasis
  have hstar : star H = H := hH
  have hs : (ℒ H).adjoint = ℒ H := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, hstar]
  have hE (j : n) (hj : hH.eigenvalues j ≠ 0) : ⟪e j, x⟫_ℂ = 0 := by
    have hm := (ℒ H).adjoint_inner_left x (e j)
    rw [hs, hx, inner_zero_right] at hm
    change ⟪ℒ H (hH.eigenvectorBasis j), x⟫_ℂ = 0 at hm
    rw [matrix_eigenvector hH, inner_smul_left] at hm
    exact (mul_eq_zero.mp hm).resolve_left (by simp [hj])
  calc
    _ = ∑ j : n, ⟪e j, x⟫_ℂ • e j := by
      nth_rw 1 [← e.sum_repr' x]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ⟪e j, x⟫_ℂ • ℒ (exp (z • H)) (hH.eigenvectorBasis j) = _
      rw [matrix_exp_eigenvector hH]
      rcases eq_or_ne (hH.eigenvalues j) 0 with hj | hj
      · simp [hj, e]
      · simp [hE j hj]
    _ = _ := e.sum_repr' x

private theorem move_star_left (A : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    ⟪x, ℒ A y⟫_ℂ = ⟪ℒ (star A) x, y⟫_ℂ := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem star_exp_hermitian (hH : H.IsHermitian) (z : ℂ) :
    star (exp (z • H)) = exp (star z • H) := by
  change (exp (z • H))ᴴ = _
  rw [← Matrix.exp_conjTranspose]
  change exp (star (z • H)) = _
  rw [star_smul, show star H = H from hH]

/-- The eigenmode coefficient of the ordered ground-state matrix element. -/
noncomputable def spectralCoefficient (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (j : n) : ℂ :=
  ⟪ℒ (star A) x, hH.eigenvectorBasis j⟫_ℂ * ⟪hH.eigenvectorBasis j, ℒ B x⟫_ℂ

private theorem spectral_exp_correlation (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (z : ℂ) :
    ⟪x, ℒ (A * exp (z • H) * B) x⟫_ℂ =
      ∑ j : n, spectralCoefficient hH A B x j * Complex.exp (z * (hH.eigenvalues j : ℂ)) := by
  simp only [map_mul, mul_apply_eq_comp]
  rw [move_star_left]
  exact exp_matrix_element hH z _ _

private theorem spectral_conjugated_commutator (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ℒ H x = 0) (z : ℂ) :
    let U := exp (z • H)
    ⟪x, ℒ (⁅star U * A * U, B⁆) x⟫_ℂ =
      (∑ j : n, spectralCoefficient hH A B x j * Complex.exp (z * (hH.eigenvalues j : ℂ))) -
        (∑ j : n, spectralCoefficient hH B A x j * Complex.exp (star z * (hH.eigenvalues j : ℂ))) := by
  let U := exp (z • H)
  have hu : ℒ U x = x := exp_fixes_ground hH x hx z
  have hfirst : ⟪x, ℒ ((star U * A * U) * B) x⟫_ℂ = ⟪x, ℒ (A * U * B) x⟫_ℂ := by
    simp only [map_mul, mul_apply_eq_comp]
    rw [move_star_left (star U), star_star, hu]
  have hsecond : ⟪x, ℒ (B * (star U * A * U)) x⟫_ℂ = ⟪x, ℒ (B * star U * A) x⟫_ℂ := by
    simp only [map_mul, mul_apply_eq_comp, hu]
  change ⟪x, ℒ (⁅star U * A * U, B⁆) x⟫_ℂ = _
  rw [Ring.lie_def, map_sub, _root_.sub_apply, inner_sub_right, hfirst, hsecond]
  dsimp [U]
  rw [star_exp_hermitian hH, spectral_exp_correlation hH, spectral_exp_correlation hH]
  rfl

theorem physical_coefficient_mass (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) :
    (∑ j : n, ‖spectralCoefficient hH A B x j‖) ≤ ‖A‖ * ‖B‖ := by
  have ha := (ℒ (star A)).le_opNorm x
  have hb := (ℒ B).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM, norm_star, hx, mul_one] at ha
  rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] at hb
  unfold spectralCoefficient
  exact (spectral_coefficient_mass hH (ℒ (star A) x) (ℒ B x)).trans
    (mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _))

theorem physical_ground_coefficients_vanish (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n)
    (hB : (ℒ H).ker.starProjection (ℒ B x) = 0)
    (hB' : (ℒ H).ker.starProjection (ℒ (star B) x) = 0)
    (j : n) (hj : hH.eigenvalues j = 0) :
    spectralCoefficient hH A B x j = 0 ∧ spectralCoefficient hH B A x j = 0 := by
  simp [spectralCoefficient,
    (ground_projection_zero_coefficient hH _ hB j hj).2,
    (ground_projection_zero_coefficient hH _ hB' j hj).1]


/-- The right exponential in imaginary Heisenberg evolution fixes a zero-energy ground vector. -/
theorem imaginary_heisenberg_ground_matrix_element (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ℒ H x = 0) (b : ℝ) :
    ⟪x, ℒ (A * (exp ((-(b : ℂ)) • H) * B * exp ((b : ℂ) • H))) x⟫_ℂ =
      ⟪x, ℒ (A * exp ((-(b : ℂ)) • H) * B) x⟫_ℂ := by
  have he := exp_fixes_ground hH x hx (b : ℂ)
  simp only [map_mul, mul_apply_eq_comp, he]

theorem physical_imaginary_frequency_expansion (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (b : ℝ) :
    ⟪x, ℒ (A * exp (((-b : ℝ) : ℂ) • H) * B) x⟫_ℂ =
      ∑ j : n, spectralCoefficient hH A B x j * (Real.exp (-b * hH.eigenvalues j) : ℂ) := by
  rw [spectral_exp_correlation hH]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul]

theorem physical_real_frequency_expansion (hH : H.IsHermitian) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) (hx : ℒ H x = 0) (t : ℝ) :
    let U := exp ((-Complex.I * (t : ℂ)) • H)
    ⟪x, ℒ (⁅star U * A * U, B⁆) x⟫_ℂ =
      (∑ j : n, spectralCoefficient hH A B x j *
        Complex.exp (-Complex.I * (hH.eigenvalues j : ℂ) * (t : ℂ))) -
        (∑ j : n, spectralCoefficient hH B A x j *
          Complex.exp (-Complex.I * ((-hH.eigenvalues j : ℝ) : ℂ) * (t : ℂ))) := by
  have hp (w : ℝ) : (-Complex.I * (t : ℂ)) * (w : ℂ) = -Complex.I * (w : ℂ) * (t : ℂ) := by
    ring
  have hn (w : ℝ) : star (-Complex.I * (t : ℂ)) * (w : ℂ) =
      -Complex.I * ((-w : ℝ) : ℂ) * (t : ℂ) := by
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      neg_neg, Complex.ofReal_neg]
    ring
  simpa only [hp, hn] using spectral_conjugated_commutator hH A B x hx (-Complex.I * (t : ℂ))

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.Spectral

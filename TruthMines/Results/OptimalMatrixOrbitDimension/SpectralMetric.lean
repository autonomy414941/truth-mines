module

public import TruthMines.Results.OptimalMatrixOrbitDimension.GramFactorAlignment
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Hilbert–Schmidt contraction of scalar Lipschitz functions of Hermitian matrices -/

@[expose] public section

open Matrix WithLp
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate
namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]

omit [DecidableEq ι] [DecidableEq ν] in
theorem frobenius_entry_sq (A : Matrix ι ν 𝕜) :
    ‖A‖^2=∑ i, ∑ j, ‖A i j‖^2 := by
  change ‖toLp 2 (fun i => toLp 2 (A i))‖^2=_
  simp only [PiLp.norm_sq_eq_of_L2]

omit [DecidableEq ι] [DecidableEq ν] in
theorem frobenius_gram_trace (A : Matrix ι ν 𝕜) : ‖A‖^2=RCLike.re (Aᴴ*A).trace := by
  classical
  rw [frobenius_entry_sq,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    ←starRingEnd_apply,RCLike.conj_mul,map_sum,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem left_unitary_frobenius (U : Matrix.unitaryGroup ι 𝕜) (A : Matrix ι ν 𝕜) :
    ‖(U : Matrix ι ι 𝕜)*A‖=‖A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu : (U:Matrix ι ι 𝕜)ᴴ * U=1 := Unitary.star_mul_self_of_mem U.2
  rw [frobenius_gram_trace,frobenius_gram_trace,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ←Matrix.mul_assoc _ (U:Matrix ι ι 𝕜),hu,Matrix.one_mul]

theorem right_unitary_frobenius (U : Matrix.unitaryGroup ν 𝕜) (A : Matrix ι ν 𝕜) :
    ‖A*(U : Matrix ν ν 𝕜)‖=‖A‖ := by
  rw [←Matrix.frobenius_norm_conjTranspose (A*(U : Matrix ν ν 𝕜)),Matrix.conjTranspose_mul]
  exact (left_unitary_frobenius (star U) Aᴴ).trans A.frobenius_norm_conjTranspose

private theorem mixed_spectral_entries (A B : Matrix ι ι 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) (i j : ι) :
    (((star hA.eigenvectorUnitary : Matrix ι ι 𝕜)*(hA.cfc f-hB.cfc f))*
        (hB.eigenvectorUnitary:Matrix ι ι 𝕜)) i j =
      ((f (hA.eigenvalues i) - f (hB.eigenvalues j):ℝ):𝕜) *
        ((star hA.eigenvectorUnitary : Matrix ι ι 𝕜)*(hB.eigenvectorUnitary : Matrix ι ι 𝕜)) i j := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let P : Matrix ι ι 𝕜 := (star U : Matrix ι ι 𝕜)*V
  let a : ι → 𝕜 := fun i => (f (hA.eigenvalues i):𝕜)
  let b : ι → 𝕜 := fun j => (f (hB.eigenvalues j):𝕜)
  have hu : (star U : Matrix ι ι 𝕜)*(U : Matrix ι ι 𝕜)=1 := Unitary.coe_star_mul_self U
  have hv : (star V : Matrix ι ι 𝕜)*(V : Matrix ι ι 𝕜)=1 := Unitary.coe_star_mul_self V
  have hx : (star U : Matrix ι ι 𝕜)*hA.cfc f=diagonal a*(star U:Matrix ι ι 𝕜) := by
    change _*((U:Matrix ι ι 𝕜)*diagonal a*(star U:Matrix ι ι 𝕜))=_
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hu,Matrix.one_mul]
  have hy : hB.cfc f*(V:Matrix ι ι 𝕜)=V*diagonal b := by
    change ((V:Matrix ι ι 𝕜)*diagonal b*(star V:Matrix ι ι 𝕜))*V=_
    rw [Matrix.mul_assoc,hv,Matrix.mul_one]
  have hxa : ((star U : Matrix ι ι 𝕜)*hA.cfc f)*V = diagonal a*P := by
    rw [hx,Matrix.mul_assoc]
  have hya : ((star U : Matrix ι ι 𝕜)*hB.cfc f)*V = P*diagonal b := by
    rw [Matrix.mul_assoc,hy,← Matrix.mul_assoc]
  rw [Matrix.mul_sub,Matrix.sub_mul,hxa,hya]
  change (diagonal a*P-P*diagonal b) i j=_
  rw [Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,RCLike.ofReal_sub]
  dsimp only [a,b,P]; ring

theorem spectral_absolute_contraction (A B : Matrix ι ι 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖hA.cfc abs - hB.cfc abs‖ ≤ ‖A-B‖ := by
  let U := hA.eigenvectorUnitary
  let V := hB.eigenvectorUnitary
  let mix := fun C : Matrix ι ι 𝕜 => ((star U:Matrix ι ι 𝕜)*C)*(V:Matrix ι ι 𝕜)
  have hiso (C) : ‖mix C‖=‖C‖ := (right_unitary_frobenius V _).trans (left_unitary_frobenius (star U) C)
  have hidA : hA.cfc id=A := hA.spectral_theorem.symm
  have hidB : hB.cfc id=B := hB.spectral_theorem.symm
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←hiso (hA.cfc abs-hB.cfc abs),←hiso (A-B),frobenius_entry_sq,frobenius_entry_sq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
  simp only [mix,U,V,mixed_spectral_entries]
  have hident := mixed_spectral_entries A B hA hB id i j
  rw [hidA,hidB] at hident
  rw [hident]
  simp only [id_eq,norm_mul,RCLike.norm_ofReal]
  exact mul_le_mul_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) (norm_nonneg _)

end TruthMines.Results.OptimalMatrixOrbitDimension

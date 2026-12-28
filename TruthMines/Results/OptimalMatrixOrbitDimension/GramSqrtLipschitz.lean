module

public import TruthMines.Results.OptimalMatrixOrbitDimension.SpectralMetric
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The square-root Gram invariant is Lipschitz on the full rectangular orbit space -/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.Frobenius

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]

noncomputable def gramRoot (A : Matrix ι ν 𝕜) : Matrix ν ν 𝕜 := CFC.sqrt (Aᴴ*A)

omit [DecidableEq ι] in
theorem gramRoot_psd (A : Matrix ι ν 𝕜) : (gramRoot A).PosSemidef :=
  (CFC.sqrt_nonneg _).posSemidef

omit [DecidableEq ι] in
theorem gramRoot_square (A : Matrix ι ν 𝕜) : gramRoot A * gramRoot A=Aᴴ*A :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg

theorem gramRoot_left_unitary (U : Matrix.unitaryGroup ι 𝕜) (A : Matrix ι ν 𝕜) :
    gramRoot ((U : Matrix ι ι 𝕜)*A)=gramRoot A := by
  have hu : (U:Matrix ι ι 𝕜)ᴴ * U=1 := Unitary.star_mul_self_of_mem U.2
  simp only [gramRoot,conjTranspose_mul]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (U:Matrix ι ι 𝕜)ᴴ,hu,Matrix.one_mul]

/-- Positivity of a block sum via its *actual* block-diagonal square root. -/
theorem psd_block_sum {A : Matrix ι ι 𝕜} {B : Matrix ν ν 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  let S : Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜 := fromBlocks (CFC.sqrt A) 0 0 (CFC.sqrt B)
  have hS : Sᴴ*S=fromBlocks A 0 0 B := by
    simp [S,fromBlocks_conjTranspose,fromBlocks_multiply,
      (CFC.sqrt_nonneg A).posSemidef.1.eq,(CFC.sqrt_nonneg B).posSemidef.1.eq,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, CFC.sqrt_mul_sqrt_self B hB.nonneg]
  exact hS ▸ posSemidef_conjTranspose_mul_self S

def dilation (A : Matrix ι ν 𝕜) : Matrix (ι ⊕ ν) (ι ⊕ ν) 𝕜 := fromBlocks 0 A Aᴴ 0

omit [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν] in
theorem dilation_hermitian (A : Matrix ι ν 𝕜) : (dilation A).IsHermitian :=
  Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl Matrix.isHermitian_zero

theorem abs_dilation (A : Matrix ι ν 𝕜) :
    (dilation_hermitian A).cfc abs=fromBlocks (gramRoot Aᴴ) 0 0 (gramRoot A) := by
  let H := dilation A
  have hh := dilation_hermitian A
  have he : CFC.abs H = hh.cfc abs := by
    rw [CFC.abs_eq_cfc_norm H hh.isSelfAdjoint,hh.cfc_eq]; rfl
  rw [←he]
  apply CFC.sqrt_unique
  · simp [H,dilation,fromBlocks_conjTranspose,fromBlocks_multiply,gramRoot_square,
      star_eq_conjTranspose]
  · exact (psd_block_sum (gramRoot_psd _) (gramRoot_psd _)).nonneg

theorem frobenius_sq_blocks (A : Matrix ι ι 𝕜) (B : Matrix ι ν 𝕜)
    (C : Matrix ν ι 𝕜) (D : Matrix ν ν 𝕜) :
    ‖fromBlocks A B C D‖^2=‖A‖^2+‖B‖^2+‖C‖^2+‖D‖^2 := by
  simp only [frobenius_entry_sq,Fintype.sum_sum_type,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
    fromBlocks_apply₂₁,fromBlocks_apply₂₂,Finset.sum_add_distrib]; ring

theorem frobenius_sq_diff_blocks (A A' : Matrix ι ι 𝕜) (B B' : Matrix ι ν 𝕜)
    (C C' : Matrix ν ι 𝕜) (D D' : Matrix ν ν 𝕜) :
    ‖fromBlocks A B C D-fromBlocks A' B' C' D'‖^2=
      ‖A-A'‖^2+‖B-B'‖^2+‖C-C'‖^2+‖D-D'‖^2 := by
  have he : fromBlocks A B C D-fromBlocks A' B' C' D'=fromBlocks (A-A') (B-B') (C-C') (D-D') := by
    ext (i|i) (j|j) <;> rfl
  rw [he,frobenius_sq_blocks]

theorem gramRoot_upper (A B : Matrix ι ν 𝕜) :
    ‖gramRoot A-gramRoot B‖ ≤ Real.sqrt 2*‖A-B‖ := by
  have hc := spectral_absolute_contraction _ _ (dilation_hermitian A) (dilation_hermitian B)
  rw [abs_dilation,abs_dilation] at hc
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hc
  simp only [dilation,frobenius_sq_diff_blocks,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,zero_add,add_zero,← conjTranspose_sub,
    frobenius_norm_conjTranspose] at h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h,sq_nonneg ‖gramRoot Aᴴ-gramRoot Bᴴ‖]

end TruthMines.Results.OptimalMatrixOrbitDimension

module

public import TruthMines.Results.OptimalMatrixOrbitDimension.GramSqrtLipschitz

/-! # Maximizing the trace fit, including rectangular and rank-deficient matrices -/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder ComplexOrder ComplexConjugate Matrix.Norms.Frobenius

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {ι ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν]

theorem unitary_diagonal_re_le_one (U : Matrix.unitaryGroup ι 𝕜) (i : ι) :
    RCLike.re ((U:Matrix ι ι 𝕜) i i) ≤ 1 := by
  have hh := congrArg (fun M : Matrix ι ι 𝕜 => RCLike.re (M i i))
    (Unitary.star_mul_self_of_mem U.2)
  change RCLike.re (((U:Matrix ι ι 𝕜)ᴴ * U) i i) = _ at hh
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,←starRingEnd_apply,RCLike.conj_mul,
    map_sum,←RCLike.ofReal_pow,RCLike.ofReal_re,Matrix.one_apply_eq,RCLike.one_re] at hh
  have hk := Finset.single_le_sum (f:=fun j => ‖(U:Matrix ι ι 𝕜) j i‖^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hh] at hk
  exact (RCLike.re_le_norm _).trans (by nlinarith [norm_nonneg ((U:Matrix ι ι 𝕜) i i)])

theorem trace_fit_psd {P : Matrix ι ι 𝕜} (hP : P.PosSemidef) (T : Matrix.unitaryGroup ι 𝕜) :
    RCLike.re ((T:Matrix ι ι 𝕜)*P).trace ≤ RCLike.re P.trace := by
  let V := hP.1.eigenvectorUnitary
  let eig := hP.1.eigenvalues
  let D : Matrix ι ι 𝕜 := diagonal (fun i => (eig i : 𝕜))
  let Q : Matrix.unitaryGroup ι 𝕜 := star V * T * V
  have he : P=(V:Matrix ι ι 𝕜)*D*(star V:Matrix ι ι 𝕜) := hP.1.spectral_theorem
  have ht : ((T:Matrix ι ι 𝕜)*P).trace=((Q:Matrix ι ι 𝕜)*D).trace := by
    conv_lhs => rw [he,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
    simp [Q,Matrix.mul_assoc]
  have hp : P.trace=D.trace := by
    conv_lhs => rw [he,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  rw [ht,hp]
  simp only [D,Matrix.trace,Matrix.diag,Matrix.mul_diagonal,Matrix.diagonal_apply_eq,map_sum,
    RCLike.mul_re,RCLike.ofReal_re,RCLike.ofReal_im,mul_zero,sub_zero]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_right (unitary_diagonal_re_le_one Q i) (hP.eigenvalues_nonneg i)).trans_eq
      (one_mul _)

theorem exists_polar_fit (M : Matrix ι ι 𝕜) :
    ∃ U : Matrix.unitaryGroup ι 𝕜, ((U:Matrix ι ι 𝕜)*M).PosSemidef := by
  let P := gramRoot M
  have hp : Pᴴ*P=Mᴴ*M := by rw [(gramRoot_psd M).1.eq,gramRoot_square]
  obtain ⟨U,hU⟩ := equal_gram_alignment P M hp
  refine ⟨star U,?_⟩
  have he : (↑(star U) : Matrix ι ι 𝕜)*(U:Matrix ι ι 𝕜)=1 := Unitary.coe_star_mul_self U
  rw [←hU,←Matrix.mul_assoc,he,Matrix.one_mul]
  exact gramRoot_psd M

theorem frobenius_fit_expansion (A B : Matrix ι ν 𝕜) (U : Matrix.unitaryGroup ι 𝕜) :
    ‖A-(U:Matrix ι ι 𝕜)*B‖^2=‖A‖^2+‖B‖^2-
        2*RCLike.re ((U:Matrix ι ι 𝕜)*(B*Aᴴ)).trace := by
  let C := (U:Matrix ι ι 𝕜)*B
  have hpair : RCLike.re (Cᴴ*A).trace=RCLike.re (Aᴴ*C).trace := by
    have ha : (Cᴴ*A)=(Aᴴ*C)ᴴ := by simp
    rw [ha,trace_conjTranspose]; simp
  have htrace : (Aᴴ*C).trace=((U:Matrix ι ι 𝕜)*(B*Aᴴ)).trace := by
    rw [Matrix.trace_mul_comm]; dsimp [C]; rw [Matrix.mul_assoc]
  have hnorm : ‖C‖=‖B‖ := left_unitary_frobenius U B
  change ‖A-C‖^2=_
  rw [frobenius_gram_trace,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,trace_sub,map_sub,map_sub,map_sub,hpair,htrace,
    ←frobenius_gram_trace,←frobenius_gram_trace,hnorm]
  ring

theorem optimal_fit {A B : Matrix ι ν 𝕜} (U V : Matrix.unitaryGroup ι 𝕜)
    (hp : ((U:Matrix ι ι 𝕜)*(B*Aᴴ)).PosSemidef) :
    ‖A-(U:Matrix ι ι 𝕜)*B‖ ≤ ‖A-(V:Matrix ι ι 𝕜)*B‖ := by
  let W : Matrix.unitaryGroup ι 𝕜 := V * star U
  have htrace := trace_fit_psd hp W
  have hW : (W:Matrix ι ι 𝕜)*((U:Matrix ι ι 𝕜)*(B*Aᴴ))=(V:Matrix ι ι 𝕜)*(B*Aᴴ) := by
    change ((V:Matrix ι ι 𝕜)*(star U:Matrix ι ι 𝕜))*_=_
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (star U:Matrix ι ι 𝕜),Unitary.coe_star_mul_self,Matrix.one_mul]
  rw [hW] at htrace
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [frobenius_fit_expansion,frobenius_fit_expansion]
  linarith only [htrace]

end TruthMines.Results.OptimalMatrixOrbitDimension

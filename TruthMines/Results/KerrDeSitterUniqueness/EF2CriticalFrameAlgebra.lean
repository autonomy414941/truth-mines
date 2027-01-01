/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.EF2RealSingularFrames
public import TruthMines.Results.KerrDeSitterUniqueness.EF2CriticalHessianAlgebra
import Mathlib.Tactic

/-! # The EF2 finite critical-point calculation in arbitrary real frames

The actual differential matrix and the symmetric target Hessian
tensor are transformed by the same real orthogonal target and
domain frames. Trace, norm, target-vector pairing, determinant
square and the critical contraction are preserved. Thus the
diagonal constrained-Hessian result applies to the original
literal finite tensors, including a rank-one differential. -/

@[expose] public noncomputable section
open Matrix
open scoped Matrix BigOperators
namespace TruthMines.Results.KerrDeSitterUniqueness

abbrev EF2Vec := Fin 2→ℝ
abbrev EF2Tensor := Fin 2→Fin 2→Fin 2→ℝ

/-- Coordinates in an orthogonal frame whose columns are the
new basis vectors in the old frame. -/
def ef2Rotate (U:EF2Mat)(x:EF2Vec)(a:Fin 2):ℝ:=∑ b,U b a*x b

private theorem ef2_row_equations {U:EF2Mat}(hU:U*Uᵀ=1):
    U 0 0*U 0 0+U 0 1*U 0 1=1 ∧
      U 1 0*U 1 0+U 1 1*U 1 1=1 ∧
      U 0 0*U 1 0+U 0 1*U 1 1=0:=by
  have h00:=congrFun (congrFun hU 0) 0
  have h11:=congrFun (congrFun hU 1) 1
  have h01:=congrFun (congrFun hU 0) 1
  exact ⟨by simpa [Matrix.mul_apply,Fin.sum_univ_two] using h00,
    by simpa [Matrix.mul_apply,Fin.sum_univ_two] using h11,
    by simpa [Matrix.mul_apply,Fin.sum_univ_two] using h01⟩

theorem ef2_rotate_dot {U:EF2Mat}(hU:U*Uᵀ=1)(x y:EF2Vec):
    ∑ a,ef2Rotate U x a*ef2Rotate U y a=∑ a,x a*y a:=by
  obtain ⟨h0,h1,h01⟩:=ef2_row_equations hU
  simp only [ef2Rotate,Fin.sum_univ_two]
  linear_combination (x 0*y 0)*h0+(x 1*y 1)*h1+(x 0*y 1+x 1*y 0)*h01

theorem ef2_rotate_sqnorm {U:EF2Mat}(hU:U*Uᵀ=1)(x:EF2Vec):
    ∑ a,(ef2Rotate U x a)^2=∑ a,(x a)^2:=by
  simpa only [pow_two] using ef2_rotate_dot hU x x

/-- Two covariant domain indices in the same new real frame. -/
def ef2RotateDomain (V:EF2Mat)(H:Fin 2→Fin 2→ℝ)(k j:Fin 2):ℝ:=
  ef2Rotate V (fun i=>ef2Rotate V (H i) j) k

/-- All three indices in the same target/domain frames as the
differential. The drift entry has only the target index. -/
def ef2RotateHessian (U V:EF2Mat)(H:EF2Tensor)(a k j:Fin 2):ℝ:=
  ef2Rotate U (fun b=>ef2RotateDomain V (H b) k j) a

def ef2RotateMatrix (U V A:EF2Mat):EF2Mat:=
  fun a j=>ef2Rotate U (fun b=>ef2Rotate V (A b) j) a

theorem ef2_rotate_matrix_eq (U V A:EF2Mat):
    ef2RotateMatrix U V A=Uᵀ*A*V:=by
  ext a j
  simp [ef2RotateMatrix,ef2Rotate,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem rotate_domain_swapped (V:EF2Mat)(H:Fin 2→Fin 2→ℝ)(k j:Fin 2):
    ef2RotateDomain V H k j=
      ef2Rotate V (fun l=>ef2Rotate V (fun i=>H i l) k) j:=by
  simp [ef2RotateDomain,ef2Rotate,Fin.sum_univ_two]
  ring

private theorem rotate_domain_trace {V:EF2Mat}(hV:V*Vᵀ=1)(H:Fin 2→Fin 2→ℝ):
    ∑ i,ef2RotateDomain V H i i=∑ i,H i i:=by
  obtain ⟨h0,h1,h01⟩:=ef2_row_equations hV
  simp only [ef2RotateDomain,ef2Rotate,Fin.sum_univ_two]
  linear_combination (H 0 0)*h0+(H 1 1)*h1+(H 0 1+H 1 0)*h01

theorem ef2_rotate_hessian_trace (U:EF2Mat){V:EF2Mat}(hV:V*Vᵀ=1)(H:EF2Tensor)(a:Fin 2):
    ∑ i,ef2RotateHessian U V H a i i=ef2Rotate U (fun b=>∑ i,H b i i) a:=by
  calc
    _ = ef2Rotate U (fun b=>∑ i,ef2RotateDomain V (H b) i i) a:=by
      simp [ef2RotateHessian,ef2Rotate,Fin.sum_univ_two]
      ring
    _ = _ := by
      unfold ef2Rotate
      apply Finset.sum_congr rfl
      intro b _
      change U b a*(∑ i,ef2RotateDomain V (H b) i i)=U b a*(∑ i,H b i i)
      rw [rotate_domain_trace hV]

theorem ef2_rotate_hessian_symmetric (U V:EF2Mat)(H:EF2Tensor)
    (hs:∀ a i j,H a i j=H a j i):
    ∀ a i j,ef2RotateHessian U V H a i j=ef2RotateHessian U V H a j i:=by
  intro a i j
  unfold ef2RotateHessian
  apply Finset.sum_congr rfl
  intro b _
  change U b a*ef2RotateDomain V (H b) i j=U b a*ef2RotateDomain V (H b) j i
  rw [rotate_domain_swapped V (H b) i j]
  have E:(fun l=>ef2Rotate V (fun i=>H b i l) i)=
      (fun l=>ef2Rotate V (H b l) i):=by
    funext l
    congr 1
    funext k
    exact hs b k l
  rw [E]
  rfl

private theorem rotate_domain_norm {V:EF2Mat}(hV:V*Vᵀ=1)(M:Fin 2→Fin 2→ℝ):
    ∑ k,∑ j,(ef2RotateDomain V M k j)^2=∑ i,∑ l,(M i l)^2:=by
  calc
    _ = ∑ j,∑ k,(ef2RotateDomain V M k j)^2:=Finset.sum_comm
    _ = ∑ j,∑ i,(ef2Rotate V (M i) j)^2:=by
      apply Finset.sum_congr rfl
      intro j _
      exact ef2_rotate_sqnorm hV (fun i=>ef2Rotate V (M i) j)
    _ = ∑ i,∑ j,(ef2Rotate V (M i) j)^2:=Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact ef2_rotate_sqnorm hV (M i)

def ef2HessianTensorNormSq (H:EF2Tensor)(D:EF2Vec):ℝ:=
  (∑ a,∑ i,∑ j,(H a i j)^2)+∑ a,(D a)^2

theorem ef2_hessian_tensor_norm_rotate {U V:EF2Mat}(hU:U*Uᵀ=1)(hV:V*Vᵀ=1)
    (H:EF2Tensor)(D:EF2Vec):
    ef2HessianTensorNormSq (ef2RotateHessian U V H) (ef2Rotate U D)=ef2HessianTensorNormSq H D:=by
  unfold ef2HessianTensorNormSq
  rw [ef2_rotate_sqnorm hU D]
  congr 1
  calc
    _ = ∑ i,∑ j,∑ a,(ef2RotateHessian U V H a i j)^2:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i,∑ j,∑ b,(ef2RotateDomain V (H b) i j)^2:=by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact ef2_rotate_sqnorm hU (fun b=>ef2RotateDomain V (H b) i j)
    _ = ∑ i,∑ b,∑ j,(ef2RotateDomain V (H b) i j)^2:=by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ b,∑ i,∑ j,(ef2RotateDomain V (H b) i j)^2:=Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      exact rotate_domain_norm hV (H b)

def ef2MatrixNormSq (A:EF2Mat):ℝ:=∑ a,∑ j,(A a j)^2

theorem ef2_matrix_norm_rotate {U V:EF2Mat}(hU:U*Uᵀ=1)(hV:V*Vᵀ=1)(A:EF2Mat):
    ef2MatrixNormSq (ef2RotateMatrix U V A)=ef2MatrixNormSq A:=by
  unfold ef2MatrixNormSq
  calc
    _ = ∑ j,∑ a,(ef2RotateMatrix U V A a j)^2:=Finset.sum_comm
    _ = ∑ j,∑ b,(ef2Rotate V (A b) j)^2:=by
      apply Finset.sum_congr rfl
      intro j _
      exact ef2_rotate_sqnorm hU (fun b=>ef2Rotate V (A b) j)
    _ = ∑ b,∑ j,(ef2Rotate V (A b) j)^2:=Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      exact ef2_rotate_sqnorm hV (A b)

theorem ef2_det_sq_rotate {U V:EF2Mat}(hU:U*Uᵀ=1)(hV:V*Vᵀ=1)(A:EF2Mat):
    (ef2RotateMatrix U V A).det^2=A.det^2:=by
  have hU':U.det^2=1:=by
    simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using congrArg Matrix.det hU
  have hV':V.det^2=1:=by
    simpa [Matrix.det_mul,Matrix.det_transpose,pow_two] using congrArg Matrix.det hV
  rw [ef2_rotate_matrix_eq,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_pow,mul_pow,hU',hV']
  ring

/-- The true critical contraction in domain direction k. -/
def ef2CriticalContraction (A:EF2Mat)(H:EF2Tensor)(k:Fin 2):ℝ:=
  ∑ a,∑ j,A a j*H a k j

/-- The pullback target covector in domain coordinates. -/
def ef2TargetDot (A:EF2Mat)(n:EF2Vec)(k:Fin 2):ℝ:=∑ a,A a k*n a

theorem ef2_target_dot_rotate {U:EF2Mat}(hU:U*Uᵀ=1)(V A:EF2Mat)(n:EF2Vec)(k:Fin 2):
    ef2TargetDot (ef2RotateMatrix U V A) (ef2Rotate U n) k=
      ef2Rotate V (ef2TargetDot A n) k:=by
  unfold ef2TargetDot
  calc
    _ = ∑ b,ef2Rotate V (A b) k*n b:=ef2_rotate_dot hU (fun b=>ef2Rotate V (A b) k) n
    _ = _ := by
      simp [ef2Rotate,Fin.sum_univ_two]
      ring

theorem ef2_critical_contraction_rotate {U V:EF2Mat}(hU:U*Uᵀ=1)(hV:V*Vᵀ=1)
    (A:EF2Mat)(H:EF2Tensor)(k:Fin 2):
    ef2CriticalContraction (ef2RotateMatrix U V A) (ef2RotateHessian U V H) k=
      ef2Rotate V (ef2CriticalContraction A H) k:=by
  unfold ef2CriticalContraction
  calc
    _ = ∑ j,∑ a,ef2RotateMatrix U V A a j*ef2RotateHessian U V H a k j:=Finset.sum_comm
    _ = ∑ j,∑ b,ef2Rotate V (A b) j*ef2RotateDomain V (H b) k j:=by
      apply Finset.sum_congr rfl
      intro j _
      exact ef2_rotate_dot hU (fun b=>ef2Rotate V (A b) j) (fun b=>ef2RotateDomain V (H b) k j)
    _ = ∑ b,∑ j,ef2Rotate V (A b) j*ef2RotateDomain V (H b) k j:=Finset.sum_comm
    _ = ∑ b,∑ j,A b j*ef2Rotate V (fun i=>H b i j) k:=by
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [rotate_domain_swapped V (H b) k]
      exact ef2_rotate_dot hV (A b) (fun j=>ef2Rotate V (fun i=>H b i j) k)
    _ = _ := by
      simp [ef2Rotate,Fin.sum_univ_two]
      ring

private theorem rotate_add (U:EF2Mat)(x y:EF2Vec)(a:Fin 2):
    ef2Rotate U x a+ef2Rotate U y a=ef2Rotate U (fun b=>x b+y b) a:=by
  simp [ef2Rotate,Fin.sum_univ_two]
  ring

/-- The actual finite critical expression in the original real
frames. The Gram determinant of AAᵀ is (det A)². -/
def ef2CriticalGeneralLower (A:EF2Mat)(H:EF2Tensor)(D e n:EF2Vec)(lam:ℝ):ℝ:=
  let E:=ef2MatrixNormSq A
  2*ef2HessianTensorNormSq H D/E+2*A.det^2/E+4*lam-
    3*(∑ k,(ef2TargetDot A n k)^2)-2*lam*(∑ a,n a*e a)

/-- The constrained Hessian inequality in arbitrary actual real
orthonormal frames. Orthogonal invariance and real SVD reduce it to
the already verified scalar critical-point bound. -/
theorem ef2_critical_general_positive (A:EF2Mat)(H:EF2Tensor)(D e n:EF2Vec)(lam:ℝ)
    (hE:0<ef2MatrixNormSq A)(hlam:0<lam)
    (hSym:∀ a i j,H a i j=H a j i)
    (he:∑ a,(e a)^2=1)(hn:∑ a,(n a)^2<1)
    (htrace:∀ a,(∑ i,H a i i)+D a= -lam*e a)
    (hcrit:∀ k,ef2CriticalContraction A H k= -ef2MatrixNormSq A*ef2TargetDot A n k):
    0<ef2CriticalGeneralLower A H D e n lam:=by
  obtain ⟨U,V,s,hUt,hU,hVt,hV,hs,hdiag⟩:=ef2_real_singular_frames A
  let E:=ef2MatrixNormSq A
  let A':=ef2RotateMatrix U V A
  let H':=ef2RotateHessian U V H
  let D':=ef2Rotate U D
  let e':=ef2Rotate U e
  let n':=ef2Rotate U n
  have hA':A'=Matrix.diagonal s:=(ef2_rotate_matrix_eq U V A).trans hdiag
  have hEdiag:E=s 0^2+s 1^2:=by
    have Hn:=ef2_matrix_norm_rotate hU hV A
    change ef2MatrixNormSq A'=E at Hn
    rw [hA'] at Hn
    simpa [ef2MatrixNormSq,Fin.sum_univ_two] using Hn.symm
  have hDet:A.det^2=s 0^2*s 1^2:=by
    have Hdet:=ef2_det_sq_rotate hU hV A
    change A'.det^2=A.det^2 at Hdet
    rw [hA',Matrix.det_diagonal,Fin.prod_univ_two,mul_pow] at Hdet
    exact Hdet.symm
  have hSym':∀ a i j,H' a i j=H' a j i:=ef2_rotate_hessian_symmetric U V H hSym
  have he':e' 0^2+e' 1^2=1:=by
    have he'' := ef2_rotate_sqnorm hU e
    change ∑a,(e' a)^2=∑a,(e a)^2 at he''
    rw [he,Fin.sum_univ_two] at he''
    exact he''
  have hn':n' 0^2+n' 1^2<1:=by
    have hn'' := ef2_rotate_sqnorm hU n
    change ∑a,(n' a)^2=∑a,(n a)^2 at hn''
    rw [Fin.sum_univ_two] at hn''
    exact hn''.trans_lt hn
  have hTrace'(a:Fin 2):(∑ i,H' a i i)+D' a= -lam*e' a:=by
    change (∑ i,ef2RotateHessian U V H a i i)+ef2Rotate U D a=_
    rw [ef2_rotate_hessian_trace U hV H a,rotate_add]
    simp_rw [htrace]
    simp [e',ef2Rotate,Fin.sum_univ_two]
    ring
  have hCrit'(k:Fin 2):ef2CriticalContraction A' H' k= -E*ef2TargetDot A' n' k:=by
    change ef2CriticalContraction (ef2RotateMatrix U V A) (ef2RotateHessian U V H) k=
      -E*ef2TargetDot (ef2RotateMatrix U V A) (ef2Rotate U n) k
    rw [ef2_critical_contraction_rotate hU hV A H k,ef2_target_dot_rotate hU V A n k]
    unfold ef2Rotate
    simp_rw [hcrit]
    simp [E,Fin.sum_univ_two]
    ring
  have hC0:s 0*H' 0 0 0+s 1*H' 1 0 1= -E*s 0*n' 0:=by
    have K:=hCrit' 0
    rw [hA'] at K
    simp [ef2CriticalContraction,ef2TargetDot,Fin.sum_univ_two] at K
    linarith only [K]
  have hC1:s 0*H' 0 0 1+s 1*H' 1 1 1= -E*s 1*n' 1:=by
    have K:=hCrit' 1
    rw [hA'] at K
    simp [ef2CriticalContraction,ef2TargetDot,Fin.sum_univ_two,hSym' 0 1 0] at K
    linarith only [K]
  have hNormEq:ef2HessianNormSq (H' 0 0 0) (H' 0 0 1) (H' 0 1 1) (D' 0)
      (H' 1 0 0) (H' 1 0 1) (H' 1 1 1) (D' 1)=ef2HessianTensorNormSq H D:=by
    rw [←ef2_hessian_tensor_norm_rotate hU hV H D]
    change _=ef2HessianTensorNormSq H' D'
    simp [ef2HessianNormSq,ef2HessianTensorNormSq,Fin.sum_univ_two,hSym' 0 1 0,hSym' 1 1 0]
    ring
  have hTargetNorm:(∑ k,(ef2TargetDot A n k)^2)=s 0^2*n' 0^2+s 1^2*n' 1^2:=by
    have K:=ef2_rotate_sqnorm hV (ef2TargetDot A n)
    have Hdot(k:Fin 2):ef2Rotate V (ef2TargetDot A n) k=ef2TargetDot A' n' k:=
      (ef2_target_dot_rotate hU V A n k).symm
    simp_rw [Hdot,hA'] at K
    simp [ef2TargetDot,Fin.sum_univ_two,mul_pow] at K
    simpa [ef2TargetDot,Fin.sum_univ_two,mul_pow] using K.symm
  have hDot:(∑ a,n a*e a)=n' 0*e' 0+n' 1*e' 1:=by
    have K:=ef2_rotate_dot hU n e
    change (∑a,n' a*e' a)=_ at K
    rw [Fin.sum_univ_two] at K
    exact K.symm
  have Hpos:=ef2_critical_hessian_log_positive (m₁:=s 0^2) (m₂:=s 1^2) (E:=E) (lam:=lam)
    (e₁:=e' 0) (e₂:=e' 1) (n₁:=n' 0) (n₂:=n' 1)
    (A₁:=H' 0 0 0) (B₁:=H' 0 0 1) (C₁:=H' 0 1 1) (D₁:=D' 0)
    (A₂:=H' 1 0 0) (B₂:=H' 1 0 1) (C₂:=H' 1 1 1) (D₂:=D' 1)
    (sq_nonneg _) (sq_nonneg _) hEdiag hE hlam he' hn'
    (by simpa only [Fin.sum_univ_two] using hTrace' 0)
    (by simpa only [Fin.sum_univ_two] using hTrace' 1)
    (by rwa [Real.sqrt_sq (hs 0),Real.sqrt_sq (hs 1)])
    (by rwa [Real.sqrt_sq (hs 0),Real.sqrt_sq (hs 1)])
  unfold ef2CriticalLogLower at Hpos
  rw [hNormEq] at Hpos
  unfold ef2CriticalGeneralLower
  change 0<2*ef2HessianTensorNormSq H D/E+2*A.det^2/E+4*lam-
    3*(∑ k,(ef2TargetDot A n k)^2)-2*lam*(∑ a,n a*e a)
  rw [hDet,hTargetNorm,hDot]
  convert Hpos using 1
  ring

end TruthMines.Results.KerrDeSitterUniqueness
end

module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepFactor
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.HaarCovariance
/-! # Rank lowering for the genuine row Gram form on the unipotent group -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem snoc_top_gram (u:Unitriangular n ℝ)(v:Fin n→ℝ):
    let A:=(u.snoc (u.actVec v)).toMatrix
    (A*Aᵀ).submatrix Fin.castSucc Fin.castSucc=
    (u.toMatrix*rankStepFactor v)*(u.toMatrix*rankStepFactor v)ᵀ:=by
  dsimp only
  let B:=u.toMatrix
  let R:=rankStepFactor v
  have E : ((u.snoc (u.actVec v)).toMatrix*(u.snoc (u.actVec v)).toMatrixᵀ).submatrix
      Fin.castSucc Fin.castSucc = B*Bᵀ+Matrix.vecMulVec (B*ᵥv) (B*ᵥv):=by
    ext i j
    change (∑k:Fin (n+1),(u.snoc (u.actVec v)) i.castSucc k*(u.snoc (u.actVec v)) j.castSucc k)=_
    rw [Fin.sum_univ_castSucc]
    simp only [Unitriangular.snoc_cast,Unitriangular.snoc_last]
    rfl
  rw [E]
  change B*Bᵀ+Matrix.vecMulVec (B*ᵥv) (B*ᵥv)=(B*R)*(B*R)ᵀ
  rw [Matrix.transpose_mul]
  have F:(B*R)*(Rᵀ*Bᵀ)=(B*(R*Rᵀ))*Bᵀ:=by simp only [Matrix.mul_assoc]
  rw [F,show R*Rᵀ=1+Matrix.vecMulVec v v from rankStepFactor_gram v,
    Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]

/-- The new diagonal of the triangular Gram factor, with its genuine
positive units. -/
def rankStepDiagonal (v:Fin n→ℝ)(i:Fin n):ℝˣ :=
  Units.mk0 (rankStepFactor v i i) (by
    rw [rankStepFactor_diag]
    exact (div_pos (Real.sqrt_pos.mpr (tailSquare_pos _ _))
      (Real.sqrt_pos.mpr (tailSquare_pos _ _))).ne')

/-- The remaining upper-unitriangular factor after division by the diagonal. -/
def rankStepUpper (v:Fin n→ℝ):Unitriangular n ℝ where
  toMatrix:=Matrix.of fun i j=>(rankStepDiagonal v i :ℝ)⁻¹*rankStepFactor v i j
  diag_one i:=inv_mul_cancel₀ (rankStepDiagonal v i).ne_zero
  below_diag_zero:=fun {i j} h=>by
    change (rankStepDiagonal v i:ℝ)⁻¹*rankStepFactor v i j=0
    rw [rankStepFactor_upper v h,mul_zero]

theorem rankStep_diag_mul_upper (v:Fin n→ℝ):
    (Gn.diag (rankStepDiagonal v)).val*(rankStepUpper v).toMatrix=rankStepFactor v:=by
  ext i j
  rw [Gn.val_diag,Matrix.diagonal_mul]
  change (rankStepDiagonal v i:ℝ)*((rankStepDiagonal v i:ℝ)⁻¹*rankStepFactor v i j)=_
  rw [←mul_assoc,mul_inv_cancel₀ (rankStepDiagonal v i).ne_zero,one_mul]

private theorem val_longestUnipotentEquiv (u:Unitriangular n ℝ):
    ((longestUnipotentEquiv n ℝ) u).val.val=u.toMatrix:=rfl

/-- Right multiplication of a unipotent matrix by a positive diagonal
followed by left normalization rescales its individual strict upper entries. -/
def rescaleEntries (d:Fin n→ℝˣ)(x:UpperCoordinates n):UpperCoordinates n:=
  fun p=>(d p.val.2:ℝ)/(d p.val.1:ℝ)*x p

theorem rescaleEntries_group (d:Fin n→ℝˣ)(x:UpperCoordinates n):
    (rootChart n (rescaleEntries d x)).val=(Gn.diag d)⁻¹*(rootChart n x).val*Gn.diag d:=by
  have E : (Gn.diag d)⁻¹=(Gn.diag d⁻¹):=(map_inv _ d).symm
  have Ei : Gn.diag d=(Gn.diag d⁻¹)⁻¹:=by rw [map_inv,inv_inv]
  apply Units.ext
  ext i j
  change ((Unitriangular.ofUpper (rescaleEntries d x)).toMatrix) i j=_
  rw [E,show Gn.diag d=(Gn.diag d⁻¹)⁻¹ from Ei,Gn.diag_conj]
  change (Unitriangular.ofUpper (rescaleEntries d x)) i j=
    (((d⁻¹ i/d⁻¹ j:ℝˣ):ℝ))*(Unitriangular.ofUpper x) i j
  by_cases h:i<j
  · rw [Unitriangular.ofUpper_apply _ h,Unitriangular.ofUpper_apply _ h]
    simp [rescaleEntries,div_eq_mul_inv,mul_comm]
  · by_cases eq:i=j
    · subst j
      simp
    · simp [Unitriangular.ofUpper,h,eq]

/-- The new genuine rank-n root coordinates in the rank-(n+1) Jacquet
integral after its last-column substitution. -/
def rankStepCoordinates (v:Fin n→ℝ)(x:UpperCoordinates n):UpperCoordinates n:=
  coordinateRight ((longestUnipotentEquiv n ℝ) (rankStepUpper v))
    (rescaleEntries (rankStepDiagonal v) x)

theorem rankStep_matrix (v:Fin n→ℝ)(x:UpperCoordinates n):
    (rootChart n x).val.val*rankStepFactor v=
    (Gn.diag (rankStepDiagonal v)).val*(rootChart n (rankStepCoordinates v x)).val.val:=by
  let d:=rankStepDiagonal v
  let D:=Gn.diag d
  let g:=(rootChart n x).val
  let h:=((longestUnipotentEquiv n ℝ) (rankStepUpper v)).val
  have eg:D*(D⁻¹*g*D*h)=g*D*h:=by group
  unfold rankStepCoordinates
  rw [rootChart_coordinateRight]
  change g.val*rankStepFactor v=D.val*((rootChart n (rescaleEntries d x)).val*h).val
  rw [rescaleEntries_group]
  change g.val*rankStepFactor v=(D*(D⁻¹*g*D*h)).val
  rw [eg,Units.val_mul,Units.val_mul,Matrix.mul_assoc]
  change g.val*rankStepFactor v=g.val*((Gn.diag (rankStepDiagonal v)).val*(rankStepUpper v).toMatrix)
  rw [rankStep_diag_mul_upper]

def rootJacobian (d:Fin n→ℝˣ):ℝ:=∏p:Unitriangular.UpperIndex n,(d p.val.2:ℝ)/(d p.val.1:ℝ)
theorem rootJacobian_ne_zero (d:Fin n→ℝˣ):rootJacobian d≠0:=by
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  exact div_ne_zero (d _).ne_zero (d _).ne_zero

theorem measurable_rescaleEntries (d:Fin n→ℝˣ):Measurable (rescaleEntries d):=by
  unfold rescaleEntries;fun_prop

theorem map_rescaleEntries (d:Fin n→ℝˣ):
    Measure.map (rescaleEntries d) volume=ENNReal.ofReal |(rootJacobian d)⁻¹| • volume:=by
  classical
  let A:Matrix (Unitriangular.UpperIndex n) (Unitriangular.UpperIndex n) ℝ:=
    Matrix.diagonal fun p=>(d p.val.2:ℝ)/(d p.val.1:ℝ)
  have hc:rescaleEntries d=Matrix.toLin' A:=by
    funext x p
    simp [rescaleEntries,A,Matrix.mulVec_diagonal]
  have hd:A.det=rootJacobian d:=Matrix.det_diagonal
  rw [hc,Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hd];exact rootJacobian_ne_zero d),hd]

/-- Exact Jacobian of the change of free rank-n entries; the subsequent
unipotent translation changes no Haar factor. -/
theorem map_rankStepCoordinates (v:Fin n→ℝ):
    Measure.map (rankStepCoordinates v) volume=
      ENNReal.ofReal |(rootJacobian (rankStepDiagonal v))⁻¹| • volume:=by
  let d:=rankStepDiagonal v
  let u:=(longestUnipotentEquiv n ℝ) (rankStepUpper v)
  have er:rankStepCoordinates v=coordinateRight u ∘ rescaleEntries d:=rfl
  rw [er,←Measure.map_map (coordinateRight_preserves_volume u).measurable (measurable_rescaleEntries d),
    map_rescaleEntries,Measure.map_smul,(coordinateRight_preserves_volume u).map_eq]
  exact (coordinateRight_preserves_volume u).measurable.aemeasurable

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.snoc_top_gram
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rankStep_matrix
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.map_rankStepCoordinates

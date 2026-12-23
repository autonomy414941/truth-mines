module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementRectangle
/-! # The actual rectangular test function in Godement coordinates

The product of scalar row Gaussians is the ordinary Gaussian of the
rectangular matrix. The square part of the rectangular multiplier is
an actual invertible matrix, not independent flags or radial variables. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def godementRowTriangle (p:GodementRows n):Matrix (Fin n) (Fin n) ℝ:=
  fun i j=>prefixCoefficients i (p i).2 (Real.exp (p i).1) j

theorem godementRowTriangle_det (p:GodementRows n):
    (godementRowTriangle p).det=∏i,Real.exp (p i).1:=by
  have hu:(godementRowTriangle p)ᵀ.IsUpperTriangular:=by
    intro i j hj
    change prefixCoefficients j _ _ i=0
    have h:¬i.val<j.val:=by change j.val < i.val at hj;omega
    rw [prefixCoefficients,dite_eq_right h,ite_eq_right (show i≠j from hj.ne')]
  rw [←Matrix.det_transpose,Matrix.det_of_isUpperTriangular hu]
  apply Finset.prod_congr rfl
  intro i _
  change prefixCoefficients i _ _ i=_
  rw [prefixCoefficients,dite_eq_right (lt_irrefl i.val),ite_eq_left rfl]

def godementRowGroup (p:GodementRows n):Gn n ℝ:=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (godementRowTriangle p) (by
    rw [godementRowTriangle_det];exact (Finset.prod_pos (fun i _=>Real.exp_pos (p i).1)).ne')

/-- Logarithmic diagonal powers separated from the ordinary rectangular Gaussian. -/
def godementRowWeight (a:Fin (n+1)→ℂ)(p:GodementRows n):ℂ:=
  ∏i:Fin n,Complex.exp (((p i).1:ℂ)*godementNu a i)

def leadingRows {κ:Type*}(A:Matrix (Fin (n+1)) κ ℝ):Matrix (Fin n) κ ℝ:=
  A.submatrix Fin.castSucc id

private theorem prefix_dot (M:Gn (n+1) ℝ)(p:GodementRows n)(i:Fin n)(j:Fin (n+1)):
    (prefixCoefficients i.castSucc (p i).2 (Real.exp (p i).1) ᵥ* M.val) j=
      ((godementRowGroup p).val*leadingRows M.val) i j:=by
  change (∑k:Fin (n+1),prefixCoefficients i.castSucc (p i).2 (Real.exp (p i).1) k*M.val k j)=
    ∑k:Fin n,prefixCoefficients i (p i).2 (Real.exp (p i).1) k*M.val k.castSucc j
  rw [Fin.sum_univ_castSucc]
  have h:prefixCoefficients i.castSucc (p i).2 (Real.exp (p i).1) (Fin.last n)=0:=by
    unfold prefixCoefficients
    simp only [Fin.val_last,Fin.val_castSucc,dite_eq_right (Nat.not_lt.mpr i.isLt.le),
      ite_eq_right (Fin.castSucc_lt_last i).ne']
  rw [h,zero_mul,add_zero]
  apply Finset.sum_congr rfl
  intro k _
  have hx : prefixCoefficients i.castSucc (p i).2 (Real.exp (p i).1) k.castSucc=
      prefixCoefficients i (p i).2 (Real.exp (p i).1) k:=by
    unfold prefixCoefficients
    simp only [Fin.val_castSucc,Fin.castSucc_inj]
  rw [hx]

theorem godementSectionKernel_matrix (M:Gn (n+1) ℝ)(a:Fin (n+1)→ℂ)(p:GodementRows n):
    godementSectionKernel M a p=godementRowWeight a p*
      GodementJacquet.rectangularGaussian ((godementRowGroup p).val*leadingRows M.val):=by
  unfold godementSectionKernel godementRowWeight originalGodementRow
  rw [GodementJacquet.rectangularGaussian_rows]
  simp_rw [prefix_dot M p]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [←Complex.ofReal_prod,←Real.exp_sum,Finset.mul_sum]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end

module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.HeatKernel
public import Mathlib.LinearAlgebra.Matrix.Notation
/-! # The first nontrivial Jacquet integral on the actual real matrices -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining TruthMines.Core.NumberTheory.Automorphic.Whittaker
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
@[simp] theorem flagVolume_empty (g:Gn n ℝ):flagVolume ∅ g=1:=by
  simp [flagVolume,Matrix.det_isEmpty]

theorem flagVolume_univ (g:Gn n ℝ):flagVolume Finset.univ g=|g.val.det|:=by
  let e:(↑(Finset.univ:Finset (Fin n))) ≃ Fin n:=
    {toFun:=Subtype.val,invFun:=fun i=>⟨i,Finset.mem_univ i⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  unfold flagVolume
  change Real.sqrt ((g.val*g.valᵀ).submatrix e e).det=_
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_mul,Matrix.det_transpose,
    ←sq,Real.sqrt_sq_eq_abs]

theorem flagVolume_singleton (i:Fin n)(g:Gn n ℝ):
    flagVolume {i} g=Real.sqrt (∑j,(g.val i j)^2):=by
  let : Unique (↑({i}:Finset (Fin n))):=
    {default:=⟨i,by simp⟩,uniq:=fun x=>Subtype.ext (Finset.mem_singleton.mp x.2)}
  unfold flagVolume
  rw [Matrix.det_unique]
  change Real.sqrt (∑j,g.val i j*g.val i j)=_
  simp only [sq]

def twoRoot : Unitriangular.UpperIndex 2:=⟨(0,1),by decide⟩
theorem equal_twoRoot (i:Unitriangular.UpperIndex 2):i=twoRoot:=by
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    have A:=i.2
    have B:=i.val.2.isLt
    change i.val.1.val=0;omega
  · apply Fin.ext
    have A:=i.2
    have B:=i.val.2.isLt
    change i.val.2.val=1;omega
instance uniqueTwoRoot:Unique (Unitriangular.UpperIndex 2):=⟨⟨twoRoot⟩,equal_twoRoot⟩

def diagTwo (t:ℝ)(ht:0<t):Gn 2 ℝ:=Gn.diag ![Units.mk0 t ht.ne',1]
private theorem twoChartMatrix (x:UpperCoordinates 2):
    (rootChart 2 x).val.val=!![1,x twoRoot;0,1]:=by
  ext i j
  change (Unitriangular.ofUpper x) i j=_
  fin_cases i <;> fin_cases j <;> simp [Unitriangular.ofUpper,twoRoot,Matrix.of_apply]

private theorem twoJacquetMatrix (t:ℝ)(ht:0<t)(x:UpperCoordinates 2):
    (Gn.w0 2 ℝ*(rootChart 2 x).val*diagTwo t ht).val=!![0,1;t,x twoRoot]:=by
  rw [Units.val_mul,Units.val_mul,twoChartMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Gn.w0,Gn.perm_mul,diagTwo,Gn.val_diag,Matrix.mul_diagonal,Fin.revPerm,
      Matrix.of_apply]

private theorem two_generic (x:UpperCoordinates 2):
    realGenericCharacter 2 (rootChart 2 x)=Real.fourierChar (x twoRoot):=by
  let h:IsSimpleRoot (0:Fin 2) 1:=by decide
  have hu:rootChart 2 x=Genericity.upperUnipotentRoot h.lt (x twoRoot):=by
    apply (rootChart 2).symm.injective
    ext p
    rw [Equiv.symm_apply_apply,equal_twoRoot p,rootChart_symm_entry]
    change x twoRoot=Matrix.transvection (0:Fin 2) 1 (x twoRoot) 0 1
    simp [Matrix.transvection]
  rw [hu,realGenericCharacter_root h]

private theorem two_coordinates (t:ℝ)(ht:0<t)(x:UpperCoordinates 2):
    let g:=Gn.w0 2 ℝ*(rootChart 2 x).val*diagTwo t ht
    let r:=Real.sqrt (t^2+(x twoRoot)^2)
    diagonalCoordinate g 0=t/r ∧ diagonalCoordinate g 1=r:=by
  let g:=Gn.w0 2 ℝ*(rootChart 2 x).val*diagTwo t ht
  have row:flagVolume {1} g=Real.sqrt (t^2+(x twoRoot)^2):=by
    rw [flagVolume_singleton,show g.val=_ from twoJacquetMatrix t ht x,Fin.sum_univ_two]
    rfl
  have full:flagVolume Finset.univ g=t:=by
    rw [flagVolume_univ,show g.val=_ from twoJacquetMatrix t ht x,Matrix.det_fin_two_of]
    simp [abs_of_pos ht]
  have s₀:Finset.Ici (0:Fin 2)=Finset.univ:=by decide
  have s₁:Finset.Ioi (0:Fin 2)={1}:=by decide
  have s₂:Finset.Ici (1:Fin 2)={1}:=by decide
  have s₃:Finset.Ioi (1:Fin 2)=∅:=by decide
  change diagonalCoordinate g 0=_ ∧ diagonalCoordinate g 1=_
  simp only [diagonalCoordinate,s₀,s₁,s₂,s₃,full,row,flagVolume_empty,div_one,and_self]

def rankTwoExponent (a:Fin 2→ℂ):ℂ:=(1+a 0-a 1)/2

private theorem twoSection (a:Fin 2→ℂ)(t:ℝ)(ht:0<t)(x:UpperCoordinates 2):
    sphericalVector a (Gn.w0 2 ℝ*(rootChart 2 x).val*diagTwo t ht)=
      (t:ℂ)^(a 0+1/2)*((t^2+(x twoRoot)^2:ℝ):ℂ)^(-rankTwoExponent a):=by
  let r:=Real.sqrt (t^2+(x twoRoot)^2)
  have hr:0<r:=Real.sqrt_pos.mpr (by positivity)
  have h₀:rootShift (0:Fin 2)=1/2:=by norm_num [rootShift]
  have h₁:rootShift (1:Fin 2)=-(1/2):=by norm_num [rootShift]
  have H:=two_coordinates t ht x
  unfold sphericalVector
  rw [Fin.prod_univ_two,H.1,H.2,h₀,h₁,Complex.ofReal_div,Complex.div_cpow_ofReal_nonneg ht.le hr.le]
  change (t:ℂ)^_/(r:ℂ)^_*(r:ℂ)^_ = _
  have nz:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hr.ne'
  rw [div_eq_mul_inv,←Complex.cpow_neg,mul_assoc,←Complex.cpow_add _ _ nz]
  congr 1
  change ((Real.sqrt (t^2+(x twoRoot)^2):ℝ):ℂ)^_ = _
  rw [Real.sqrt_eq_rpow,←Complex.cpow_mul_ofReal_nonneg (by positivity)]
  congr 1
  unfold rankTwoExponent
  push_cast
  ring

theorem jacquetIntegrand_rankTwo (a:Fin 2→ℂ)(t:ℝ)(ht:0<t)(x:UpperCoordinates 2):
    jacquetIntegrand a (diagTwo t ht) x=(t:ℂ)^(a 0+1/2)*
    ((t^2+(x twoRoot)^2:ℝ):ℂ)^(-rankTwoExponent a)*(Real.fourierChar (-(x twoRoot)):ℂ):=by
  unfold jacquetIntegrand
  rw [twoSection a t ht x,two_generic,AddChar.map_neg_eq_inv]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.jacquetIntegrand_rankTwo

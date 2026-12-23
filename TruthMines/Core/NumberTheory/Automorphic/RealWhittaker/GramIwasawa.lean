module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Order.Interval.Finset.Fin
/-! # The genuine real spherical inducing vector, via positive flag volumes

Trailing row volumes of an invertible real matrix recover the positive
diagonal in its Iwasawa decomposition. These formulas define a right
orthogonal-invariant, upper-Borel equivariant section on the actual group,
without selecting a discontinuous orthogonal factor. -/
@[expose] public section
noncomputable section
open Set Matrix BigOperators
open scoped Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}
local notation "Ix" => Fin n
local notation "Mat" => Matrix Ix Ix ℝ
local notation "GL" => Matrix.GeneralLinearGroup Ix ℝ

private def rows (s:Finset Ix)(A:Mat):Matrix s Ix ℝ:= A.submatrix Subtype.val id
private def square (s:Finset Ix)(A:Mat):Matrix s s ℝ:=A.submatrix Subtype.val Subtype.val
private theorem gram_rows (s:Finset Ix)(A:Mat):
    rows s A*(rows s A)ᵀ=(A*Aᵀ).submatrix Subtype.val Subtype.val:=by
  ext i j;rfl

def flagVolume (s:Finset Ix)(g:GL):ℝ:=Real.sqrt (((g:Mat)*(g:Mat)ᵀ).submatrix (fun i:s=>i.val) (fun i:s=>i.val)).det

theorem flagVolume_pos (s:Finset Ix)(g:GL):0<flagVolume s g:=by
  have p:((g:Mat)*(g:Mat)ᴴ).PosDef:=Matrix.PosDef.mul_conjTranspose_self _
    (Matrix.vecMul_injective_iff_isUnit.mpr g.isUnit)
  have q:((g:Mat)*(g:Mat)ᵀ).PosDef:=by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using p
  unfold flagVolume
  exact Real.sqrt_pos.mpr (q.submatrix (e:=((↑):s→Ix)) Subtype.val_injective).det_pos

@[simp] theorem flagVolume_one (s:Finset Ix):flagVolume s (1:GL)=1:=by
  have e:(1:Mat).submatrix (fun i:s=>i.val) (fun i:s=>i.val)=1:=by
    ext i j
    change (1:Mat) i.val j.val=(1:Matrix s s ℝ) i j
    by_cases h:i=j
    · subst j;simp
    · rw [Matrix.one_apply_ne (fun hh=>h (Subtype.ext hh)),Matrix.one_apply_ne h]
  unfold flagVolume
  simp only [Units.val_one,Matrix.transpose_one,Matrix.one_mul,e,Matrix.det_one,Real.sqrt_one]

theorem flagVolume_right_orthogonal (s:Finset Ix)(g k:GL)
    (hk:(k:Mat)∈Matrix.orthogonalGroup Ix ℝ):flagVolume s (g*k)=flagVolume s g:=by
  have ort:(k:Mat)*(k:Mat)ᵀ=1:=(Matrix.mem_orthogonalGroup_iff Ix ℝ).mp hk
  have eq:((g*k:GL):Mat)*((g*k:GL):Mat)ᵀ=(g:Mat)*(g:Mat)ᵀ:=by
    change ((g:Mat)*(k:Mat))*((g:Mat)*(k:Mat))ᵀ=_
    rw [Matrix.transpose_mul]
    calc
      _=(g:Mat)*((k:Mat)*(k:Mat)ᵀ)*(g:Mat)ᵀ:=by simp only [Matrix.mul_assoc]
      _=_:=by rw [ort,Matrix.mul_one]
  unfold flagVolume;rw [eq]

private theorem rows_upper_mul (s:Finset Ix)(hs:IsUpperSet (s:Set Ix))(B A:Mat)
    (upper:B.IsUpperTriangular):rows s (B*A)=square s B*rows s A:=by
  classical
  ext i j
  let f : Ix→ℝ := fun k=>B i.val k*A k j
  change (∑k:Ix,f k)=∑k:s,f k.val
  calc
    _=∑k∈s,f k:=by
      apply (Finset.sum_subset s.subset_univ ?_).symm
      intro k _ hk
      have hki : k < i.val := lt_of_not_ge (fun hle=>hk (hs hle i.2))
      dsimp [f];rw [upper hki,zero_mul]
    _=_:=(Finset.sum_coe_sort s f).symm

theorem flagVolume_left_upper (s:Finset Ix)(hs:IsUpperSet (s:Set Ix))(b g:GL)
    (upper:(b:Mat).IsUpperTriangular):
    flagVolume s (b*g)=|∏k∈s,(b:Mat) k k| * flagVolume s g:=by
  classical
  let B:=square s (b:Mat)
  let A:=rows s (g:Mat)
  have subtri:B.IsUpperTriangular:=fun _ _ h=>upper h
  have detB:B.det=∏k∈s,(b:Mat) k k:=by
    rw [Matrix.det_of_isUpperTriangular subtri]
    exact Finset.prod_coe_sort s (fun i=>(b:Mat) i i)
  have eq:rows s ((b*g:GL):Mat)=B*A:=rows_upper_mul s hs _ _ upper
  unfold flagVolume
  rw [←gram_rows s ((b*g:GL):Mat),←gram_rows s (g:Mat)]
  change Real.sqrt (rows s ((b*g:GL):Mat)*(rows s ((b*g:GL):Mat))ᵀ).det=
    |∏k∈s,(b:Mat) k k| * Real.sqrt (A*Aᵀ).det
  rw [eq,Matrix.transpose_mul]
  have ma:(B*A)*(Aᵀ*Bᵀ)=B*(A*Aᵀ)*Bᵀ:=by simp only [Matrix.mul_assoc]
  rw [ma,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  rw [show B.det*(A*Aᵀ).det*B.det=B.det^2*(A*Aᵀ).det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,detB]

def diagonalCoordinate (g:GL)(i:Ix):ℝ:=flagVolume (Finset.Ici i) g/flagVolume (Finset.Ioi i) g
theorem diagonalCoordinate_pos (g:GL)(i:Ix):0<diagonalCoordinate g i:=
  div_pos (flagVolume_pos _ _) (flagVolume_pos _ _)
@[simp] theorem diagonalCoordinate_one (i:Ix):diagonalCoordinate (1:GL) i=1:=by simp [diagonalCoordinate]
theorem diagonalCoordinate_upper (b g:GL)(upper:(b:Mat).IsUpperTriangular)(i:Ix):
    diagonalCoordinate (b*g) i=|(b:Mat) i i| * diagonalCoordinate g i:=by
  classical
  have weak:IsUpperSet (Finset.Ici i:Set Ix):=by rw [Finset.coe_Ici];exact isUpperSet_Ici i
  have strict:IsUpperSet (Finset.Ioi i:Set Ix):=by rw [Finset.coe_Ioi];exact isUpperSet_Ioi i
  have se:Finset.Ici i=insert i (Finset.Ioi i):=by
    ext x;simp only [Finset.mem_Ici,Finset.mem_insert,Finset.mem_Ioi];omega
  have prod:(∏j∈Finset.Ici i,(b:Mat) j j)=(b:Mat) i i*∏j∈Finset.Ioi i,(b:Mat) j j:=by
    rw [se,Finset.prod_insert (by simp)]
  have nz:|∏j∈Finset.Ioi i,(b:Mat) j j|≠0:=by
    intro z
    have p:=flagVolume_pos (Finset.Ioi i) (b*g)
    rw [flagVolume_left_upper _ strict _ _ upper,z,zero_mul] at p;exact lt_irrefl _ p
  unfold diagonalCoordinate
  rw [flagVolume_left_upper _ weak _ _ upper,flagVolume_left_upper _ strict _ _ upper,prod,abs_mul]
  field_simp

/-- Half the sum of the positive roots at coordinate i (indexed starting from zero). -/
def rootShift (i:Ix):ℂ:=((n:ℂ)-1)/2-(i.val:ℂ)

def sphericalVector (a:Ix→ℂ)(g:GL):ℂ:=
  ∏i:Ix,(diagonalCoordinate g i:ℂ)^(a i+rootShift i)
@[simp] theorem sphericalVector_one (a:Ix→ℂ):sphericalVector a (1:GL)=1:=by simp [sphericalVector]

theorem sphericalVector_right_orthogonal (a:Ix→ℂ)(g k:GL)(hk:(k:Mat)∈Matrix.orthogonalGroup Ix ℝ):
    sphericalVector a (g*k)=sphericalVector a g:=by
  unfold sphericalVector diagonalCoordinate
  simp only [flagVolume_right_orthogonal _ g k hk]

theorem sphericalVector_left_upper (a:Ix→ℂ)(b g:GL)(upper:(b:Mat).IsUpperTriangular):
    sphericalVector a (b*g)=(∏i:Ix,((|(b:Mat) i i|:ℝ):ℂ)^(a i+rootShift i))*sphericalVector a g:=by
  unfold sphericalVector
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [diagonalCoordinate_upper _ _ upper]
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (diagonalCoordinate_pos _ _).le _
end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.flagVolume_pos
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.sphericalVector_left_upper
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.sphericalVector_right_orthogonal

module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepRows
/-! # Long-Weyl flag coordinates under exact rank lowering

Leading row Gram determinants of an upper unipotent matrix give the trailing
flags of its product with the long Weyl element. This gives the genuine
Iwasawa coordinates in all dimensions after removal of the last column. -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n m k:ℕ}

/-- Volume of the parallelepiped formed by the first (k) rows. -/
def prefixVolume (A:Matrix (Fin n) (Fin m) ℝ)(k:ℕ)(hk:k≤n):ℝ:=
  Real.sqrt (((A*Aᵀ).submatrix (Fin.castLE hk) (Fin.castLE hk)).det)

def revPrefix (n k:ℕ):Finset (Fin n):=Finset.univ.filter fun i=>i.rev.val<k

private def revPrefixEquiv (h:k≤n):Fin k ≃ ↥(revPrefix n k) where
  toFun i:=⟨(i.castLE h).rev,by
    simp only [revPrefix,Finset.mem_filter,Finset.mem_univ,true_and,Fin.rev_rev];exact i.isLt⟩
  invFun i:=⟨i.val.rev.val,by simpa [revPrefix] using i.prop⟩
  left_inv i:=by ext;simp
  right_inv i:=by
    apply Subtype.ext
    change (⟨i.val.rev.val,_⟩:Fin n).rev=i.val
    exact Fin.rev_rev _

private theorem longWeyl_gram (g:Gn n ℝ)(i j:Fin n):
    ((Gn.w0 n ℝ*g).val*(Gn.w0 n ℝ*g).valᵀ) i j=(g.val*g.valᵀ) i.rev j.rev:=by
  have E (p l:Fin n):(Gn.w0 n ℝ*g).val p l=g.val p.rev l:=by
    rw [Units.val_mul,Gn.w0,Gn.perm_mul];rfl
  simp only [Matrix.mul_apply,Matrix.transpose_apply,E]

theorem flagVolume_longWeyl_prefix (g:Gn n ℝ)(h:k≤n):
    flagVolume (revPrefix n k) (Gn.w0 n ℝ*g)=prefixVolume g.val k h:=by
  let e:=revPrefixEquiv h
  let B:=((Gn.w0 n ℝ*g).val*(Gn.w0 n ℝ*g).valᵀ).submatrix
    (fun i:↥(revPrefix n k)=>i.val) (fun i:↥(revPrefix n k)=>i.val)
  have eq:B.submatrix e e=(g.val*g.valᵀ).submatrix (Fin.castLE h) (Fin.castLE h):=by
    ext i j
    change ((Gn.w0 n ℝ*g).val*(Gn.w0 n ℝ*g).valᵀ) (i.castLE h).rev (j.castLE h).rev=_
    rw [longWeyl_gram,Fin.rev_rev,Fin.rev_rev];rfl
  change Real.sqrt B.det=_
  rw [←Matrix.det_submatrix_equiv_self e B,eq]
  rfl

theorem diagonalCoordinate_longWeyl_prefix (g:Gn n ℝ)(i:Fin n):
    diagonalCoordinate (Gn.w0 n ℝ*g) i.rev=
      prefixVolume g.val (i.val+1) i.isLt/prefixVolume g.val i.val (Nat.le_of_lt i.isLt):=by
  have inc:Finset.Ici i.rev=revPrefix n (i.val+1):=by
    ext j
    simp only [Finset.mem_Ici,revPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
    exact (Fin.rev_le_iff (i:=i) (j:=j)).trans Nat.lt_succ_iff.symm
  have exc:Finset.Ioi i.rev=revPrefix n i.val:=by
    ext j
    simp only [Finset.mem_Ioi,revPrefix,Finset.mem_filter,Finset.mem_univ,true_and]
    exact Fin.rev_lt_iff
  rw [diagonalCoordinate,inc,exc,flagVolume_longWeyl_prefix g i.isLt,
    flagVolume_longWeyl_prefix g (Nat.le_of_lt i.isLt)]

theorem prefixVolume_rankStep (x:UpperCoordinates n)(v:Fin n→ℝ)(h:k≤n):
    prefixVolume (((Unitriangular.ofUpper x).snoc ((Unitriangular.ofUpper x).actVec v)).toMatrix)
      k (Nat.le_succ_of_le h)=
    prefixVolume (Gn.diag (rankStepDiagonal v)*(rootChart n (rankStepCoordinates v x)).val).val k h:=by
  let u:=Unitriangular.ofUpper x
  let A:=(u.snoc (u.actVec v)).toMatrix
  let B:=(Gn.diag (rankStepDiagonal v)*(rootChart n (rankStepCoordinates v x)).val).val
  have H:(A*Aᵀ).submatrix Fin.castSucc Fin.castSucc=B*Bᵀ:=by
    rw [show (A*Aᵀ).submatrix Fin.castSucc Fin.castSucc=_ from snoc_top_gram u v]
    change ((rootChart n x).val.val*rankStepFactor v)*((rootChart n x).val.val*rankStepFactor v)ᵀ=_
    rw [rankStep_matrix];rfl
  unfold prefixVolume
  apply congrArg Real.sqrt;apply congrArg Matrix.det
  ext i j
  exact congrFun (congrFun H (i.castLE h)) (j.castLE h)

private theorem longWeyl_diagonal (d:Fin n→ℝˣ):
    Gn.w0 n ℝ*Gn.diag d=Gn.diag (fun i=>d i.rev)*Gn.w0 n ℝ:=by
  apply Units.ext
  ext i j
  simp only [Units.val_mul,Gn.w0,Gn.perm_mul,Gn.mul_perm,Gn.val_diag,
    Fin.revPerm_symm,Fin.revPerm_apply]
  by_cases h:i.rev=j
  · subst j;simp
  · have h':i≠j.rev:=fun e=>h (by rw [e,Fin.rev_rev])
    simp [Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ h']

theorem diagonalCoordinate_rankStep (x:UpperCoordinates n)(v:Fin n→ℝ)(i:Fin n):
    let u:=Unitriangular.ofUpper x
    let big:=((longestUnipotentEquiv (n+1) ℝ) (u.snoc (u.actVec v))).val
    diagonalCoordinate (Gn.w0 (n+1) ℝ*big) i.castSucc.rev=
      (rankStepDiagonal v i:ℝ)*
        diagonalCoordinate (Gn.w0 n ℝ*(rootChart n (rankStepCoordinates v x)).val) i.rev:=by
  dsimp only
  let u:=Unitriangular.ofUpper x
  let big:=((longestUnipotentEquiv (n+1) ℝ) (u.snoc (u.actVec v))).val
  let d:=rankStepDiagonal v
  let b:=Gn.diag (fun j=>d j.rev)
  let g:=(rootChart n (rankStepCoordinates v x)).val
  have H:diagonalCoordinate (Gn.w0 (n+1) ℝ*big) i.castSucc.rev=
      diagonalCoordinate (Gn.w0 n ℝ*(Gn.diag d*g)) i.rev:=by
    rw [diagonalCoordinate_longWeyl_prefix,diagonalCoordinate_longWeyl_prefix]
    exact congrArg₂ (fun x y:ℝ=>x/y) (prefixVolume_rankStep x v i.isLt)
      (prefixVolume_rankStep x v i.isLt.le)
  rw [H,←mul_assoc,longWeyl_diagonal,mul_assoc]
  have tri:b.val.IsUpperTriangular:=by
    intro p q hp;change (Gn.diag _).val _ _=0
    rw [Gn.val_diag];exact Matrix.diagonal_apply_ne _ (ne_of_gt (show q<p from hp))
  rw [diagonalCoordinate_upper b _ tri]
  change |(Gn.diag (fun j=>d j.rev)).val i.rev i.rev| * _ = _
  rw [Gn.val_diag,Matrix.diagonal_apply_eq,Fin.rev_rev]
  have hp:0<(d i:ℝ):=by
    change 0<rankStepFactor v i i
    rw [rankStepFactor_diag];exact div_pos (Real.sqrt_pos.mpr (tailSquare_pos _ _))
      (Real.sqrt_pos.mpr (tailSquare_pos _ _))
  rw [abs_of_pos hp]

theorem rankStepDiagonal_pos (v:Fin n→ℝ)(i:Fin n):0<(rankStepDiagonal v i:ℝ):=by
  change 0<rankStepFactor v i i
  rw [rankStepFactor_diag]
  exact div_pos (Real.sqrt_pos.mpr (tailSquare_pos _ _)) (Real.sqrt_pos.mpr (tailSquare_pos _ _))

theorem prefixVolume_full (A:Matrix (Fin n) (Fin n) ℝ):prefixVolume A n le_rfl=|A.det|:=by
  change Real.sqrt (A*Aᵀ).det=_
  rw [Matrix.det_mul,Matrix.det_transpose,←sq,Real.sqrt_sq_eq_abs]

private theorem unitriangular_det (u:Unitriangular n ℝ):u.toMatrix.det=1:=by
  have h:u.toMatrix.IsUpperTriangular:=fun _ _ h=>u.below_diag_zero h
  rw [Matrix.det_of_isUpperTriangular h]
  simp

/-- The first Iwasawa coordinate not inherited from the lower rank is the
inverse product of the positive diagonal coordinates of the column factor. -/
theorem diagonalCoordinate_rankStep_zero (x:UpperCoordinates n)(v:Fin n→ℝ):
    let u:=Unitriangular.ofUpper x
    let big:=((longestUnipotentEquiv (n+1) ℝ) (u.snoc (u.actVec v))).val
    diagonalCoordinate (Gn.w0 (n+1) ℝ*big) (Fin.last n).rev=
      (∏i,(rankStepDiagonal v i:ℝ))⁻¹:=by
  dsimp only
  let u:=Unitriangular.ofUpper x
  let U:=u.snoc (u.actVec v)
  let d:=rankStepDiagonal v
  let z:=rankStepCoordinates v x
  have H:(Gn.diag d*(rootChart n z).val).val.det=∏i,(d i:ℝ):=by
    rw [Units.val_mul,Matrix.det_mul,Gn.val_diag,Matrix.det_diagonal]
    change _*(Unitriangular.ofUpper z).toMatrix.det=_
    rw [unitriangular_det,mul_one]
  rw [diagonalCoordinate_longWeyl_prefix]
  change prefixVolume U.toMatrix (n+1) _ / prefixVolume U.toMatrix n _=_
  rw [prefixVolume_full,unitriangular_det,abs_one,prefixVolume_rankStep x v le_rfl,
    prefixVolume_full,H,abs_of_pos (Finset.prod_pos (fun i _=>rankStepDiagonal_pos v i)),one_div]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.diagonalCoordinate_rankStep

module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GodementRow
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepFlags
/-! # Gaussian row projections of the actual real general linear group -/
@[expose] public section
noncomputable section
open MeasureTheory Matrix
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def flagPivot (M:Gn n ℝ)(i:Fin n):ℝ:=diagonalCoordinate (Gn.w0 n ℝ*M) i.rev

theorem flagPivot_pos (M:Gn n ℝ)(i:Fin n):0<flagPivot M i:=diagonalCoordinate_pos _ _

private theorem longWeyl_orthogonal (n:ℕ):(Gn.w0 n ℝ).val∈Matrix.orthogonalGroup (Fin n) ℝ:=by
  apply (Matrix.mem_orthogonalGroup_iff _ _).mpr
  ext i j
  rw [Gn.w0,Gn.perm_mul,Matrix.transpose_apply,Gn.perm_apply,Matrix.one_apply]
  simp only [Fin.revPerm_symm,Fin.revPerm_apply,Fin.rev_rev,eq_comm]

/-- Lower row-triangular form, with the prescribed positive Gram pivot in
every row. The orthogonal factor does not change any row-Gaussian norm. -/
theorem realLQ_exists (M:Gn n ℝ):
    ∃L K:Gn n ℝ,M=L*K ∧ K.val∈Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀i j:Fin n,i<j→L.val i j=0) ∧ (∀i,L.val i i=flagPivot M i):=by
  let w:=Gn.w0 n ℝ
  obtain ⟨u,k,hk,eq⟩:=realIwasawa_exists (w*M)
  let U:=((longestUnipotentEquiv n ℝ) u).val
  let d:=positiveTorus (w*M)
  let B:=U*Gn.diag d
  have H:w*M=B*k:=eq
  have ww:w*w=1:=by simpa only [w,Gn.inv_w0] using (inv_mul_cancel w)
  have hM:M=w*(B*k):=by rw [←H,←mul_assoc,ww,one_mul]
  let L:=w*B*w
  have entry (i j:Fin n):L.val i j=B.val i.rev j.rev:=by
    change ((w.val*B.val)*w.val) i j=_
    dsimp only [w]
    rw [Gn.w0,Gn.mul_perm,Gn.perm_mul];rfl
  refine ⟨L,w*k,?_,(Matrix.orthogonalGroup (Fin n) ℝ).mul_mem (longWeyl_orthogonal n) hk,?_,?_⟩
  · calc
      M=w*(B*k):=hM
      _=L*(w*k):=by
        change w*(B*k)=(w*B*w)*(w*k)
        simp only [mul_assoc,←mul_assoc w w k,ww,one_mul]
  · intro i j h
    rw [entry]
    change (U.val*(Gn.diag d).val) i.rev j.rev=_
    rw [Gn.val_diag,Matrix.mul_diagonal]
    change u.toMatrix i.rev j.rev*_=_
    rw [u.below_diag_zero (Fin.rev_lt_rev.mpr h),zero_mul]
  · intro i
    rw [entry]
    change (U.val*(Gn.diag d).val) i.rev i.rev=_
    rw [Gn.val_diag,Matrix.mul_diagonal]
    change u.toMatrix i.rev i.rev*_=_
    rw [u.diag_one,one_mul];rfl

private theorem gram_right (K:Gn n ℝ)(hk:K.val∈Matrix.orthogonalGroup (Fin n) ℝ)(z:Fin n→ℝ):
    (∑i,(z ᵥ* K.val) i^2)=∑i,(z i)^2:=by
  simp only [sq]
  change (z ᵥ* K.val) ⬝ᵥ (z ᵥ* K.val)=z ⬝ᵥ z
  nth_rw 2 [←Matrix.mulVec_transpose]
  rw [Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp hk,Matrix.vecMul_one]

/-- Coefficients on the first i preceding rows, plus the distinguished
positive final coefficient on row i. -/
def prefixCoefficients (i:Fin n)(y:Fin i.val→ℝ)(s:ℝ)(j:Fin n):ℝ:=
  if h : j.val < i.val then y ⟨j.val,h⟩ else if j=i then s else 0

def originalGodementRow (M:Gn n ℝ)(i:Fin n)(a:ℂ)(p:ℝ×(Fin i.val→ℝ)):ℂ:=
  Complex.exp ((p.1:ℂ)*a)*
    (Real.exp (-Real.pi*∑j,(prefixCoefficients i p.2 (Real.exp p.1) ᵥ* M.val) j^2):ℂ)

theorem originalRow_right_orthogonal (M K:Gn n ℝ)(hK:K.val∈Matrix.orthogonalGroup (Fin n) ℝ)
    (i:Fin n)(a:ℂ)(p:ℝ×(Fin i.val→ℝ)):
    originalGodementRow (M*K) i a p=originalGodementRow M i a p:=by
  unfold originalGodementRow
  rw [Units.val_mul,←Matrix.vecMul_vecMul,gram_right K hK]

/-- Restriction to the first k coordinates using the actual coordinate
embedding. All coordinates at or past k are assumed zero. -/
private theorem sum_prefix {k:ℕ}(h:k≤n)(f:Fin n→ℝ)(hz:∀j,k≤j.val→f j=0):
    (∑j:Fin n,f j)=∑j:Fin k,f (j.castLE h):=by
  let E:=Fin.castLEEmb h
  change (∑j:Fin n,f j)=∑j:Fin k,f (E j)
  rw [←Finset.sum_map (f:=f) (s:=Finset.univ) E]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hno
  apply hz
  by_contra! hlt
  exact hno (Finset.mem_map.mpr ⟨⟨j.val,hlt⟩,Finset.mem_univ _,rfl⟩)

private theorem prefixRow_eval (M:Gn n ℝ)(i j:Fin n)(x:Fin i.val→ℝ)(s:ℝ):
    (prefixCoefficients i x s ᵥ* M.val) j=
      (∑k:Fin i.val,x k*M.val (k.castLE i.isLt.le) j)+s*M.val i j:=by
  let f:=fun k:Fin n=>prefixCoefficients i x s k*M.val k j
  change (∑k:Fin n,f k)=_
  rw [sum_prefix i.isLt f (by
    intro k hk
    have hn : ¬ k.val < i.val:=by omega
    have ne:k≠i:=fun eq=>by subst k;omega
    dsimp only [f]
    unfold prefixCoefficients
    rw [dite_eq_right hn,if_neg ne,zero_mul]),Fin.sum_univ_castSucc]
  change (∑k:Fin i.val,prefixCoefficients i x s (k.castLE i.isLt.le)*M.val _ j)+
    prefixCoefficients i x s i*M.val i j=_
  have cut (k:Fin i.val):prefixCoefficients i x s (k.castLE i.isLt.le)=x k:=by
    unfold prefixCoefficients;rw [dite_eq_left (show (k.castLE i.isLt.le).val < i.val from k.isLt)]
    rfl
  have atI:prefixCoefficients i x s i=s:=by
    unfold prefixCoefficients;rw [dite_eq_right (lt_irrefl i.val),if_pos rfl]
  simp_rw [cut,atI]
  rfl

/-- The triangular block in the first i columns, transposed because the
row coefficient vector multiplies the original matrix on the left. -/
def prefixBlock (L:Gn n ℝ)(i:Fin n):Matrix (Fin i.val) (Fin i.val) ℝ:=
  (L.val.submatrix (Fin.castLE i.isLt.le) (Fin.castLE i.isLt.le))ᵀ

def prefixShift (L:Gn n ℝ)(i:Fin n)(j:Fin i.val):ℝ:=L.val i (j.castLE i.isLt.le)

theorem prefixBlock_det (L:Gn n ℝ)(hL:∀i j:Fin n,i<j→L.val i j=0)(i:Fin n):
    (prefixBlock L i).det=∏j:Fin i.val,L.val (j.castLE i.isLt.le) (j.castLE i.isLt.le):=by
  have hu:(prefixBlock L i).IsUpperTriangular:=fun j k h=>hL _ _ h
  exact Matrix.det_of_isUpperTriangular hu

theorem originalRow_triangular (L:Gn n ℝ)(hL:∀i j:Fin n,i<j→L.val i j=0)
    (i:Fin n)(a:ℂ)(p:ℝ×(Fin i.val→ℝ)):
    originalGodementRow L i a p=godementRowKernel (prefixBlock L i) (prefixShift L i) (L.val i i) a p:=by
  let s:=Real.exp p.1
  let w:=prefixCoefficients i p.2 s ᵥ* L.val
  have high (j:Fin n)(hj:i<j):w j=0:=by
    change (prefixCoefficients i p.2 s ᵥ* L.val) j=0
    rw [prefixRow_eval,hL _ _ hj,mul_zero,add_zero]
    apply Finset.sum_eq_zero
    intro k _
    rw [hL _ _ (lt_trans (show k.castLE i.isLt.le < i from k.isLt) hj),mul_zero]
  have diag:w i=s*L.val i i:=by
    change (prefixCoefficients i p.2 s ᵥ* L.val) i=_
    rw [prefixRow_eval]
    have z:(∑k:Fin i.val,p.2 k*L.val (k.castLE i.isLt.le) i)=0:=by
      apply Finset.sum_eq_zero;intro k _
      rw [hL _ i (show k.castLE i.isLt.le < i from k.isLt),mul_zero]
    rw [z,zero_add]
  have low (j:Fin i.val):w (j.castLE i.isLt.le)=
      (prefixBlock L i*ᵥp.2+s • prefixShift L i) j:=by
    rw [show w (j.castLE i.isLt.le)=_ from prefixRow_eval L i _ p.2 s]
    change (∑k:Fin i.val,p.2 k*L.val (k.castLE i.isLt.le) (j.castLE i.isLt.le))+_=
      (∑k:Fin i.val,L.val (k.castLE i.isLt.le) (j.castLE i.isLt.le)*p.2 k)+_
    simp only [mul_comm (p.2 _)];rfl
  have en:(∑j:Fin n,(w j)^2)=(∑j:Fin i.val,((prefixBlock L i*ᵥp.2+s • prefixShift L i) j)^2)+
      (s*L.val i i)^2:=by
    rw [sum_prefix i.isLt _ (by intro j hj;rw [high j (show i<j by change i.val<j.val;omega),zero_pow (by decide)]),Fin.sum_univ_castSucc]
    change (∑j:Fin i.val,(w (j.castLE i.isLt.le))^2)+(w i)^2=_
    simp_rw [low,diag]
  unfold originalGodementRow godementRowKernel scaledLogMellin
  change Complex.exp _*(Real.exp (-Real.pi*∑j,(w j)^2):ℂ)=_
  rw [en,standardRowGaussian_eq,mul_add,Real.exp_add,Complex.ofReal_mul]
  simp only [s,mul_comm (Real.exp p.1) (L.val i i)]
  ring

/-- The Gaussian row on the *original* matrix, without an assumed QR
decomposition or a supplied determinant. Its exact factor is determined by
the previous and current positive long-Weyl Gram pivots. -/
theorem originalGodementRow_integral (M:Gn n ℝ)(i:Fin n){a:ℂ}(ha:0<a.re):
    Integrable (originalGodementRow M i a) ((volume:Measure ℝ).prod volume) ∧
    2*(∫p,originalGodementRow M i a p ∂((volume:Measure ℝ).prod volume))=
      (((∏j:Fin i.val,flagPivot M (j.castLE i.isLt.le))⁻¹:ℝ):ℂ)*
      (flagPivot M i:ℂ)^(-a)*Complex.Gammaℝ a:=by
  obtain ⟨L,K,hM,hK,ht,hd⟩:=realLQ_exists M
  have det:(prefixBlock L i).det=∏j:Fin i.val,flagPivot M (j.castLE i.isLt.le):=by
    rw [prefixBlock_det L ht i];simp_rw [hd]
  have pos:0<(prefixBlock L i).det:=by rw [det];apply Finset.prod_pos;intro j _;exact flagPivot_pos _ _
  have hp:0<L.val i i:=by rw [hd];exact flagPivot_pos _ _
  have H:=godementRow_integral (prefixBlock L i) pos.ne' (prefixShift L i) hp ha
  have eq:originalGodementRow M i a=godementRowKernel (prefixBlock L i) (prefixShift L i) (L.val i i) a:=by
    funext p
    calc
      _=originalGodementRow (L*K) i a p:=by rw [hM]
      _=originalGodementRow L i a p:=originalRow_right_orthogonal _ _ hK _ _ _
      _=_:=originalRow_triangular _ ht _ _ _
  rw [eq]
  refine ⟨H.1,?_⟩
  rw [H.2,abs_of_pos (inv_pos.mpr pos),det,hd]

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.originalGodementRow_integral

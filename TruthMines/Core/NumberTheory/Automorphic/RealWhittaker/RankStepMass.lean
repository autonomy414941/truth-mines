module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.ColumnConvergence
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RankStepFlags
/-! # Recovering the conditional column measure from the genuine flag weights -/
@[expose] public section
noncomputable section
open Matrix MeasureTheory
open TruthMines.Core.LinearAlgebra TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open scoped BigOperators Matrix
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

theorem tailSquare_shift (v:Fin (n+1)→ℝ)(k:ℕ):
    tailSquare v (k+1)=tailSquare (fun i:Fin n=>v i.succ) k:=by
  unfold tailSquare tailIndices
  simp only [Finset.sum_filter,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  simp

theorem rankStepDiagonal_shift (v:Fin (n+1)→ℝ)(i:Fin n):
    (rankStepDiagonal v i.succ:ℝ)=(rankStepDiagonal (fun j:Fin n=>v j.succ) i:ℝ):=by
  change rankStepFactor v i.succ i.succ=rankStepFactor _ i i
  rw [rankStepFactor_diag,rankStepFactor_diag]
  simp only [Fin.val_succ,tailSquare_shift]

theorem rankStepDiagonal_prod (n:ℕ)(v:Fin n→ℝ):
    (∏i,(rankStepDiagonal v i:ℝ))=Real.sqrt (tailSquare v 0):=by
  induction n with
  | zero => simp [tailSquare_ge _ le_rfl]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [rankStepDiagonal_shift]
    rw [ih]
    change rankStepFactor v 0 0*_=_
    rw [rankStepFactor_diag]
    simp only [Fin.val_zero,zero_add]
    rw [←tailSquare_shift v 0]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (tailSquare_pos v 1)).ne'

private theorem scaledRow_first (c:ℝ)(v:Fin (n+1)→ℝ):
    scaledRow c (Real.sqrt (tailSquare (fun i:Fin n=>v i.succ) 0)) (v 0)=
    (Real.sqrt (tailSquare (fun i:Fin n=>v i.succ) 0))⁻¹*(rankStepDiagonal v 0:ℝ)^(-(c+1)):=by
  let r:=Real.sqrt (tailSquare v 1)
  let d:ℝ:=rankStepDiagonal v 0
  have hp:0<r:=Real.sqrt_pos.mpr (tailSquare_pos _ _)
  have dp:0<d:=rankStepDiagonal_pos v 0
  have e:d^2=1+(v 0/r)^2:=by
    change (rankStepFactor v 0 0)^2=_
    rw [rankStepFactor_diag]
    change (Real.sqrt (tailSquare v 0)/r)^2=_
    rw [div_pow,Real.sq_sqrt (tailSquare_pos _ _).le,div_pow]
    change tailSquare v 0/(Real.sqrt (tailSquare v 1))^2=1+_/((Real.sqrt (tailSquare v 1))^2)
    have st:tailSquare v 0=tailSquare v 1+(v 0)^2:=tailSquare_step v 0
    rw [Real.sq_sqrt (tailSquare_pos _ _).le,st]
    change (tailSquare v 1+(v 0)^2)/tailSquare v 1=_
    field_simp [(tailSquare_pos v 1).ne']
  rw [←tailSquare_shift v 0]
  change r⁻¹*(1+(v 0/r)^2)^(-(c+1)/2)=r⁻¹*d^(-(c+1))
  rw [←e,←Real.rpow_natCast d 2,←Real.rpow_mul dp.le]
  congr 2;push_cast;ring

/-- The tail-normalized conditional density equals the product of diagonal
powers with the full real Haar shift for each row; this is an equality of
functions, not merely an asymptotic bound. -/
theorem columnDensity_eq_diagonal (n:ℕ)(c v:Fin n→ℝ):
    columnDensity n c v=∏i,(rankStepDiagonal v i:ℝ)^(-(c i+(i.val:ℝ)+1)):=by
  induction n with
  | zero => simp [columnDensity]
  | succ n ih =>
    let w:Fin n→ℝ:=fun i=>v i.succ
    let d:Fin n→ℝ:=fun i=>rankStepDiagonal w i
    rw [columnDensity,scaledRow_first,ih,Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.cast_zero,add_zero,Fin.val_succ,Nat.cast_add,Nat.cast_one,
      rankStepDiagonal_shift]
    rw [←rankStepDiagonal_prod n w]
    change (∏i,d i)⁻¹*_* (∏i,d i ^ (-(c i.succ+(i.val:ℝ)+1)))=
      _*∏i,d i ^ (-(c i.succ+((i.val:ℝ)+1)+1))
    rw [mul_comm (∏i,d i)⁻¹ _,mul_assoc,←Finset.prod_inv_distrib,←Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [←Real.rpow_neg_one,←Real.rpow_add (rankStepDiagonal_pos w i)]
    congr 1;ring

/-- The absolute flag section in reverse row order. The exponents include
the half-sum of positive roots, so deleting the last one directly gives the
lower-rank weight. -/
def rowEnvelope (e:Fin n→ℝ)(g:Gn n ℝ):ℝ:=
  ∏i,(diagonalCoordinate (Gn.w0 n ℝ*g) i.rev)^(e i)

private theorem rpow_prod {ι:Type*}[Fintype ι](f:ι→ℝ)(p:ℝ)(hf:∀i,0<f i):
    (∏i,f i)^p=∏i,(f i)^p:=by
  classical
  have eq (s:Finset ι):(∏i∈s,f i)^p=∏i∈s,(f i)^p:=by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.prod_insert has,Finset.prod_insert has,Real.mul_rpow (hf a).le
        (Finset.prod_nonneg (fun i _=>(hf i).le)),ih]
  exact eq _

theorem rowEnvelope_rankStep (e:Fin (n+1)→ℝ)(x:UpperCoordinates n)(v:Fin n→ℝ):
    let u:=Unitriangular.ofUpper x
    let big:=((longestUnipotentEquiv (n+1) ℝ) (u.snoc (u.actVec v))).val
    rowEnvelope e big=(∏i,(rankStepDiagonal v i:ℝ)^(e i.castSucc-e (Fin.last n)))*
      rowEnvelope (fun i=>e i.castSucc) (rootChart n (rankStepCoordinates v x)).val:=by
  dsimp only;unfold rowEnvelope
  rw [Fin.prod_univ_castSucc,diagonalCoordinate_rankStep_zero]
  simp_rw [diagonalCoordinate_rankStep,Real.mul_rpow (rankStepDiagonal_pos _ _).le
    (diagonalCoordinate_pos _ _).le]
  rw [Finset.prod_mul_distrib,Real.inv_rpow (Finset.prod_nonneg fun i _=>(rankStepDiagonal_pos v i).le),
    ←Real.rpow_neg (Finset.prod_nonneg fun i _=>(rankStepDiagonal_pos v i).le),
    rpow_prod _ _ (rankStepDiagonal_pos v)]
  simp_rw [sub_eq_add_neg,Real.rpow_add (rankStepDiagonal_pos _ _)]
  rw [Finset.prod_mul_distrib]
  ring

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.columnDensity_eq_diagonal
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rowEnvelope_rankStep

module
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.SphericalVector
public import Mathlib.LinearAlgebra.Matrix.ToLin
/-! # The triangular rank-step in the real Jacquet group integral

Appending a free last column to an upper-unitriangular matrix changes the
row Gram form by the rank-one update I + vvᵀ. We construct its upper
triangular square root explicitly in every dimension. This makes the
change of variables in the actual rank reduction computable inside Lean.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
set_option autoImplicit false
variable {n:ℕ}

def tailIndices (n k:ℕ):Finset (Fin n):=Finset.univ.filter (fun i=>k ≤ i.val)
private theorem mem_tailIndices {i:Fin n}{k:ℕ}:i∈tailIndices n k ↔ k ≤ i.val:=by simp [tailIndices]
private theorem tail_split (i:Fin n):
    tailIndices n i.val=insert i (tailIndices n (i.val+1)):=by
  ext j
  simp only [Finset.mem_insert,mem_tailIndices,Fin.ext_iff]
  omega
private theorem not_mem_next (i:Fin n):i∉tailIndices n (i.val+1):=by
  rw [mem_tailIndices];omega

def tailSquare (v:Fin n→ℝ)(k:ℕ):ℝ:=1+∑i∈tailIndices n k,(v i)^2
theorem tailSquare_pos (v:Fin n→ℝ)(k:ℕ):0<tailSquare v k:=by
  unfold tailSquare
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _=>sq_nonneg (v i))
theorem tailSquare_step (v:Fin n→ℝ)(i:Fin n):
    tailSquare v i.val=tailSquare v (i.val+1)+(v i)^2:=by
  unfold tailSquare
  rw [tail_split,Finset.sum_insert (not_mem_next i)]
  ring
private theorem tailIndices_ge {k:ℕ}(hk:n≤k):tailIndices n k=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  have h':=mem_tailIndices.mp h
  have hi:=i.isLt
  omega
theorem tailSquare_ge (v:Fin n→ℝ){k:ℕ}(hk:n≤k):tailSquare v k=1:=by
  simp [tailSquare,tailIndices_ge hk]

def stepCoeff (v:Fin n→ℝ)(j:Fin n):ℝ :=
  v j/(Real.sqrt (tailSquare v j.val)*Real.sqrt (tailSquare v (j.val+1)))

private theorem stepCoeff_sq (v:Fin n→ℝ)(i:Fin n):
    (stepCoeff v i)^2=(tailSquare v (i.val+1))⁻¹-(tailSquare v i.val)⁻¹:=by
  rw [stepCoeff,div_pow,mul_pow,Real.sq_sqrt (tailSquare_pos _ _).le,
    Real.sq_sqrt (tailSquare_pos _ _).le]
  field_simp [(tailSquare_pos v i.val).ne',(tailSquare_pos v (i.val+1)).ne']
  nlinarith [tailSquare_step v i]

private theorem step_tail (v:Fin n→ℝ)(k:ℕ):
    (∑i∈tailIndices n k,(stepCoeff v i)^2)=1-(tailSquare v k)⁻¹:=by
  by_cases hk:k≤n
  · induction hk using Nat.decreasingInduction with
    | self => simp [tailIndices_ge (le_refl n),tailSquare_ge v (le_refl n)]
    | of_succ k hk ih =>
      let i:Fin n:=⟨k,hk⟩
      rw [show tailIndices n k=insert i (tailIndices n (k+1)) from tail_split i,
        Finset.sum_insert (not_mem_next i),ih,stepCoeff_sq]
      change (tailSquare v (k+1))⁻¹-(tailSquare v k)⁻¹+(1-(tailSquare v (k+1))⁻¹)=_
      ring
  · have h:n≤k:=by omega
    simp [tailIndices_ge h,tailSquare_ge v h]

/-- Upper Cholesky factor of the positive rank-one update used at a Jacquet
rank step. The positive diagonal is fixed; no matrix square root is assumed. -/
def rankStepFactor (v:Fin n→ℝ):Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j=>if i=j then Real.sqrt (tailSquare v i.val)/Real.sqrt (tailSquare v (i.val+1))
    else if i<j then v i*stepCoeff v j else 0

@[simp] theorem rankStepFactor_diag (v:Fin n→ℝ)(j:Fin n):
    rankStepFactor v j j=Real.sqrt (tailSquare v j.val)/Real.sqrt (tailSquare v (j.val+1)):=by
  simp [rankStepFactor]

theorem rankStepFactor_upper (v:Fin n→ℝ):(rankStepFactor v).IsUpperTriangular:=by
  intro i j hij
  change j < i at hij
  simp [rankStepFactor,hij.ne',hij.not_gt]

private theorem step_diag_sq (v:Fin n→ℝ)(i:Fin n):
    rankStepFactor v i i*rankStepFactor v i i=tailSquare v i.val/tailSquare v (i.val+1):=by
  rw [←sq,rankStepFactor_diag,div_pow,Real.sq_sqrt (tailSquare_pos _ _).le,
    Real.sq_sqrt (tailSquare_pos _ _).le]

private theorem step_mixed (v:Fin n→ℝ){i j:Fin n}(h:i<j):
    rankStepFactor v i j*rankStepFactor v j j=v i*v j/tailSquare v (j.val+1):=by
  rw [rankStepFactor_diag,show rankStepFactor v i j=v i*stepCoeff v j by simp [rankStepFactor,h,h.ne]]
  unfold stepCoeff
  let q:=tailSquare v j.val
  let s:=tailSquare v (j.val+1)
  have q0:0<q:=tailSquare_pos _ _
  have s0:0<s:=tailSquare_pos _ _
  change v i*(v j/(Real.sqrt q*Real.sqrt s))*(Real.sqrt q/Real.sqrt s)=v i*v j/s
  field_simp [(Real.sqrt_pos.mpr q0).ne',(Real.sqrt_pos.mpr s0).ne',s0.ne']
  rw [Real.sq_sqrt s0.le]

private theorem gram_split (v:Fin n→ℝ){i j:Fin n}(h:i ≤ j):
    (rankStepFactor v*(rankStepFactor v)ᵀ) i j=
    rankStepFactor v i j*rankStepFactor v j j+(v i*v j)*(1-(tailSquare v (j.val+1))⁻¹):=by
  let A:=rankStepFactor v
  change (A*Aᵀ) i j=_
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have cut:(∑k:Fin n,A i k*A j k)=∑k∈tailIndices n j.val,A i k*A j k:=by
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro k _ hk
    have hkj:k<j:=by have H:=mt mem_tailIndices.mpr hk;exact lt_of_not_ge H
    rw [show A j k=0 from rankStepFactor_upper v hkj,mul_zero]
  rw [cut,tail_split,Finset.sum_insert (not_mem_next j),←step_tail v (j.val+1),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hjk:j<k:=by have hf:=mem_tailIndices.mp hk;omega
  have hik:=h.trans_lt hjk
  dsimp [A,rankStepFactor]
  simp only [hik.ne,hjk.ne,hik,hjk,ite_false,ite_true]
  ring

theorem rankStepFactor_gram (v:Fin n→ℝ):
    rankStepFactor v*(rankStepFactor v)ᵀ=1+Matrix.vecMulVec v v:=by
  have up (i j:Fin n)(h:i ≤ j):
      (rankStepFactor v*(rankStepFactor v)ᵀ) i j=(1:Matrix (Fin n) (Fin n) ℝ) i j+v i*v j:=by
    rw [gram_split v h]
    rcases h.lt_or_eq with hh|e
    · rw [step_mixed v hh,Matrix.one_apply_ne hh.ne,zero_add]
      ring
    · subst j
      rw [step_diag_sq,Matrix.one_apply_eq,tailSquare_step v i]
      field_simp [(tailSquare_pos v (i.val+1)).ne'];ring
  ext i j
  change _=(1:Matrix (Fin n) (Fin n) ℝ) i j+v i*v j
  rcases le_total i j with h|h
  · exact up i j h
  · simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,eq_comm,mul_comm]
      using up j i h

theorem rankStepFactor_det_pos (v:Fin n→ℝ):0<(rankStepFactor v).det:=by
  rw [Matrix.det_of_isUpperTriangular (rankStepFactor_upper v)]
  apply Finset.prod_pos
  intro i _
  rw [rankStepFactor_diag]
  exact div_pos (Real.sqrt_pos.mpr (tailSquare_pos _ _)) (Real.sqrt_pos.mpr (tailSquare_pos _ _))

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
end
#print axioms TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.rankStepFactor_gram

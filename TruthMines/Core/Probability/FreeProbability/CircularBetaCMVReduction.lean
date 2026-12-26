/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVReflector

/-! # First-column reduction and native CMV block recursion -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Real Finset MeasureTheory
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

/-- The leading standard CMV two-dimensional unitary block, extended
by identity on all remaining coordinates. -/
def headTheta (n : ℕ) (a : ℂ) : Matrix (Fin (n+2)) (Fin (n+2)) ℂ :=
  let r : ℂ := Real.sqrt (1-Complex.normSq a)
  fun i j=>Fin.cases
    (Fin.cases (star a) (fun j'=>Fin.cases r (fun _=>0) j') j)
    (fun i'=>Fin.cases
      (Fin.cases r (fun j'=>Fin.cases (-a) (fun _=>0) j') j)
      (fun i''=>Fin.cases 0 (fun j'=>Fin.cases 0 (fun j''=>if i''=j'' then 1 else 0) j') j)
      i') i

@[simp] theorem headTheta_zero_zero (n : ℕ) (a : ℂ)  :
    headTheta n a 0 0=star a := rfl

@[simp] theorem headTheta_zero_one (n : ℕ) (a : ℂ)  :
    headTheta n a 0 (1 : Fin (n+2))=(Real.sqrt (1-Complex.normSq a):ℂ) := rfl

@[simp] theorem headTheta_zero_tail (n : ℕ) (a : ℂ) (j : Fin n) :
    headTheta n a 0 j.succ.succ=0 := rfl

@[simp] theorem headTheta_one_zero (n : ℕ) (a : ℂ)  :
    headTheta n a (1 : Fin (n+2)) 0=(Real.sqrt (1-Complex.normSq a):ℂ) := rfl

@[simp] theorem headTheta_one_one (n : ℕ) (a : ℂ)  :
    headTheta n a (1 : Fin (n+2)) (1 : Fin (n+2))=-a := rfl

@[simp] theorem headTheta_one_tail (n : ℕ) (a : ℂ) (j : Fin n) :
    headTheta n a (1 : Fin (n+2)) j.succ.succ=0 := rfl

@[simp] theorem headTheta_tail_zero (n : ℕ) (a : ℂ) (i : Fin n) :
    headTheta n a i.succ.succ 0=0 := rfl

@[simp] theorem headTheta_tail_one (n : ℕ) (a : ℂ) (i : Fin n) :
    headTheta n a i.succ.succ (1 : Fin (n+2))=0 := rfl

@[simp] theorem headTheta_tail_tail (n : ℕ) (a : ℂ) (i : Fin n) (j : Fin n) :
    headTheta n a i.succ.succ j.succ.succ=if i=j then 1 else 0 := rfl

@[fun_prop] theorem continuous_headTheta (n : ℕ) : Continuous (headTheta n) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · change Continuous (fun a : ℂ=>star a)
      fun_prop
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Continuous (fun a : ℂ=>(Real.sqrt (1-Complex.normSq a):ℂ))
        fun_prop
      · exact continuous_const
  · refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Continuous (fun a : ℂ=>(Real.sqrt (1-Complex.normSq a):ℂ))
        fun_prop
      · refine Fin.cases ?_ (fun j=>?_) j
        · change Continuous (fun a : ℂ=>-a)
          fun_prop
        · exact continuous_const
    · exact continuous_const

@[simp] private theorem doubleSucc_ne_one {n : ℕ} (i : Fin n) :
    i.succ.succ≠(1 : Fin (n+2)) := by
  intro h
  have hv := congrArg Fin.val h
  simp [Fin.val_succ] at hv

@[simp] private theorem one_ne_doubleSucc {n : ℕ} (i : Fin n) :
    (1 : Fin (n+2))≠i.succ.succ := Ne.symm (doubleSucc_ne_one i)

theorem headTheta_unitary (n : ℕ) (a : ℂ) (ha : Complex.normSq a<1) :
    headTheta n a∈Matrix.unitaryGroup (Fin (n+2)) ℂ := by
  have hr : (Real.sqrt (1-Complex.normSq a):ℂ)*(Real.sqrt (1-Complex.normSq a):ℂ)=
      1-(Complex.normSq a:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr ha.le)
  have hz : a*(starRingEnd ℂ) a=(Complex.normSq a:ℂ) := Complex.mul_conj a
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (headTheta n a)ᴴ*headTheta n a=1
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.conj_ofReal,Matrix.one_apply,ne_comm,hr,hz]
  all_goals try rw [mul_comm ((starRingEnd ℂ) a) a,hz]
  all_goals try ring
  all_goals try simp [doubleSucc_ne_one,one_ne_doubleSucc]
  all_goals by_cases h : i=j <;> simp [h,eq_comm]

/-- Every actual unitary with first column the distinguished vector is
a block-diagonal extension of a unique smaller unitary. -/
theorem headExtend_of_first_column {n : ℕ} (U : Matrix.unitaryGroup (Fin (n+1)) ℂ)
    (h0 : U.val 0 0=1) (hc : ∀ i : Fin n,U.val i.succ 0=0) :
    ∃ V : Matrix.unitaryGroup (Fin n) ℂ,headExtendU V=U := by
  have hu : U.valᴴ*U.val=1 := Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hr (j : Fin n) : U.val 0 j.succ=0 := by
    have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>A 0 j.succ) hu
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,h0,hc,Matrix.one_apply,ne_comm] using h
  let V : Matrix (Fin n) (Fin n) ℂ := U.val.submatrix Fin.succ Fin.succ
  have he : headExtend V=U.val := by
    ext i j
    refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
      simp [V,h0,hc,hr]
  have hv : Vᴴ*V=1 := by
    rw [← he,headExtend_adjoint,← headExtend_mul,← headExtend_one n] at hu
    ext i j
    exact congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ=>A i.succ j.succ) hu
  exact ⟨⟨V,Matrix.mem_unitaryGroup_iff'.mpr hv⟩,Subtype.ext he⟩

@[simp] private theorem headExtend_zero_one {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    headExtend A 0 (1 : Fin (n+2))=0 := rfl
@[simp] private theorem headExtend_one_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    headExtend A (1 : Fin (n+2)) 0=0 := rfl
@[simp] private theorem headExtend_one_one {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    headExtend A (1 : Fin (n+2)) 1=A 0 0 := rfl
@[simp] private theorem headExtend_one_tail {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (j : Fin n) :
    headExtend A (1 : Fin (n+2)) j.succ.succ=A 0 j.succ := rfl
@[simp] private theorem headExtend_tail_one {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (i : Fin n) :
    headExtend A i.succ.succ (1 : Fin (n+2))=A i.succ 0 := rfl

theorem headTheta_commute_doubleExtend {n : ℕ} (a : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    headTheta n a*headExtend (headExtend A)=headExtend (headExtend A)*headTheta n a := by
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply,ne_comm]

/-- The odd factor has isolated first coordinate. -/
theorem cmvBlock_one_cons {n : ℕ} (a : ℂ) (t : Fin (n+1)→ℂ) :
    cmvBlock (Fin.cons a t) 1=headExtend (cmvBlock t 0) := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp [cmvBlock]
    · simp [cmvBlock,Fin.val_succ,ne_comm]
  · refine Fin.cases ?_ (fun j=>?_) j
    · simp [cmvBlock,Fin.val_succ,ne_comm]
    · rw [headExtend_succ_succ]
      have hp (k : Fin (n+1)) (hk : k.val≠0) :
          prevIndex k.succ=(prevIndex k).succ := Fin.ext (by simp [prevIndex];omega)
      simp only [cmvBlock,Fin.succ_inj,Fin.val_succ,Fin.cons_succ,cmvRho]
      split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ <;>
        first | rfl | contradiction | omega | (rw [hp _ (by omega),Fin.cons_succ])

/-- The even factor consists of the leading block and the embedded
odd factor of the tail. -/
theorem cmvBlock_zero_cons {n : ℕ} (a : ℂ) (t : Fin (n+1)→ℂ) :
    cmvBlock (Fin.cons a t) 0=headTheta n a*headExtend (cmvBlock t 1) := by
  have hhead (j : Fin (n+1)) : cmvBlock t 1 0 j=if j=0 then 1 else 0 := by
    refine Fin.cases ?_ (fun j=>?_) j
    · simp [cmvBlock]
    · simp [cmvBlock,Fin.val_succ,ne_comm]
  have hcol (i : Fin (n+1)) : cmvBlock t 1 i 0=if i=0 then 1 else 0 := by
    rw [← cmvBlock_symmetric t 1]
    change cmvBlock t 1 0 i=_
    exact hhead i
  have hp (k : Fin n) : prevIndex k.succ.succ=(prevIndex k.succ).succ :=
    Fin.ext (by simp [prevIndex,Fin.val_succ])
  ext i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  all_goals rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals try rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j,rfl⟩
  all_goals simp [Matrix.mul_apply,Fin.sum_univ_succ,hhead,hcol,ne_comm]
  all_goals simp [cmvBlock,Fin.succ_inj,Fin.val_succ,Fin.cons_succ,Fin.cons_zero,cmvRho,hp,prevIndex,ne_comm]
  all_goals try simp [doubleSucc_ne_one,one_ne_doubleSucc]
  have he (k : Fin n) : ((k.val+1+1)%2=0) ↔ ((k.val+1)%2=1) := by omega
  have hcons (k : Fin n) :
      (Fin.cons a t : Fin (n+2)→ℂ) (⟨k.val+1,by omega⟩ : Fin (n+2))=t k.castSucc := by
    have hf : (⟨k.val+1,by omega⟩ : Fin (n+2))=k.castSucc.succ := Fin.ext rfl
    rw [hf,Fin.cons_succ]
  simp only [he,hcons] <;> rfl

/-- Native CMV recursion, with the two tail parity factors reversed
inside the leading block. -/
theorem cmvMatrix_cons {n : ℕ} (a : ℂ) (t : Fin (n+1)→ℂ) :
    cmvMatrix (Fin.cons a t)=headTheta n a*headExtend (cmvBlock t 1*cmvBlock t 0) := by
  rw [cmvMatrix,cmvBlock_zero_cons,cmvBlock_one_cons,headExtend_mul,Matrix.mul_assoc]

private theorem cmvBlock_one_headExtend {n : ℕ} (t : Fin (n+1)→ℂ) :
    cmvBlock t 1=headExtend ((cmvBlock t 1).submatrix Fin.succ Fin.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · simp [cmvBlock]
  · simp [cmvBlock,Fin.val_succ,ne_comm]
  · simp [cmvBlock,Fin.val_succ,ne_comm]
  · simp

theorem headTheta_commute_tail_odd {n : ℕ} (a : ℂ) (t : Fin (n+1)→ℂ) :
    headTheta n a*headExtend (cmvBlock t 1)=headExtend (cmvBlock t 1)*headTheta n a := by
  rw [cmvBlock_one_headExtend t]
  exact headTheta_commute_doubleExtend _ _

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

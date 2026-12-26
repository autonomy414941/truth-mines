/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.CircularBetaCMVSignature
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! # Explicit Borel unitary first-column section

The complex Householder-type rank-one unitary section maps the first
coordinate vector to any unit vector. It is used with native compact
Haar averaging, avoiding a nonmeasurable choice of a completing basis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Matrix Complex Set MeasureTheory
open scoped Matrix
namespace TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

private theorem star_firstVector (n : ℕ) : star ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ))=(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ) := by
  simp [Pi.star_single]

private theorem reflector_dot {n : ℕ} (w : Fin (n+1)→ℂ) (hw : star w ⬝ᵥ w=1) :
    star ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w) ⬝ᵥ ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w)=(1-star (w 0))+(1-w 0) := by
  rw [star_sub,star_firstVector,sub_dotProduct,dotProduct_sub,dotProduct_sub,hw]
  simp [single_dotProduct,dotProduct_single]
  ring

private theorem reflector_denom {n : ℕ} (w : Fin (n+1)→ℂ) (hw : star w ⬝ᵥ w=1)
    (hne : w≠(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)) : 1-star (w 0)≠0 := by
  intro h
  have h1 : star (w 0)=1 := (sub_eq_zero.mp h).symm
  have h2 : w 0=1 := by simpa using congrArg star h1
  have h3 : star ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w) ⬝ᵥ ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w)=0 := by
    rw [reflector_dot w hw,h1,h2]
    ring
  let d := (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w
  have hn : ∑ i,Complex.normSq (d i)=0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_zero]
    change star d ⬝ᵥ d=0 at h3
    rw [← h3]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change (Complex.normSq (d i):ℂ)=star (d i)*d i
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  have hz : (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w=0 := by
    change d=0
    funext i
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _=>Complex.normSq_nonneg _)).mp hn i (Finset.mem_univ i))
  exact hne (sub_eq_zero.mp hz).symm

/-- Explicit complex rank-one unitary section at the distinguished
first vector; the exceptional point already equal to it uses identity. -/
def firstColumnSection {n : ℕ} (w : Fin (n+1)→ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  if w=(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ) then 1 else
    1-(1-star (w 0))⁻¹ • Matrix.vecMulVec ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w) (star ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w))

@[fun_prop] theorem measurable_firstColumnSection (n : ℕ) :
    Measurable (firstColumnSection (n:=n)) := by
  unfold firstColumnSection
  apply Measurable.ite (measurableSet_singleton _)
  · exact measurable_const
  · apply Measurable.of_eval_matrix
    intro i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,
      Pi.sub_apply,Pi.star_apply]
    fun_prop

theorem firstColumnSection_unitary {n : ℕ} (w : Fin (n+1)→ℂ) (hw : star w ⬝ᵥ w=1) :
    firstColumnSection w∈Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  by_cases he : w=(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)
  · simp [firstColumnSection,he]
  let d := (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w
  let c := 1-star (w 0)
  let R := Matrix.vecMulVec d (star d)
  have hc : c≠0 := reflector_denom w hw he
  have hc' : star c≠0 := by simpa using hc
  have hd : star d ⬝ᵥ d=c+star c := by
    simpa [d,c,star_sub] using reflector_dot w hw
  have hr : Rᴴ=R := by
    ext i j
    simp [R,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_mul,mul_comm]
  have hrr : R*R=(c+star c) • R := by
    unfold R
    rw [Matrix.vecMulVec_mul_vecMulVec,hd]
    ext i j
    simp [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (firstColumnSection w)ᴴ*firstColumnSection w=1
  rw [firstColumnSection,if_neg he]
  change (1-c⁻¹ • R)ᴴ*(1-c⁻¹ • R)=1
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,hr,star_inv₀]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.smul_mul,Matrix.mul_smul,hrr,smul_smul,smul_smul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [hc,hc']
  <;> ring

theorem firstColumnSection_first {n : ℕ} (w : Fin (n+1)→ℂ) (hw : star w ⬝ᵥ w=1) :
    firstColumnSection w *ᵥ (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)=w := by
  by_cases he : w=(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)
  · rw [firstColumnSection,if_pos he,Matrix.one_mulVec,he]
  let d := (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w
  let c := 1-star (w 0)
  have hc : c≠0 := reflector_denom w hw he
  have hd : star d ⬝ᵥ (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)=c := by
    change star ((Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)-w) ⬝ᵥ (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)=_
    rw [star_sub,star_firstVector,sub_dotProduct]
    unfold c
    simp [dotProduct_single]
  rw [firstColumnSection,if_neg he]
  change (1-c⁻¹ • Matrix.vecMulVec d (star d))*ᵥ(Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ)=_
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,Matrix.vecMulVec_mulVec,hd]
  ext i
  change (Pi.single (0 : Fin (n+1)) (1 : ℂ) : Fin (n+1)→ℂ) i-c⁻¹*(d i*c)=w i
  dsimp [d]
  field_simp [hc]
  <;> ring

/-- Block-diagonal extension fixing the distinguished first vector. -/
def headExtend {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun i j=>Fin.cases (Fin.cases 1 (fun _=>0) j)
    (fun i'=>Fin.cases 0 (fun j'=>A i' j') j) i

@[simp] theorem headExtend_zero_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    headExtend A 0 0=1 := rfl
@[simp] theorem headExtend_zero_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    headExtend A 0 j.succ=0 := rfl
@[simp] theorem headExtend_succ_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    headExtend A i.succ 0=0 := rfl
@[simp] theorem headExtend_succ_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    headExtend A i.succ j.succ=A i j := rfl

@[simp] theorem headExtend_one (n : ℕ) :
    headExtend (1:Matrix (Fin n) (Fin n) ℂ)=1 := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;> simp [Matrix.one_apply,ne_comm]

theorem headExtend_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    headExtend (A*B)=headExtend A*headExtend B := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ]

theorem headExtend_adjoint {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (headExtend A)ᴴ=headExtend Aᴴ := by
  ext i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j <;> simp [Matrix.conjTranspose_apply]

theorem headExtend_unitary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A∈Matrix.unitaryGroup (Fin n) ℂ) :
    headExtend A∈Matrix.unitaryGroup (Fin (n+1)) ℂ := by
  have h : Aᴴ*A=1 := Matrix.mem_unitaryGroup_iff'.mp hA
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change (headExtend A)ᴴ*headExtend A=1
  rw [headExtend_adjoint,← headExtend_mul,h,headExtend_one]

@[fun_prop] theorem continuous_headExtend (n : ℕ) :
    Continuous (headExtend (n:=n)) := by
  apply continuous_matrix
  intro i j
  refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · simp only [headExtend_succ_succ];fun_prop

theorem headExtend_first {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    headExtend A *ᵥ Pi.single 0 1=Pi.single 0 1 := by
  ext i
  refine Fin.cases ?_ (fun i=>?_) i <;> simp [Matrix.mulVec,dotProduct_single]

/-- The unitary block extension is the actual embedded stabilizer. -/
def headExtendU {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin (n+1)) ℂ :=
  ⟨headExtend U.val,headExtend_unitary U.val U.prop⟩

theorem headExtendU_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    headExtendU (U*V)=headExtendU U*headExtendU V := Subtype.ext (headExtend_mul _ _)

@[fun_prop] theorem continuous_headExtendU (n : ℕ) : Continuous (headExtendU (n:=n)) := by
  apply Continuous.subtype_mk
  exact (continuous_headExtend n).comp continuous_subtype_val

end TruthMines.Core.Probability.GaussianSpectral.FiniteOPUC

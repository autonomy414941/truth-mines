module

public import TruthMines.Results.Depolarizing.Kernels
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Positivity of the two kernels and of their operator-valued forms

Each local kernel is a Gram matrix. Products are positive by the Schur
product theorem. The final contraction with square matrices is a sum
of positive matrices, one for each row.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder Matrix

private theorem ones_psd (α : Type*) [Finite α] :
    (Matrix.of fun _ _ : α => (1:ℂ)).PosSemidef := by
  convert posSemidef_vecMulVec_self_star (fun _ : α => (1:ℂ)) using 1
  ext
  simp [vecMulVec]

private theorem common_psd :
    (Matrix.of fun i j : Letter => (kernel 1 i j:ℂ)).PosSemidef := by
  convert posSemidef_vecMulVec_self_star (fun i : Letter => if i = 0 then (0:ℂ) else 1) using 1
  ext i j
  simp [kernel, vecMulVec]
  split_ifs <;> simp_all

private theorem contrast_psd :
    (Matrix.of fun i j : Letter => (kernel 2 i j:ℂ)).PosSemidef := by
  let D : Matrix (Fin 3) Letter ℂ := !![0,1,-1,0; 0,0,1,-1; 0,-1,0,1]
  convert (posSemidef_conjTranspose_mul_self D).smul (by norm_num : (0:ℝ) ≤ 1/2) using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_three, kernel, Complex.real_smul]

theorem local_psd (r : Fin 3) :
    (Matrix.of fun i j : Letter => (kernel r i j:ℂ)).PosSemidef := by
  fin_cases r
  · simpa [kernel] using ones_psd Letter
  · exact common_psd
  · exact contrast_psd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem tensor_psd (f : ι → Fin 3) :
    (Matrix.of fun P Q : Word ι => (tensorKernel f P Q : ℂ)).PosSemidef := by
  suffices hh : ∀ S : Finset ι, (Matrix.of fun P Q : Word ι =>
      ((∏ i ∈ S, kernel (f i) (P i) (Q i) : ℝ):ℂ)).PosSemidef from hh Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using ones_psd (Word ι)
  | @insert i S hi ih =>
    convert ((local_psd (f i)).submatrix (fun P : Word ι => P i)).hadamard ih using 1
    ext P Q
    simp [Finset.prod_insert hi, hadamard_apply]

def combine (w : (ι → Fin 3) → ℝ) : Matrix (Word ι) (Word ι) ℂ :=
  ∑ f, w f • Matrix.of (fun P Q => (tensorKernel f P Q:ℂ))

theorem combine_apply (w : (ι → Fin 3) → ℝ) (P Q : Word ι) :
    combine w P Q = ((∑ f, w f * tensorKernel f P Q:ℝ):ℂ) := by
  simp [combine, Matrix.sum_apply, Complex.real_smul]

theorem combine_psd {w : (ι → Fin 3) → ℝ} (hw : ∀ f, 0 ≤ w f) :
    (combine w).PosSemidef :=
  posSemidef_sum _ fun f _ => (tensor_psd f).smul (hw f)

section Operator
variable {α β : Type*} [Fintype α] [Fintype β]

def form (H : Matrix α α ℂ) (X : α → Matrix β β ℂ) : Matrix β β ℂ :=
  ∑ i, ∑ j, H i j • ((X i)ᴴ * X j)

theorem form_psd {H : Matrix α α ℂ} (h : H.PosSemidef) (X : α → Matrix β β ℂ) :
    (form H X).PosSemidef := by
  let R (k : β) := Matrix.of fun i j => X i k j
  have he : form H X = ∑ k, (R k)ᴴ * H * R k := by
    ext i j
    simp only [form, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, R, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun k b => ∑ a, star (X a k i) * H a b * X b k j)]
    conv_rhs => enter [2,b]; rw [Finset.sum_comm]
    rw [Finset.sum_comm (f := fun b a => ∑ k, star (X a k i) * H a b * X b k j)]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact posSemidef_sum _ fun k _ => h.conjTranspose_mul_mul_same (R k)

end Operator

end TruthMines.Results.Depolarizing

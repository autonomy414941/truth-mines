module

public import TruthMines.Results.CapacityLift.Wheel
public import TruthMines.Core.Combinatorics.PentagonKernel
import Mathlib.Tactic.NormNum

/-! A Lovász certificate for the wheel, extending the pentagon matrix.
The two exceptional directions handle the join and the common entry. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Real SimpleGraph TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel Matrix
namespace TruthMines.Results.CapacityLift

namespace Wheel

def oneDir (v : Point → ℝ) : Mat Point := of fun i j => v i * v j

theorem oneDir_psd (v : Point → ℝ) : (oneDir v).PosSemidef := by
  apply psd (fun _ _ => mul_comm ..)
  intro x
  convert sq_nonneg (∑ i, x i * v i) using 1
  unfold form
  rw [sq,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

def sign (x : Point) : ℝ := x.elim (√5) (fun _ => -1)
def mask (x : Point) : ℝ := x.elim 0 (fun _ => 1)
def proj (x : Point) : Site := x.getD 0

def kernel : Mat Point := flat _ 1 + (1/√5 : ℝ) • oneDir sign +
  (1 + 1/√5 : ℝ) • ((oneDir mask) ⊙ W.submatrix proj proj)

theorem dominates : (kernel - flat _ 1).PosSemidef := by
  rw [kernel,add_assoc,add_sub_cancel_left]
  exact ((oneDir_psd sign).smul (by positivity)).add
    (((oneDir_psd mask).hadamard (W_psd.submatrix proj)).smul (by positivity))

theorem diagonal (x : Point) : kernel x x = 1 + √5 := by
  cases x <;> simp [kernel, oneDir, mask, proj, sign, W, beta] <;> field_simp
  · exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)).symm
  · ring

theorem edge (x y : Point) (e : graph.Adj x y) : kernel x y = 0 := by
  cases x <;> cases y
  · exact e.elim
  · simp [kernel,oneDir,mask,sign]
  · simp [kernel,oneDir,mask,sign]
  rename_i i j
  have en : Near i j := (near_iff_add _ _).mpr e
  simp [kernel,oneDir,mask,proj,sign,W,near_ne i j en,en]

theorem bound {I : Type} [Fintype I] {n : ℕ} (w : I → Fin n → Point)
    (c : IsCode graph w) : (Fintype.card I : ℝ) ≤ (1+√5)^n := by
  have h := tensor_le (flat_psd (by norm_num : (0:ℝ) ≤ 1)) dominates n
  rw [tensor_flat,one_pow] at h
  have h' : (tensor kernel n).submatrix w w = (1+√5 : ℝ)^n • IdK I := by
    ext a b
    by_cases ne : a = b
    · subst b
      simp [tensor_apply,diagonal,IdK]
    obtain ⟨i,e⟩ := c a b ne
    simp only [submatrix_apply, tensor_apply, IdK, Matrix.one_apply, ite_eq_right ne, Matrix.smul_apply,
      smul_eq_mul, mul_zero]
    exact prod_eq_zero (mem_univ i) (edge _ _ e)
  have he := total_le (A := flat I 1) (B := (tensor kernel n).submatrix w w) (h.submatrix w)
  rw [h'] at he
  simp [total,IdK, Matrix.one_apply,mul_ite] at he
  rcases isEmpty_or_nonempty I with _ | _
  · simp; positivity
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card I : ℝ))).mp he

end Wheel

end TruthMines.Results.CapacityLift

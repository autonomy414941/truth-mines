module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.StrictCircle.Block
public import TruthMines.Results.FractionalSpectrum.InputBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pull back the positive pentagon kernel along the site map. On
its support we can tilt the input distance using the signed matrix
of the fractional spectrum separation. -/

@[expose] public noncomputable section

open scoped Classical
open Finset TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel TruthMines.Results.FractionalSpectrum Matrix
namespace TruthMines.Results.StrictCircle

open scoped Matrix

namespace Block

variable {n : ℕ} {I : Type} (B : Block I n)

def label (x : I) : (Fin n → (Y 1)) := fun i => (B.dst x i,0)

def K (z : ℝ) : Mat I := (tensor (kernel 1 z) n).submatrix B.label B.label

theorem K_entry (z : ℝ) (x y : I) :
    B.K z x y = ∏ i, kernel 1 z (B.dst x i,0) (B.dst y i,0) := rfl

theorem K_diag (z : ℝ) (x : I) : B.K z x x = 1 := by simp [K_entry,kernel_diag]

theorem K_psd : (B.K beta).PosSemidef :=
  (tensor_psd (kernel_psd (by decide : 0 < 1)) n).submatrix _

theorem K_nn {z : ℝ} (hz : 0 ≤ z) (x y : I) : 0 ≤ B.K z x y :=
  by rw [K_entry]; exact prod_nonneg fun _ _ => kernel_nonneg hz _ _

theorem K_support {z : ℝ} {x y : I} (h : B.K z x y ≠ 0) : linked (B.dst x) (B.dst y) := by
  intro i
  rw [K_entry] at h
  have p := kernel_support (i := (B.dst x i,(0 : Fin 1))) (j := (B.dst y i,(0 : Fin 1))) (z := z)
    (fun e => h (prod_eq_zero (mem_univ i) e))
  exact p.imp (congrArg Prod.fst) id

theorem K_on {x y : I} (e : linked (B.dst x) (B.dst y)) (z : ℝ) :
    B.K z x y = tilt z (B.dst x) (B.dst y) := by
  rw [K_entry,tilt]
  apply prod_congr rfl
  intro i _
  rcases e i with h|h
  · rw [h,kernel_diag,ite_eq_left rfl]
  · rw [kernel_near z h,ite_eq_right (near_ne _ _ h)]
    simp

def Xtilt (u : ℝ) : Mat I :=
  of fun x y => B.K beta x y * tilt u (B.src x) (B.src y)

def Z : Mat I := of fun x y =>
  if linked (B.dst x) (B.dst y) then tilt beta (B.src x) (B.src y) else 0

theorem X_nn {u : ℝ} (hu : 0 < u) (x y : I) : 0 ≤ B.Xtilt u x y :=
  mul_nonneg (B.K_nn beta_pos.le _ _) (tilt_pos hu _ _).le

theorem Z_nn (x y : I) : 0 ≤ B.Z x y :=
  ite_nonneg (tilt_pos beta_pos _ _).le le_rfl

theorem X_eq (u : ℝ) :
    B.Xtilt u = B.K beta ⊙ (tensor (signed u) n).submatrix B.src B.src := by
  ext x y
  simp only [Xtilt,of_apply,hadamard_apply,submatrix_apply,tensor_apply,tilt]
  by_cases h : B.K beta x y = 0
  · simp [h]
  congr 1
  apply prod_congr rfl
  intro i _
  rcases (B.ordinary (B.K_support h)).2 i with e|e
  · rw [e,ite_eq_left rfl,signed_same]
  · rw [ite_eq_right (near_ne _ _ e),signed_near u e]

theorem coincident : B.K beta ⊙ (IdK _).submatrix B.src B.src = IdK I := by
  ext x y
  by_cases e : x = y
  · subst y; simp [K_diag,IdK]
  by_cases h : B.K beta x y = 0
  · simp [h,IdK, Matrix.one_apply,e]
  have z : B.src x ≠ B.src y := fun he => e (B.exactInput _ _ (B.ordinary (B.K_support h)).1 he)
  simp [IdK,z,e]

variable [Fintype I]

theorem K_lower :
    (Fintype.card I : ℝ) * (Fintype.card I * (rowWeight beta / 5)^n) ≤ total (B.K beta) := by
  have p := kernel_lower (by decide : 0 < 1)
  rw [Nat.cast_one,mul_one] at p
  have h := tensor_le (flat_psd (div_nonneg (rowWeight_pos beta_pos.le).le (by norm_num))) p n
  rw [tensor_flat] at h
  have t := total_le (A := flat _ ((rowWeight beta/5)^n)) (B := B.K beta) (h.submatrix B.label)
  simpa only [total,flat_apply,of_apply,sum_const,card_univ,nsmul_eq_mul] using t

theorem X_upper {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ 2) :
    total (B.Xtilt u) ≤ Fintype.card I * rowWeight (beta*u)^n := by
  have h := ((signed_bound hu hu').power n).pull B.src
  rw [X_eq]
  refine (weighted_le h.1 B.K_psd).trans (le_of_eq ?_)
  rw [tensor_smul,tensor_IdK]
  have e : B.K beta ⊙ ((rowWeight (beta*u)^n) • IdK _).submatrix B.src B.src =
      rowWeight (beta*u)^n • IdK I := by
    conv_rhs => rw [← B.coincident]
    ext
    simp
    ring
  rw [e]
  simp [total,IdK, Matrix.one_apply,mul_ite]

end Block

end TruthMines.Results.StrictCircle

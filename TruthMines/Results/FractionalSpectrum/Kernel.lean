module

public import TruthMines.Core.Combinatorics.PentagonKernel
public import TruthMines.Results.FractionalSpectrum.Graphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of positive kernels. Increasing the weight on pentagon
neighbors decreases the kernel after normalization by the row sum. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n : ℕ}

def layer (d : ℕ) : Mat (Y d) := of fun i j => neighbors i.1 j.1 / d
def kernel (d : ℕ) (z : ℝ) : Mat (Y d) := IdK _ + z • layer d

theorem kernel_eq (z : ℝ) (i j : Y d) : kernel d z i j =
    (if i = j then 1 else 0) + (if Near i.1 j.1 then z / d else 0) := by
  simp [kernel, layer, IdK, Matrix.one_apply, neighbors, SimpleGraph.adjMatrix_apply]
  split_ifs <;> ring

theorem kernel_nonneg {z : ℝ} (hz : 0 ≤ z) (i j : Y d) : 0 ≤ kernel d z i j := by
  rw [kernel_eq]
  split_ifs <;> positivity

theorem kernel_diag (z : ℝ) (i : Y d) : kernel d z i i = 1 := by
  simp [kernel_eq]

theorem kernel_near (z : ℝ) {i j : Y d} (h : Near i.1 j.1) :
    kernel d z i j = z / d := by
  have hn : i ≠ j := fun e => near_ne _ _ h (congrArg Prod.fst e)
  simp [kernel_eq, hn, h]

theorem kernel_support {z : ℝ} {i j : Y d} (h : kernel d z i j ≠ 0) :
    i = j ∨ Near i.1 j.1 := by
  by_contra! h'
  simp [kernel_eq, h'.1, h'.2] at h

theorem layer_bound (hd : 0 < d) : Sandwich (layer d) ((2 : ℝ) • IdK (Y d)) := by
  apply regular
  · intro i j
    simp only [layer, of_apply, neighbors_eq i.1 j.1]
  · intro i j
    exact div_nonneg (neighbors_pos _ _) (Nat.cast_nonneg _)
  · intro i
    have h : (0 : ℝ) < d := by exact_mod_cast hd
    rw [Fintype.sum_prod_type]
    simp [layer, mul_div_cancel₀ _ h.ne', neighbors_row]

theorem kernel_lower (hd : 0 < d) :
    (kernel d beta - flat _ (rowWeight beta / (5*d))).PosSemidef := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let : NeZero d := ⟨hd.ne'⟩
  have h := (IdK_psd Site).submatrix (@Prod.fst Site (Fin d)) |>.hadamard
    ((variance (Fin d)).submatrix Prod.snd)
  convert h.add ((P_psd.submatrix Prod.fst).smul (by positivity : 0 ≤ 1/(d : ℝ))) using 1
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases a : i = j <;> by_cases b : u = v <;>
    simp [kernel, P, IdK, layer, a, b] <;> field_simp <;> ring

theorem kernel_psd (hd : 0 < d) : (kernel d beta).PosSemidef := by
  have hr : 0 < rowWeight beta := by unfold rowWeight; linarith [beta_pos]
  simpa using (kernel_lower hd).add (flat_psd (by positivity : 0 ≤ rowWeight beta / (5*d)))

theorem kernel_order (hd : 0 < d) {x y : ℝ} (h : x ≤ y) :
    (rowWeight y • kernel d x - rowWeight x • kernel d y).PosSemidef := by
  convert (layer_bound hd).1.smul (sub_nonneg.mpr h) using 1
  ext
  simp [kernel, rowWeight]
  ring

theorem kernel_psd_of_le (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (h : x ≤ beta) :
    (kernel d x).PosSemidef := by
  have hr := rowWeight_pos beta_pos.le
  have e := (kernel_order hd h).add ((kernel_psd hd).smul (rowWeight_pos hx).le)
  rw [sub_add_cancel] at e
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using e.smul (inv_nonneg.mpr hr.le)

theorem tensor_order (hd : 0 < d) {x : ℝ} (hx : 1/2 ≤ x) (h : x ≤ beta) (n : ℕ) :
    (rowWeight x ^ n • tensor (kernel d (1/2)) n -
      (2 : ℝ)^n • tensor (kernel d x) n).PosSemidef := by
  have h' := (kernel_psd_of_le hd (by linarith : 0 ≤ x) h).smul
    (rowWeight_pos (by norm_num : (0 : ℝ) ≤ 1/2)).le
  have p := tensor_le h' (kernel_order hd hx) n
  rwa [tensor_smul, tensor_smul, show rowWeight (1/2) = 2 by norm_num [rowWeight]] at p

end TruthMines.Results.FractionalSpectrum

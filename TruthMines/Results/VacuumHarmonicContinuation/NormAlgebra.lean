module

public import TruthMines.Results.VacuumHarmonicContinuation.WaveForce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Euclidean pairing and the split at a spatial slice -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

variable {A B : Arr r} {x : ℝ}

def ip (A B : Arr r) := ∑ I, A I * B I

theorem ip_comm (A B : Arr r) : ip A B = ip B A :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_self (A : Arr r) : ip A A = size A ^ 2 := by
  rw [size_sq]
  simp only [ip,sq]

theorem ip_size (A B : Arr r) : |ip A B| ≤ size A * size B := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (size_nn A) (size_nn B))).mp
  rw [sq_abs,mul_pow,size_sq,size_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem ip_add (A B C : Arr r) : ip (A+B) C = ip A C + ip B C := by
  simp only [ip,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem ip_add_right (A B C : Arr r) : ip A (B+C) = ip A B + ip A C := by
  simp only [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem ip_sub (A B C : Arr r) : ip (A-B) C = ip A C - ip B C := by
  simp only [ip,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ip_fin {ι : Type*} [Fintype ι] (F : ι → Arr r) (k : ι → ℝ) (B : Arr r) :
    ip (fun I => ∑ j, k j * F j I) B = ∑ j, k j * ip (F j) B := by
  simp only [ip,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem size_add (A B : Arr r) : size (A+B) ≤ size A + size B := by
  apply (sq_le_sq₀ (size_nn _) (add_nonneg (size_nn _) (size_nn _))).mp
  rw [← ip_self,ip_add,ip_add_right,ip_add_right,ip_self,ip_self,ip_comm B A]
  linarith only [(le_abs_self _).trans (ip_size A B)]

theorem Fits.size_le (h : Fits A x) : size A ≤ 2^r*x := by
  have hx := h.nn
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _ : Fin r → Idx, x^2 := Finset.sum_le_sum fun I _ =>
      (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (h I) _)
    _ = (2^r*x)^2 := by
      rw [mul_pow,← pow_mul,mul_comm r, pow_mul]
      norm_num [Idx]

theorem rows_pair (A B : Arr (r+1)) : ip A B = ∑ i, ip (row A i) (row B i) :=
  sum_fin_fun_succ4 (fun I => A I * B I)

def side (A : Arr (r+1)) := Real.sqrt (∑ i : J, size (row A i.succ)^2)

theorem side_nn (A : Arr (r+1)) : 0 ≤ side A := Real.sqrt_nonneg _

theorem side_sq (A : Arr (r+1)) : side A ^ 2 = ∑ i : J, size (row A i.succ)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem size_split (A : Arr (r+1)) : size A ^ 2 = size (row A 0)^2 + side A^2 := by
  rw [← ip_self,rows_pair,Fin.sum_univ_succ,side_sq]
  simp only [ip_self]

theorem size_parts (A : Arr (r+1)) : size A ≤ size (row A 0) + side A := by
  apply (sq_le_sq₀ (size_nn _) (add_nonneg (size_nn _) (side_nn _))).mp
  rw [size_split]
  nlinarith only [mul_nonneg (size_nn (row A 0)) (side_nn A)]

theorem cut_spatial (A : Arr (r+1)) (i : J) : size (row A i.succ) ≤ side A :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i : J => size (row A i.succ)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem side_le (A : Arr (r+1)) : side A ≤ size A := by
  apply (sq_le_sq₀ (side_nn _) (size_nn _)).mp
  rw [size_split]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem cut_size (A : Arr (r+1)) (i : Idx) : size (row A i) ≤ size A := by
  apply (sq_le_sq₀ (size_nn _) (size_nn _)).mp
  rw [← ip_self A,rows_pair]
  simp only [ip_self]
  exact Finset.single_le_sum (f := fun j => size (row A j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation

module

public import TruthMines.Results.CriticalFourierDisk.Drift

/-!
# Subdividing the part of a segment inside a mask
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier
open Finset

variable {d m N i M j : ℕ} {p : ℝ} {P : Gauge} (E : Envelope d m P) (G : Growth P p)

def stepAt (M : ℕ) (z : Space d) (j : ℕ) := ((j:ℝ)/M) • z

lemma step_end (z : Space d) (hM : 0 < (M:ℝ)) : stepAt M z M = z := by
  rw [stepAt,div_self hM.ne',one_smul]

lemma step_dist (x z : Space d) (M j : ℕ) :
    dist (x + stepAt M z j) (x + stepAt M z (j+1)) = ‖z‖ / M := by
  rw [dist_add_left,dist_comm,dist_eq_norm,stepAt,stepAt,← sub_smul]
  push_cast
  rw [← sub_div,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity)]
  ring

lemma step_tail (x z : Space d) (hM : 0 < (M:ℝ)) (hj : j ≤ M) :
    dist (x+z) (x + stepAt M z j) ≤ ‖z‖ := by
  have hc : (j:ℝ)/M ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast hj)
  rw [dist_add_left,dist_eq_norm,stepAt,show z - ((j:ℝ)/M) • z = (1 - (j:ℝ)/M) • z by
    rw [sub_smul,one_smul],norm_smul,Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))

lemma sum_square (M : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range M, f j)^2 ≤ M * ∑ j ∈ range M, f j ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (range M) (fun _ => (1:ℝ)) f

include G

lemma increment_sq (hi : i ≤ N+1) {z : Space d} (hz : ‖z‖ ≤ width i)
    (hM : 0 < (M:ℝ)) (h : ‖z‖/M ≤ scale (N+1)) (x : Space d) :
    (increment E N i x z)^2 ≤
      M * (coefficient P i / M)^2 * ∑ j ∈ range M, part E p N i (x + stepAt M z j) := by
  rw [increment,mul_pow]
  by_cases hm : mask E N i (x+z) = 0
  · rw [hm,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => part_nn ..)
  have he := pow_le_pow_left₀ (abs_nonneg _) (mask_bound E N i (x+z)) 2
  rw [sq_abs,one_pow] at he
  refine (mul_le_of_le_one_right (sq_nonneg _) he).trans ?_
  let f := fun j => E.mid (x + stepAt M z j)
  have hl := sum_square M (fun j => f (j+1)-f j)
  rw [sum_range_sub f,show f M = E.mid (x+z) by simp [f,step_end _ hM],
    show f 0 = E.mid x by simp [f,stepAt],sub_sq_comm] at hl
  refine hl.trans ?_
  rw [mul_assoc,Finset.mul_sum (range M) _ ((coefficient P i / M)^2)]
  apply mul_le_mul_of_nonneg_left _ hM.le
  refine sum_le_sum fun j hj => drift_charge E G
    (ap_limit E hi hm ((step_tail x z hM (mem_range.mp hj).le).trans hz)) ?_ ?_
  · rwa [step_dist]
  rw [step_dist]
  exact div_le_div_of_nonneg_right (hz.trans (by unfold reach; linarith [width_pos i])) hM.le

theorem increment_integral (hi : i ≤ N+1) {z : Space d} (hz : ‖z‖ ≤ width i) :
    (∫ x, increment E N i x z ^ 2) ≤ coefficient P i ^ 2 * amount E p N i := by
  obtain ⟨M,hM⟩ := exists_nat_gt (‖z‖ / scale (N+1))
  have hm := (div_nonneg (norm_nonneg _) (scale_pos _).le).trans_lt hM
  have he := increment_sq E G hi hz hm ((div_le_iff₀' hm).mpr
    ((div_lt_iff₀ (scale_pos _)).mp hM).le)
  have ht (j : ℕ) (_ : j ∈ range M) := (part_int E p N i).comp_add_right (stepAt M z j)
  have hu := (integrable_finsetSum _ ht).const_mul ((M:ℝ) * (coefficient P i / M)^2)
  have hl := hu.mono' (f := fun x => increment E N i x z ^ 2)
    (by unfold increment; fun_prop)
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact he x)
  refine (integral_mono hl hu he).trans_eq ?_
  rw [integral_const_mul,integral_finsetSum _ ht]
  simp only [integral_add_right_eq_self,sum_const,card_range,nsmul_eq_mul,amount]
  field_simp

end TruthMines.CriticalFourierDisk

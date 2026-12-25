module

public import TruthMines.Results.DiffusionSingularity.Auxiliaries

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

open Form
namespace Aux
variable {P : Cone Coord} (B : Box P)

include B

lemma right_ok : Test P right := by
  left
  refine ⟨?_, B.bdd_residual _ _⟩
  obtain ⟨a,b,ha,hb⟩ := B.u_safe
  exact (hb.scale tiny_pos.le).safe (mul_pos tiny_pos ha)

lemma inner_ok : Test P inner := by
  apply test_of_source B inner (A := C (1/16)*(base (1/100)+loss (1/100))) (l := 1/100)
    _ _ (by norm_num) (B.small_loss.weaken (by norm_num) le_rfl) (by norm_num)
  · simp only [raw, diff, residual_add, for_V, for_const, val_add, val_K, val_V]
    ring
  · apply ((B.small_base.add B.small_loss).scale
      (show (0:ℝ) ≤ 1/16 by norm_num)).weaken <;> norm_num

lemma outer_ok : Test P outer := by
  apply test_of_source B outer (A := C (9/4)*(base (1/100)+loss (1/100))) (l := 1)
    _ _ (by norm_num) (B.small_loss.weaken (by norm_num) le_rfl) (by norm_num)
  · simp only [raw, diff, residual_sub, for_V, for_const, val_sub, val_K, val_V]
    ring
  · apply ((B.small_base.add B.small_loss).scale
      (show (0:ℝ) ≤ 9/4 by norm_num)).weaken <;> norm_num

lemma near_ok : Test P near := by
  apply test_of_inflow B near
  simp only [raw, diff, residual_add, for_W, for_const, zero_add]
  apply (B.small_base.scale (show (0:ℝ) ≤ 1/128 by norm_num)).weaken <;> norm_num

lemma far_ok : Test P far := by
  apply test_of_inflow B far
  simp only [raw, diff, residual_sub, for_W, for_const, sub_zero]
  apply (B.small_base.scale (show (0:ℝ) ≤ 2 by norm_num)).weaken <;> norm_num

lemma joint_ok : Test P joint := by
  apply test_of_source B joint (A := C (1/64)*base (1/100)+(w+C (1/64))*loss (1/100))
    (l := 1/1000) _ _ (by norm_num) (B.small_loss.weaken (by norm_num) le_rfl) (by norm_num)
  · simp only [raw,diff,residual_sub,residual_add,residual_scale,for_W,for_const,for_V,
      val_add,val_mul,val_sub,val_K,val_W,val_V]
    ring
  · apply ((B.small_base.scale (show (0:ℝ) ≤ 1/64 by norm_num)).add
      ((B.hw.add (P.bound_self _)).mul_nn B.small_loss (by norm_num) (by norm_num))).weaken
      <;> norm_num

end Aux

end TruthMines.Results.DiffusionSingularity

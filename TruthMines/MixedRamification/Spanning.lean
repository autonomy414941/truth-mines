module

public import TruthMines.MixedRamification.Lorentz

/-!
# The distinguished eigenspace is exactly three-dimensional

Spanning is proved in the real scalar extension, by projecting the
rational frame and using the quadratic relation on its conjugate.
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

theorem project_add (x y : Six) : project (x+y) = project x + project y := by
  simp only [project, map_add, TensorProduct.tmul_add]
  abel

theorem project_scale (c : ℚ) (x : Six) : project (c • x) = (c : ℝ) • project x := by
  simp only [project, map_smul, TensorProduct.tmul_smul, smul_add, TensorProduct.smul_tmul',
    Rat.smul_def, smul_eq_mul]

theorem project_sqrt (x : Six) : project (sqrtFive x) = t • project x := by
  rw [project, square_five, project, smul_add, TensorProduct.smul_tmul' t,
    TensorProduct.smul_tmul' t, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Rat.smul_def, smul_eq_mul, smul_eq_mul, ← sq, t_square, mul_one, mul_one, add_comm]
  norm_num

theorem project_mem (x : Six) : project x ∈ LinearMap.range frame := by
  have ht : project axis ∈ LinearMap.range frame := by
    refine ⟨![Real.sqrt (-qR (project axis)),0,0], ?_⟩
    simp [frame, timeAxis, smul_inv_smul₀ (Real.sqrt_pos.mpr (neg_pos.mpr time_negative)).ne']
  have he : project row ∈ LinearMap.range frame := by
    refine ⟨![0,Real.sqrt (qR (project row)),0], ?_⟩
    simp [frame, east, smul_inv_smul₀ (Real.sqrt_pos.mpr east_positive).ne']
  have hn : project column ∈ LinearMap.range frame := by
    refine ⟨![0,0,Real.sqrt (qR (project column))], ?_⟩
    simp [frame, north, smul_inv_smul₀ (Real.sqrt_pos.mpr column_positive).ne']
  rw [coordinates x]
  simp only [project_add, project_scale, project_sqrt]
  repeat' first | assumption | apply Submodule.add_mem | apply Submodule.smul_mem

theorem frame_range (x : RV) :
    x ∈ LinearMap.range frame ↔ sqrtFive.baseChange ℝ x = t • x := by
  constructor
  · rintro ⟨v,rfl⟩
    exact frame_eigen v
  intro h
  have e (y : RV) : t • y + sqrtFive.baseChange ℝ y ∈ LinearMap.range frame := by
    induction y using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [smul_add, map_add, add_add_add_comm]
      exact (LinearMap.range frame).add_mem ha hb
    | tmul c u =>
      have f := (LinearMap.range frame).smul_mem c (project_mem u)
      rw [project, smul_add, TensorProduct.smul_tmul' c, TensorProduct.smul_tmul' c,
        smul_eq_mul, smul_eq_mul, mul_one, mul_comm c t] at f
      rw [LinearMap.baseChange_tmul, TensorProduct.smul_tmul' t, smul_eq_mul]
      exact f
  have g := e x
  rw [h, ← add_smul] at g
  have ht : t+t ≠ 0 := by linarith [t_bounds.1]
  exact (LinearMap.range frame).smul_mem_iff ht |>.mp g

end Family

end

end TruthMines.MixedRamification

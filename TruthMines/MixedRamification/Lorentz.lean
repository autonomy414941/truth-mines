module

public import TruthMines.MixedRamification.Rigidity
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Real multiplication planes in the full Kuga–Satake model

Use the same real tensor product as in the comparison theorem. The
normalized frame identifies the whole distinguished eigenspace with
a three-space of signature (2,1).
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

open KS
open scoped TensorProduct

namespace Family

abbrev space := Fin 3 → ℝ
abbrev qR := Q.baseChange ℝ

def timeAxis : RV := (Real.sqrt (-qR (project axis)))⁻¹ • project axis
def east : RV := (Real.sqrt (qR (project row)))⁻¹ • project row
def north : RV := (Real.sqrt (qR (project column)))⁻¹ • project column

theorem time_negative : qR (project axis) < 0 := by
  rw [axis_value]
  linarith [t_bounds.2]

theorem east_positive : 0 < qR (project row) := by
  rw [row_value]
  linarith [t_bounds.1]

theorem time_norm : qR timeAxis = -1 := by
  have hp := neg_pos.mpr time_negative
  rw [timeAxis, QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, Real.sq_sqrt hp.le,
    inv_neg, neg_mul, inv_mul_cancel₀ time_negative.ne]

theorem east_norm : qR east = 1 := normalize east_positive
theorem north_norm : qR north = 1 := normalize column_positive

theorem east_time : qR.polarBilin east timeAxis = 0 := by
  rw [east, timeAxis, map_smul, map_smul, LinearMap.smul_apply, row_axis, smul_zero, smul_zero]

theorem east_north : qR.polarBilin east north = 0 := by
  rw [east, north, map_smul, map_smul, LinearMap.smul_apply, row_column, smul_zero, smul_zero]

theorem time_north : qR.polarBilin timeAxis north = 0 := by
  rw [timeAxis, north, map_smul, map_smul, LinearMap.smul_apply, axis_column, smul_zero, smul_zero]

def frame : space →ₗ[ℝ] RV where
  toFun x := x 0 • timeAxis + x 1 • east + x 2 • north
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' r x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_smul,smul_add]

def lorentz (x y : space) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2

theorem frame_eigen (x : space) : sqrtFive.baseChange ℝ (frame x) = t • frame x := by
  have e (v : Six) (r s : ℝ) :
      sqrtFive.baseChange ℝ (r • s • project v) = t • r • s • project v := by
    rw [map_smul, map_smul, project_eigen, smul_comm s t, smul_comm r t]
  simp only [frame, LinearMap.coe_mk, AddHom.coe_mk, timeAxis, east, north, map_add, e, smul_add]

theorem frame_pair (x y : space) :
    qR.polarBilin (frame x) (frame y) = -2 * lorentz x y := by
  have e (a b : RV) : qR.polarBilin a b = qR.polarBilin b a :=
    QuadraticMap.polar_comm qR a b
  have s (a : RV) : qR.polarBilin a a = 2 * qR a := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul, two_mul]
  simp only [frame, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, east_time, east_north, time_north,
    e timeAxis east, e north east, e north timeAxis, s, time_norm, east_norm, north_norm, lorentz]
  ring

theorem frame_norm (x : space) : qR (frame x) = -lorentz x x := by
  have h := frame_pair x x
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_smul] at h
  linarith

theorem frame_injective : Function.Injective frame := by
  intro x y h
  have e (u : space) := (frame_pair u x).symm.trans
    ((congrArg (qR.polarBilin (frame u)) h).trans (frame_pair u y))
  funext i
  fin_cases i
  · simpa [lorentz] using e ![1,0,0]
  · simpa [lorentz] using e ![0,1,0]
  · simpa [lorentz] using e ![0,0,1]

end Family

end

end TruthMines.MixedRamification

module

public import TruthMines.Results.VacuumHarmonicContinuation.ModelTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Clock form in any orthonormal spatial frame in the witness -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Kasner
namespace Model

variable {p : V} {e : Fin 3 → Col}

def components (p : V) (x : Col) (i : Idx) := scale i (p 0) * x i

theorem clock_eval (p : V) (x y : Col) :
    clockForm gK p x y =
      ∑ i, (power i * components p x i) * components p y i := by
  have hn : lapse (gK p) = scale 0 (p 0) := (diagonalTimeMetric4_adm_props positive p).2.2.2.2.1
  rw [clockForm,hn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [timeSymbol,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte,components]
  have h₀ := (positive 0 (p 0)).ne'
  field_simp

theorem lapse_spatial (he : spatialFrame (gK p) e) (i : Fin 3) :
    clockForm gK p (e i) (normal (gK p)) = 0 := by
  have hn : ∀ a : Idx, normal (gK p) a =
      if a = 0 then (scale 0 (p 0))⁻¹ else 0 := (diagonalTimeMetric4_adm_props positive p).2.2.2.2.2
  rw [clock_eval]
  exact Finset.sum_eq_zero fun a _ => by
    by_cases ha : a = 0
    · simp [components,ha,he.1]
    simp [components,hn,ha]

theorem unit_frame (he : spatialFrame (gK p) e) (i : Fin 3) :
    (∑ a, components p (e i) a ^ 2) = 1 := by
  have hh := he.2 i i
  rw [ite_eq_left rfl] at hh
  refine Eq.trans ?_ hh
  simp only [gK,diagonalTimeMetric4,Matrix.mulVec_diagonal,dotProduct,components]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha,he.1]
  rw [ite_eq_right ha]
  ring

theorem power_sq (a : Idx) : power a ^ 2 ≤ (1/10:ℝ)^2 := by
  unfold power
  split_ifs <;> norm_num

theorem entries (he : spatialFrame (gK p) e) (i j : Fin 3) :
    |clockForm gK p (e i) (e j)| ≤ 1/10 := by
  rw [clock_eval]
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [unit_frame he j,mul_one]
  have hh : (∑ a, (power a * components p (e i) a)^2) ≤
      ∑ a, (1/10:ℝ)^2 * components p (e i) a ^ 2 :=
    Finset.sum_le_sum fun a _ => by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (power_sq a) (sq_nonneg _)
  rw [← Finset.mul_sum,unit_frame he i,mul_one] at hh
  exact hh

end Model

end TruthMines.Results.VacuumHarmonicContinuation

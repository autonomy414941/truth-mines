module

public import TruthMines.OddRamifiedKugaSatake.PeriodMetric
public import Mathlib.Tactic.LinearCombination

/-!
# Two polarizations of the same K3-type Hodge structure

Choose the same axes on the oriented positive plane. The scale
relates their unit vectors. Orthogonality to the plane specifies the
common real subspace of type (1,1).
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

/-- Two positive frames with proportional axes and the same Hodge
splitting. Only one containment of complements is needed. -/
structure Aligned (P : Frame q) (T : Frame r) where
  factor : ℝ
  pos : 0 < factor
  first : T.x = factor • P.x
  second : T.y = factor • P.y
  complement : ∀ z, QuadraticMap.polar q P.x z = 0 →
    QuadraticMap.polar q P.y z = 0 → QuadraticMap.polar r T.x z = 0 ∧
      QuadraticMap.polar r T.y z = 0

variable {P : Frame q} {T : Frame r}

namespace Aligned

theorem pair_x (D : Aligned P T) (z : U) :
    D.factor * QuadraticMap.polar r T.x z = QuadraticMap.polar q P.x z := by
  have h := (D.complement _ (P.x_residual z) (P.y_residual z)).1
  have hx := T.x_sq
  have hy := T.perp
  rw [show QuadraticMap.polar r T.x T.x = QuadraticMap.polar r T.x (D.factor • P.x)
    from by rw [← D.first], QuadraticMap.polar_smul_right, smul_eq_mul] at hx
  rw [D.second, QuadraticMap.polar_smul_right, smul_eq_mul] at hy
  rw [residual, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul] at h
  linear_combination D.factor * h + QuadraticMap.polar q P.x z / 2 * hx +
    QuadraticMap.polar q P.y z / 2 * hy

theorem pair_y (D : Aligned P T) (z : U) :
    D.factor * QuadraticMap.polar r T.y z = QuadraticMap.polar q P.y z := by
  have h := (D.complement _ (P.x_residual z) (P.y_residual z)).2
  have hx := T.swap
  have hy := T.y_sq
  rw [D.first, QuadraticMap.polar_smul_right, smul_eq_mul] at hx
  rw [show QuadraticMap.polar r T.y T.y = QuadraticMap.polar r T.y (D.factor • P.y)
    from by rw [← D.second], QuadraticMap.polar_smul_right, smul_eq_mul] at hy
  rw [residual, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul] at h
  linear_combination D.factor * h + QuadraticMap.polar q P.x z / 2 * hx +
    QuadraticMap.polar q P.y z / 2 * hy

def reverse (D : Aligned P T) : Aligned T P where
  factor := D.factor⁻¹
  pos := inv_pos.mpr D.pos
  first := by rw [D.first, inv_smul_smul₀ D.pos.ne']
  second := by rw [D.second, inv_smul_smul₀ D.pos.ne']
  complement z hx hy := by rw [← D.pair_x, ← D.pair_y, hx, hy, mul_zero]; exact ⟨rfl, rfl⟩

end Aligned

theorem polar_detect {P : Frame q} (hn : P.NegativeComplement) {x y : U}
    (h : ∀ z, QuadraticMap.polar q x z = QuadraticMap.polar q y z) : x = y := by
  have hz (z : U) : QuadraticMap.polar q z (x - y) = 0 := by
    rw [QuadraticMap.polar_comm, QuadraticMap.polar_sub_left, h, sub_self]
  by_contra he
  have hne := sub_ne_zero.mpr he
  have hp := metric_pos hn hne
  rw [metric, hz, hz, hz, mul_zero, zero_add, sub_self] at hp
  exact (lt_irrefl _ hp)

end Frame

end KS

end TruthMines.OddRamifiedKugaSatake

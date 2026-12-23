module

public import TruthMines.KugaSatakeContractions.Periods
public import Mathlib.Tactic.LinearCombination

/-!
# The positive metric of a polarized period

Reflect the negative complement and compare two polarizations with the same
period axes. Their comparison endomorphism also compares the positive metrics.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra

variable {U : Type*} [AddCommGroup U] [Module ℝ U]
  {q r : QuadraticForm ℝ U}

namespace Frame

/-- The component of a real vector of Hodge type (1,1). -/
def residual (P : Frame q) (z : U) : U :=
  z - (QuadraticMap.polar q P.x z / 2) • P.x -
    (QuadraticMap.polar q P.y z / 2) • P.y

theorem x_sq (P : Frame q) : QuadraticMap.polar q P.x P.x = 2 := by
  rw [QuadraticMap.polar_self, P.first, two_smul, one_add_one_eq_two]

theorem y_sq (P : Frame q) : QuadraticMap.polar q P.y P.y = 2 := by
  rw [QuadraticMap.polar_self, P.second, two_smul, one_add_one_eq_two]

theorem swap (P : Frame q) : QuadraticMap.polar q P.y P.x = 0 := by
  rw [QuadraticMap.polar_comm, P.perp]

theorem x_residual (P : Frame q) (z : U) :
    QuadraticMap.polar q P.x (P.residual z) = 0 := by
  rw [residual, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, P.x_sq, P.perp,
    smul_eq_mul, smul_eq_mul]
  ring

theorem y_residual (P : Frame q) (z : U) :
    QuadraticMap.polar q P.y (P.residual z) = 0 := by
  rw [residual, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, P.y_sq, P.swap,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Real positive metric, using the polar form convention. -/
def metric (P : Frame q) (z w : U) : ℝ :=
  QuadraticMap.polar q P.x z * QuadraticMap.polar q P.x w +
    QuadraticMap.polar q P.y z * QuadraticMap.polar q P.y w - QuadraticMap.polar q z w

theorem metric_comm (P : Frame q) (z w : U) : P.metric z w = P.metric w z := by
  rw [metric, metric, QuadraticMap.polar_comm _ z w]
  ring

theorem metric_add (P : Frame q) (z v w : U) :
    P.metric (z + v) w = P.metric z w + P.metric v w := by
  simp only [metric, QuadraticMap.polar_add_right, QuadraticMap.polar_add_left]
  ring

theorem metric_smul (P : Frame q) (t : ℝ) (z w : U) :
    P.metric (t • z) w = t * P.metric z w := by
  simp only [metric, QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_left, smul_eq_mul]
  ring

theorem metric_value (P : Frame q) (z : U) :
    P.metric z z = ((QuadraticMap.polar q P.x z) ^ 2 + (QuadraticMap.polar q P.y z) ^ 2) / 2 -
      2 * q (P.residual z) := by
  have h : 2 * q (P.residual z) = QuadraticMap.polar q z (P.residual z) := by
    rw [two_mul, ← two_smul ℕ, ← QuadraticMap.polar_self]
    rw [show QuadraticMap.polar q (P.residual z) (P.residual z) =
          QuadraticMap.polar q (z - (QuadraticMap.polar q P.x z / 2) • P.x -
          (QuadraticMap.polar q P.y z / 2) • P.y) (P.residual z) from rfl,
      QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_left,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_left, x_residual, y_residual,
      smul_zero, smul_zero, sub_zero, sub_zero]
  rw [metric, h, residual, QuadraticMap.polar_sub_right, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
    QuadraticMap.polar_comm _ z P.x, QuadraticMap.polar_comm _ z P.y]
  ring

theorem metric_pos {P : Frame q} (hn : P.NegativeComplement) {z : U} (hz : z ≠ 0) :
    0 < P.metric z z := by
  rw [metric_value]
  by_cases hr : P.residual z = 0
  · rw [hr, map_zero]
    by_cases hx : QuadraticMap.polar q P.x z = 0
    · have hy : QuadraticMap.polar q P.y z ≠ 0 := by
        intro hy
        apply hz
        simpa [residual, hx, hy] using hr
      nlinarith only [sq_pos_of_ne_zero hy, sq_nonneg (QuadraticMap.polar q P.x z)]
    nlinarith only [sq_pos_of_ne_zero hx, sq_nonneg (QuadraticMap.polar q P.y z)]
  · have h := hn _ hr (P.x_residual z) (P.y_residual z)
    nlinarith only [h, sq_nonneg (QuadraticMap.polar q P.x z), sq_nonneg (QuadraticMap.polar q P.y z)]

end Frame

end KS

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

end TruthMines.KugaSatakeContractions

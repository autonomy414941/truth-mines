module

public import TruthMines.KugaSatakeContractions.TwoWeights

/-!
# Normalization of the diagonal terms

The chosen numerator cancels the square of the normalization of
each real isometry. The two signs then leave a rational expression.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

variable {A : Module.End ℚ V}

namespace Quadratic

theorem cancel_scale (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n) (x y m : ℝ) :
    D.coeff a * D.back a *
      (m / 4 * ((D.scale a)⁻¹ * x) * ((D.scale a)⁻¹ * y)) =
    m * (D.t + 2 * a) * x * y / (32 * D.t * a) := by
  have hs := D.scale_ne ha
  have ht : (D.t : ℝ) ≠ 0 := by exact_mod_cast D.trace_pos.ne'
  have hn : (D.n : ℝ) ≠ 0 := by exact_mod_cast D.norm_pos.ne'
  have he : a ≠ 0 := by
    rintro rfl
    exact hn (by simpa using ha.symm)
  have e : D.coeff a * D.back a =
      D.scale a ^ 2 * ((D.t + 2 * a) / (8 * D.t * a)) := by
    rw [D.scale_sq ha, coeff, back]
    field_simp
    ring
  rw [e]
  field_simp
  ring

theorem sum_values (D : Quadratic A) (x y p w m : ℝ) :
    m * (D.t + 2 * D.delta) * (x + D.delta * y) * (p + D.delta * w) /
        (32 * D.t * D.delta) +
      m * (D.t + 2 * -D.delta) * (x + -D.delta * y) * (p + -D.delta * w) /
        (32 * D.t * -D.delta) =
      m / (16 * D.t) * ((D.t * p + 2 * D.n * w) * y + (D.t * w + 2 * p) * x) := by
  have hs := D.delta_pos.ne'
  have ht : (D.t : ℝ) ≠ 0 := by exact_mod_cast D.trace_pos.ne'
  rw [← D.delta_sq]
  field_simp
  ring

variable [FiniteDimensional ℚ V] (D : Quadratic A) (hp : P.NegativeComplement)
  (h : Frame.Compares (realForm r) (realForm q) (A.baseChange ℝ))

theorem polar_iso {a : ℝ} (ha : a ^ 2 = D.n) (x y : V) :
    QuadraticMap.polar (realForm r) (D.iso hp h ha (inc x)) (inc y) =
      (D.scale a)⁻¹ * (((QuadraticMap.polar r (A x) y : ℚ) : ℝ) +
        a * ((QuadraticMap.polar r x y : ℚ) : ℝ)) := by
  rw [D.iso_inc hp h ha, QuadraticMap.polar_smul_left, QuadraticMap.polar_add_left,
    QuadraticMap.polar_smul_left, polar_inc, polar_inc, smul_eq_mul, smul_eq_mul]

end Quadratic

end Descent

end KS

end TruthMines.KugaSatakeContractions

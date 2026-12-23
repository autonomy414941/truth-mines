module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Screen
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Trace and shear in a four-dimensional null frame
A null frame consists of two paired null directions followed by two
orthonormal screen directions. The square trace of the ambient optical
endomorphism ignores any components tangent to its null generator.
-/
@[expose] public noncomputable section
open scoped Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p : M}
local notation "V" => TangentSpace I p

/-- In any normalized null tetrad, the optical shear is the traceless
symmetric two by two block. Its squared norm is nonnegative independent
of all the generator components of the ambient endomorphism. -/
theorem trace_square_shear (g : LorentzianMetric I M) (b : Module.Basis (Fin 4) ℝ V)
    (B : V →ₗ[ℝ] V)
    (h1 : ∀ v, b.repr v 1 = -g.form p (b 0) v)
    (h2 : ∀ v, b.repr v 2 = g.form p (b 2) v)
    (h3 : ∀ v, b.repr v 3 = g.form p (b 3) v)
    (hgeo : B (b 0) = 0) (hnull : ∀ v, g.form p (b 0) (B v) = 0)
    (htwist : g.form p (b 2) (B (b 3)) = g.form p (b 3) (B (b 2))) :
    2 * LinearMap.trace ℝ V (B * B) - (LinearMap.trace ℝ V B)^2 =
      (g.form p (b 2) (B (b 2)) - g.form p (b 3) (B (b 3)))^2 +
      (2 * g.form p (b 2) (B (b 3)))^2 := by
  classical
  let A := LinearMap.toMatrix b b B
  have col (i : Fin 4) : A i 0 = 0 := by
    simp [A, LinearMap.toMatrix_apply, hgeo]
  have row (j : Fin 4) : A 1 j = 0 := by
    simp [A, LinearMap.toMatrix_apply, h1, hnull]
  have r2 (j : Fin 4) : A 2 j = g.form p (b 2) (B (b j)) :=
    by simpa only [A, LinearMap.toMatrix_apply] using h2 (B (b j))
  have r3 (j : Fin 4) : A 3 j = g.form p (b 3) (B (b j)) :=
    by simpa only [A, LinearMap.toMatrix_apply] using h3 (B (b j))
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_mul]
  change 2 * (A * A).trace - A.trace ^ 2 = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    col, row, zero_mul, mul_zero, zero_add, add_zero]
  rw [r2 2, r2 3, r3 2, r3 3, ← htwist]
  ring

end TruthMines.Core.Geometry.Lorentzian.NullOptics

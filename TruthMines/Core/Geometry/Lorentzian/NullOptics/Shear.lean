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

/-- Shear identity in the ordinary signed orthonormal frame whose spatial
first axis is aligned with the ray `b 0 + b 1`. This form does not require
a coordinate change to a non-orthogonal null tetrad. -/
theorem trace_square_shear_signed (g : LorentzianMetric I M) (b : Module.Basis (Fin 4) ℝ V)
    (B : V →ₗ[ℝ] V) (gram : ∀ i j, g.form p (b i) (b j) =
      if i = j then (if i = 0 then -1 else 1) else 0)
    (hgeo : B (b 0 + b 1) = 0) (hnull : ∀ v, g.form p (b 0 + b 1) (B v) = 0)
    (htwist : g.form p (b 2) (B (b 3)) = g.form p (b 3) (B (b 2))) :
    2 * LinearMap.trace ℝ V (B * B) - (LinearMap.trace ℝ V B)^2 =
      (g.form p (b 2) (B (b 2)) - g.form p (b 3) (B (b 3)))^2 +
      (2 * g.form p (b 2) (B (b 3)))^2 := by
  classical
  let A := LinearMap.toMatrix b b B
  have coef (i : Fin 4) : (g.form p (b i)).toLinearMap =
      (if i = 0 then -1 else 1 : ℝ) • b.coord i := by
    apply b.ext
    intro j
    change g.form p (b i) (b j) = (if i = 0 then -1 else 1 : ℝ) * b.repr (b j) i
    rw [gram]
    by_cases h : i = j
    · subst j; simp
    · simp [h, Finsupp.single_apply]
  have entries (i j : Fin 4) : g.form p (b i) (B (b j)) =
      (if i = 0 then -1 else 1 : ℝ) * A i j := by
    simpa only [A, LinearMap.toMatrix_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply, ContinuousLinearMap.coe_coe] using
      DFunLike.congr_fun (coef i) (B (b j))
  have col (i : Fin 4) : A i 1 = -A i 0 := by
    have e := congrArg (b.coord i) hgeo
    simp only [map_add, map_zero] at e
    have e' : A i 0 + A i 1 = 0 := by simpa only [A, LinearMap.toMatrix_apply, Module.Basis.coord_apply] using e
    linarith
  have row (j : Fin 4) : A 1 j = A 0 j := by
    have e := hnull (b j)
    simp only [map_add, add_apply, entries] at e
    norm_num at e
    linarith
  have sym : A 3 2 = A 2 3 := by simpa [entries] using htwist.symm
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.trace_eq_matrix_trace ℝ b,
    LinearMap.toMatrix_mul]
  change 2 * (A * A).trace - A.trace ^ 2 = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four, row, col, entries, sym]
  norm_num <;> ring

end TruthMines.Core.Geometry.Lorentzian.NullOptics

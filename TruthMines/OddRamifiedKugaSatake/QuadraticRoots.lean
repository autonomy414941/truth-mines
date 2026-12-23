module

public import TruthMines.OddRamifiedKugaSatake.Unchanged
public import Mathlib.Tactic.FieldSimp

/-!
# Two square roots of a quadratic comparison operator

Let A have trace parameter t and norm parameter n. For either sign
of δ = √n the polynomial (A + δ) / √(t + 2δ) is a square root.
These two choices produce two maps on the even Clifford algebra
whose rational coefficients are shared.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]


namespace Descent

variable {q r : QuadraticForm ℚ V}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

open scoped Polynomial

/-- The comparison is quadratic with positive distinct roots.
We impose no condition on whether the norm is square. -/
structure Quadratic (A : Module.End ℚ V) where
  t : ℚ
  n : ℚ
  trace_pos : 0 < t
  norm_pos : 0 < n
  disc_pos : 0 < t ^ 2 - 4 * n
  relation : ∀ v, A (A v) + n • v = t • A v

variable {A : Module.End ℚ V}

namespace Quadratic

def delta (D : Quadratic A) : ℝ := Real.sqrt D.n

def scale (D : Quadratic A) (a : ℝ) : ℝ := Real.sqrt (D.t + 2 * a)

theorem delta_sq (D : Quadratic A) : D.delta ^ 2 = D.n :=
  Real.sq_sqrt (by exact_mod_cast D.norm_pos.le)

theorem delta_pos (D : Quadratic A) : 0 < D.delta :=
  Real.sqrt_pos.mpr (by exact_mod_cast D.norm_pos)

theorem scale_arg (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n) : 0 < D.t + 2 * a := by
  have ht : 0 < (D.t : ℝ) := by exact_mod_cast D.trace_pos
  have hd : 0 < (D.t : ℝ) ^ 2 - 4 * D.n := by exact_mod_cast D.disc_pos
  by_contra! h
  nlinarith only [ht, hd, ha, mul_nonneg (neg_nonneg.mpr h)
    (show 0 ≤ (D.t : ℝ) - 2 * a by linarith)]

theorem scale_sq (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n) :
    D.scale a ^ 2 = D.t + 2 * a := Real.sq_sqrt (D.scale_arg ha).le

theorem scale_ne (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n) : D.scale a ≠ 0 :=
  (Real.sqrt_pos.mpr (D.scale_arg ha)).ne'

theorem real_relation (D : Quadratic A) (x : Space V) :
    A.baseChange ℝ (A.baseChange ℝ x) + (D.n : ℝ) • x = (D.t : ℝ) • A.baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, smul_add, smul_add, ← hx, ← hy]
    module
  | tmul a v =>
    have h := congrArg inc (D.relation v)
    rw [map_add, map_smul, map_smul, ← Rat.cast_smul_eq_qsmul ℝ D.n,
      ← Rat.cast_smul_eq_qsmul ℝ D.t] at h
    rw [← smul_inc, map_smul, map_smul, smul_comm (D.n : ℝ), ← smul_add]
    change a • (inc (A (A v)) + (D.n : ℝ) • inc v) = (D.t : ℝ) • a • inc (A v)
    rw [h, smul_comm]

def poly (D : Quadratic A) (a : ℝ) : ℝ[X] :=
  Polynomial.C (D.scale a)⁻¹ * (Polynomial.X + Polynomial.C a)

theorem poly_eval (D : Quadratic A) (a : ℝ) (x : Space V) :
    polynomial (A.baseChange ℝ) (D.poly a) x =
      (D.scale a)⁻¹ • (A.baseChange ℝ x + a • x) := by
  have h : polynomial (A.baseChange ℝ) (D.poly a) =
      Polynomial.aeval (A.baseChange ℝ) (D.poly a) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
    simp only [polynomial, Polynomial.sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  rw [h, poly, map_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply]

theorem poly_square (D : Quadratic A) {a : ℝ} (ha : a ^ 2 = D.n) (x : Space V) :
    polynomial (A.baseChange ℝ) (D.poly a)
      (polynomial (A.baseChange ℝ) (D.poly a) x) = A.baseChange ℝ x := by
  have h : A.baseChange ℝ (A.baseChange ℝ x + a • x) + a • (A.baseChange ℝ x + a • x) =
      D.scale a ^ 2 • A.baseChange ℝ x := by
    rw [D.scale_sq ha, map_add, map_smul, smul_add, smul_smul, ← sq, ha,
      show A.baseChange ℝ (A.baseChange ℝ x) =
        (D.t : ℝ) • A.baseChange ℝ x - (D.n : ℝ) • x from eq_sub_of_add_eq (D.real_relation x)]
    module
  rw [poly_eval, poly_eval, map_smul, smul_comm a (D.scale a)⁻¹, ← smul_add, h,
    smul_smul, ← sq, inv_pow, inv_smul_smul₀ (pow_ne_zero _ (D.scale_ne ha))]

end Quadratic

end Descent

end KS

end TruthMines.OddRamifiedKugaSatake

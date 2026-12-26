module

public import TruthMines.Results.EFunctions.ZeroEstimate
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Evaluation of a cyclic system at an ordinary point -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Polynomial Finset

variable {I : Type} {g : Poly} {A : Matrix I I Poly}

def atOne (x : I → Poly) (i : I) := (x i).eval 1

private lemma increase {q : Poly} {n : ℕ} (hg : g.eval 1 ≠ 0) (h : q.eval 1 = 0)
    (hd : (X - C 1)^n ∣ g * derivative q) : (X - C 1)^(n+1) ∣ q := by
  by_cases hq : q = 0
  · simp [hq]
  have hg' : g ≠ 0 := by intro hz; simp [hz] at hg
  have hd' : derivative q ≠ 0 := by
    intro hz
    have hc := eq_C_of_derivative_eq_zero hz
    rw [hc, eval_C] at h
    exact hq (by rw [hc, h, C_0])
  rw [← le_rootMultiplicity_iff (mul_ne_zero hg' hd'), rootMultiplicity_mul (mul_ne_zero hg' hd'),
    rootMultiplicity_eq_zero hg, zero_add, derivative_rootMultiplicity_of_root h] at hd
  rw [← le_rootMultiplicity_iff hq]
  have hh := (rootMultiplicity_pos hq).mpr (show q.IsRoot 1 from h)
  omega

variable [Fintype I] [DecidableEq I]

private lemma shift_det (g : Poly) (A M : Matrix I I Poly) :
    g * derivative M.det =
      (∑ i, (M.updateRow i ((Connection.coordinates g A).op (M i))).det) -
      M.det * A.trace := by
  let T := Matrix.of fun i => (Connection.coordinates g A).op (M i)
  let D : Derivation ℚ Poly Poly := g • Polynomial.derivative'
  have he : M.map D = T - M * Aᵀ := by
    ext i j : 1
    change g * derivative (M i j) = (Connection.coordinates g A).op (M i) j - _
    simp only [coordinates_op, Matrix.mul_apply, transpose_apply, mul_comm (A j _),
      add_sub_cancel_right]
  change D M.det = _
  rw [Core.LinearAlgebra.Determinant.jacobi, he, Matrix.mul_sub, trace_sub,
    ← Matrix.mul_assoc M.adjugate M, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, trace_transpose, smul_eq_mul, trace_mul_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  rfl

private lemma shifted_order {p : I → Poly} {y : I → ℚ} {K : ℕ}
    (hg : g.eval 1 ≠ 0) (hy : y ≠ 0)
    (h : ∀ k, k < K → atOne ((Connection.coordinates g A).op^[k] p) ⬝ᵥ y = 0)
    (n : ℕ) (u : I → ℕ) (hu : ∀ i, u i + n ≤ K) :
    (X - C 1)^n ∣ (Matrix.of fun i => (Connection.coordinates g A).op^[u i] p).det := by
  let D := Connection.coordinates g A
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    let M := Matrix.of fun i => D.op^[u i] p
    have he : M.det.eval 1 = 0 := by
      change evalRingHom 1 M.det = 0
      rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨y,hy,funext fun i => h (u i) (by specialize hu i; omega)⟩
    refine increase hg he ?_
    rw [shift_det g A M]
    refine dvd_sub (dvd_sum fun i _ => ?_) (dvd_mul_of_dvd_left
      (ih u fun i => by specialize hu i; omega) _)
    let v := Function.update u i (u i + 1)
    have hm : M.updateRow i (D.op (M i)) = Matrix.of fun j => D.op^[v j] p := by
      ext j k : 1
      by_cases hj : j = i
      · subst j
        simp [M, v, Function.iterate_succ_apply']
        rfl
      · simp [M, v, hj]
    rw [hm]
    apply ih
    intro j
    by_cases hj : j = i
    · subst j; simp only [v, Function.update_self]; specialize hu i; omega
    · simp only [v, Function.update_of_ne hj]; specialize hu j; omega

variable {d : ℕ} {B : Matrix (Fin d) (Fin d) Poly}

theorem ordinary_span {p : Fin d → Poly} {y : Fin d → ℚ} {K : ℕ} (hg : g.eval 1 ≠ 0)
    (hw : (wronskian (Connection.coordinates g B) p).det ≠ 0)
    (hn : (wronskian (Connection.coordinates g B) p).det.rootMultiplicity 1 < K)
    (h : ∀ k, k < K+d → atOne ((Connection.coordinates g B).op^[k] p) ⬝ᵥ y = 0) :
    y = 0 := by
  by_contra hy
  exact hn.not_ge ((le_rootMultiplicity_iff hw).mpr
    (shifted_order hg hy h K Fin.val fun i => by omega))

end TruthMines.EFunctions

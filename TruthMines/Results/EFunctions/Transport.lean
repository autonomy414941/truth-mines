module

public import TruthMines.Results.EFunctions.Weighted
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.PowerSeries.Inverse
import TruthMines.Core.Algebra.PowerSeries.LinearSystem

/-!
# The dual differential system at an ordinary point

The matrix used here is purely formal. Its entries are never assumed
to have any arithmetic estimates or a prescribed radius of convergence.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Matrix Finset PowerSeries

/-- View polynomials in the original variable as series in `z - 1`. -/
def shift : Poly →+* Series :=
  (algebraMap Poly Series).comp (Polynomial.taylorAlgHom 1).toRingHom

lemma shift_eq (p : Poly) : shift p = (↑(Polynomial.taylor 1 p) : Series) := rfl

lemma shift_at_zero (p : Poly) : constantCoeff (shift p) = p.eval 1 := by
  rw [shift_eq, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, Polynomial.taylor_coeff_zero]

lemma shift_deriv (p : Poly) : derivative (shift p) = shift (Polynomial.derivative p) := by
  simp [shift_eq, derivative_coe, Polynomial.taylor_apply, Polynomial.derivative_comp]

def localDiff (g : Poly) : Derivation ℚ Series Series := shift g • derivative

lemma localDiff_apply (g : Poly) (y : Series) : localDiff g y = shift g * derivative y := rfl

lemma localDiff_mul (g : Poly) (x y : Series) :
    localDiff g (x * y) = localDiff g x * y + x * localDiff g y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

lemma localDiff_shift (g p : Poly) :
    localDiff g (shift p) = shift (g * Polynomial.derivative p) := by
  rw [localDiff_apply, shift_deriv, map_mul]

lemma localDiff_const (g : Poly) (a : ℚ) : localDiff g (shift (Polynomial.C a)) = 0 := by
  simp [localDiff_shift]

variable {g : Poly}

lemma localDiff_detects (hg : g.eval 1 ≠ 0) (y : Series)
    (h : ∀ k : ℕ, constantCoeff ((localDiff g)^[k] y) = 0) : y = 0 := by
  have hu : IsUnit (shift g) := isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr
    (by rwa [shift_at_zero]))
  have hv (n : ℕ) : X ^ n ∣ y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      have hy : X ^ n ∣ derivative y :=
        hu.dvd_mul_left.mp (ih (localDiff g y) fun k => by rw [← Function.iterate_succ_apply, h])
      rw [X_pow_dvd_iff] at hy ⊢
      rintro (_|m) hm
      · rw [coeff_zero_eq_constantCoeff]; exact h 0
      · have he := hy m (Nat.lt_of_succ_lt_succ hm)
        rw [coeff_derivative] at he
        exact (mul_eq_zero.mp he).resolve_right (by positivity)
  exact PowerSeries.ext fun n => by rw [map_zero]; exact X_pow_dvd_iff.mp (hv (n+1)) n (by omega)

variable {α : Type} [Fintype α]

open scoped Classical in
/-- Rows of the fundamental matrix of the dual system, normalized at 1. -/
structure Transport (g : Poly) (A : Matrix α α Poly) where
  mat : Matrix α α Series
  initial : ∀ i j, constantCoeff (mat i j) = if i = j then 1 else 0
  diff : ∀ i j, localDiff g (mat i j) = -∑ k, shift (A k j) * mat i k

theorem transport_exists (hg : g.eval 1 ≠ 0) (A : Matrix α α Poly) :
    Nonempty (Transport g A) := by
  classical
  let B : Matrix α α Series := of fun i j => -(shift g)⁻¹ * shift (A i j)
  obtain ⟨H,⟨h0,hd⟩,-⟩ := Core.Algebra.PowerSeries.LinearSystem.solve B (1 : Matrix α α ℚ)
  refine ⟨H, fun i j => ?_, fun i j => ?_⟩
  · exact (congrArg (fun M => M i j) h0).trans Matrix.one_apply
  have he : derivative (H i j) = (H * B) i j := congrArg (fun M => M i j) hd
  rw [localDiff_apply, he, mul_apply, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show B k j = _ from of_apply _ _ _, neg_mul, mul_neg, mul_neg]
  congr 1
  rw [mul_left_comm, ← mul_assoc (shift g), PowerSeries.mul_inv_cancel _ (by rwa [shift_at_zero]),
    one_mul, mul_comm]

end TruthMines.EFunctions

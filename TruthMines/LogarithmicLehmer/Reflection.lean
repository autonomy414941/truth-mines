module

public import TruthMines.LogarithmicLehmer.Bound

/-!
# A polynomial of modulus equal to the sum of two squares
-/

@[expose] public noncomputable section

namespace TruthMines.LogarithmicLehmer

open scoped Classical ComplexConjugate
open Finset Polynomial

abbrev liftC (P : ℤ[X]) := P.map (Int.castRingHom ℂ)

theorem liftC_ne {P : ℤ[X]} (hp : P ≠ 0) : liftC P ≠ 0 :=
  (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp

variable {P Q : ℤ[X]} {z : ℂ} {d : ℕ}

private theorem conj_eval (P : ℤ[X]) (z : ℂ) :
    (liftC P).eval (conj z) = conj ((liftC P).eval z) := by
  have he : (conj : ℂ →+* ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ :=
    Subsingleton.elim _ _
  rw [← eval_map_apply (starRingEnd ℂ),liftC,Polynomial.map_map,he]

private theorem circle_symmetry (hz : ‖z‖ = 1) (hd : P.natDegree ≤ d) :
    (liftC (reflect d P)).eval z = z^d * conj ((liftC P).eval z) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
  let : Invertible (z⁻¹) := invertibleOfNonzero (inv_ne_zero hn)
  have he := eval₂_reflect_mul_pow (Int.castRingHom ℂ) z⁻¹ d P hd
  rw [invOf_eq_inv,inv_inv,inv_pow,← eval_map,← eval_map,Complex.inv_eq_conj hz] at he
  rw [← conj_eval,← he]
  field_simp

theorem reverse_modulus (P : ℤ[X]) (hz : ‖z‖ = 1) :
    ‖(liftC P.reverse).eval z‖ = ‖(liftC P).eval z‖ := by
  rw [reverse,circle_symmetry hz le_rfl,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_conj]

private theorem product (hz : ‖z‖ = 1) (hd : P.natDegree ≤ d) :
    (liftC P * liftC (reflect d P)).eval z = z^d * ↑(‖(liftC P).eval z‖^2) := by
  rw [eval_mul,circle_symmetry hz hd,mul_left_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def combined (P Q : ℤ[X]) : ℂ[X] :=
  let d := max P.natDegree Q.natDegree
  (liftC P * liftC (reflect d P)) + (liftC Q * liftC (reflect d Q))

theorem combined_norm (P Q : ℤ[X]) (hz : ‖z‖ = 1) :
    ‖(combined P Q).eval z‖ = ‖(liftC P).eval z‖^2 + ‖(liftC Q).eval z‖^2 := by
  rw [combined,eval_add,product hz (le_max_left ..),product hz (le_max_right ..),← mul_add,
    ← Complex.ofReal_add,norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

/-- Normalize the denominator at zero without changing its boundary modulus. -/
theorem normalize (h : (liftC Q).mahlerMeasure = 1) :
    ∃ D : ℤ[X], D.coeff 0 = 1 ∧ ∀ z : ℂ, ‖z‖ = 1 →
      ‖(liftC D).eval z‖ = ‖(liftC Q).eval z‖ := by
  have hu := abs_leadingCoeff_eq_one_of_mahlerMeasure_eq_one h
  refine ⟨C Q.leadingCoeff * Q.reverse,?_,?_⟩
  · rw [coeff_C_mul,coeff_zero_reverse,← sq,← sq_abs,hu,one_pow]
  · intro z hz
    rw [liftC,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C,norm_mul,
      Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,hu,Int.cast_one,one_mul]
    exact reverse_modulus Q hz

end TruthMines.LogarithmicLehmer

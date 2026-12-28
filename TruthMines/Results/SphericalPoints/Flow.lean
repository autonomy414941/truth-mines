module

public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.Ring

/-!
# Polynomial flows over a differential ring

With `D` the derivation of the coefficient ring, the polynomial equation
`(∂ₜ - D) F = w F` has at most one solution for a given constant term.
Weights add under multiplication and ordinary differentiation preserves
weight. This allows identities between forms to be tested at the origin.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {R : Type*} [CommRing R] [Differential R]

def flowDeriv : Derivation ℤ R[X] R[X] :=
  derivative'.restrictScalars ℤ - Differential.mapCoeffs

lemma flow_apply (p : R[X]) :
    flowDeriv p = derivative p - Differential.mapCoeffs p := rfl

lemma flow_X : flowDeriv (X : R[X]) = 1 := by simp [flow_apply]

lemma flow_C (x : R) : flowDeriv (C x) = -C (Differential.deriv x) := by
  simp [flow_apply]

lemma flow_derivative (p : R[X]) :
    flowDeriv (derivative p) = derivative (flowDeriv p) := by
  unfold flowDeriv
  change derivative (derivative p) - Differential.mapCoeffs (derivative p) =
    derivative (derivative p - Differential.mapCoeffs p)
  rw [map_sub]
  congr 1
  ext i
  simp [coeff_derivative, Derivation.leibniz, smul_eq_mul, mul_comm]

def Weight (w : R) (p : R[X]) : Prop := flowDeriv p = C w * p

namespace Weight

variable {u v w z : R} {p q : R[X]}

lemma coeff (h : Weight w p) (i : ℕ) :
    p.coeff (i+1) * (i+1 : R) =
      Differential.deriv (p.coeff i) + w * p.coeff i := by
  rw [Weight, flow_apply] at h
  have he := congrArg (fun r : R[X] => r.coeff i) h
  simp only [coeff_sub, coeff_derivative, Differential.coeff_mapCoeffs, coeff_C_mul] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

lemma unique [IsDomain R] [CharZero R] (hp : Weight w p) (hq : Weight w q)
    (h : eval 0 p = eval 0 q) : p = q := by
  ext i
  induction i with
  | zero => simpa [coeff_zero_eq_eval_zero] using h
  | succ i ih =>
    apply mul_right_cancel₀ (show (i+1 : R) ≠ 0 from Nat.cast_add_one_ne_zero i)
    rw [hp.coeff, hq.coeff, ih]

lemma mul (hp : Weight u p) (hq : Weight v q) : Weight (u+v) (p*q) := by
  unfold Weight at *
  rw [Derivation.leibniz, hp, hq, map_add, smul_eq_mul, smul_eq_mul]
  ring

lemma pow (hp : Weight w p) (n : ℕ) : Weight (n*w) (p^n) := by
  induction n with
  | zero => simp [Weight]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

lemma sub (hp : Weight w p) (hq : Weight w q) : Weight w (p-q) := by
  unfold Weight at *
  rw [map_sub, hp, hq, mul_sub]

lemma diff (hp : Weight w p) : Weight w (derivative p) := by
  unfold Weight at *
  rw [flow_derivative, hp, derivative_C_mul]

lemma change (hp : Weight v p) (h : Differential.deriv z = (v-w)*z) :
    Weight w (C z * p) := by
  unfold Weight at *
  rw [Derivation.leibniz, flow_C, hp, h, map_mul, map_sub, smul_eq_mul, smul_eq_mul]
  ring

lemma scale (hp : Weight w p) (n : ℕ) : Weight w (n*p) := by
  unfold Weight at *
  rw [Derivation.leibniz, hp, Derivation.map_natCast, smul_eq_mul, smul_eq_mul]
  ring

lemma initial (hp : Weight w p) : eval 0 (derivative p) =
    Differential.deriv (eval 0 p) + w * eval 0 p := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, hp.coeff, coeff_zero_eq_eval_zero]

end Weight

end SphericalPoints

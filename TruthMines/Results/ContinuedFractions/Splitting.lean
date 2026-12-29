module

public import TruthMines.Results.ContinuedFractions.Statement
public import TruthMines.Results.ContinuedFractions.TracePeriod
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Resolving the power of a transition into two traces

For M = B^m and an extra prefix E = B^h with 2h ≤ m, replace E
projectively by a linear combination of three matrices. The matrices
are independent of h. The coefficients that vary with h are signed
normalized traces at m-2h and 2h. We do not invert the discriminant.
-/

@[expose] public section
noncomputable section

namespace TruthMines.ContinuedFractions

open Matrix Core.LinearAlgebra

@[simp] theorem liftMat_apply (M : Mat ℤ) (i j : Fin 2) :
    liftMat M i j = (M i j : ℚ) := rfl

@[simp] theorem liftMat_trace (M : Mat ℤ) :
    (liftMat M).trace = (M.trace : ℚ) := by simp [trace_fin_two]

@[simp] theorem liftMat_det (M : Mat ℤ) :
    (liftMat M).det = (M.det : ℚ) := by simp [det_fin_two]

private theorem sq (M : Mat ℚ) :
    (M - M.adjugate) * (M - M.adjugate) =
      (M.trace^2 - 4*M.det) • (1 : Mat ℚ) := by
  have h := congrArg (fun X => X * X) (TraceTwo.cayley M)
  rw [add_mul, mul_add, mul_add, mul_adjugate, adjugate_mul, smul_mul_assoc,
    mul_smul_comm, one_mul] at h
  rw [sub_mul, mul_sub, mul_sub, mul_adjugate, adjugate_mul]
  linear_combination (norm := module) (exp := 1) h

private theorem left_adj (M : Mat ℚ) :
    M.adjugate * (M - M.adjugate) =
      (2*M.det) • (1 : Mat ℚ) - M.trace • M.adjugate := by
  have h : M - M.adjugate = (2 : ℚ) • M - M.trace • (1 : Mat ℚ) := by
    rw [← TraceTwo.cayley]
    module
  rw [h, mul_sub, mul_smul_comm, mul_smul_comm, adjugate_mul, mul_one, smul_smul]

private theorem split_adj (X A M : Mat ℚ) (h : X*A = M) (h' : A*X = M) :
    (M.trace^2 - 4*M.det) • X.adjugate =
      X.trace • (M.trace • M.adjugate - (2*M.det) • (1 : Mat ℚ)) +
      (X.det*A.trace) • (M-M.adjugate) := by
  have he : X.adjugate * (M-M.adjugate) =
      (X.det*A.trace) • (1 : Mat ℚ) - X.trace • M.adjugate := by
    have h₁ : X.adjugate * M = X.det • A := by
      rw [← h, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
    have h₂ : X * M.adjugate = X.det • A.adjugate := by
      rw [← h', adjugate_mul_distrib, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
    have h₃ : X.adjugate = X.trace • (1 : Mat ℚ) - X :=
      eq_sub_of_add_eq' (TraceTwo.cayley X)
    rw [mul_sub, h₁, h₃, sub_mul, smul_mul_assoc, one_mul, h₂,
      ← smul_smul, ← TraceTwo.cayley, smul_add]
    abel
  calc
    _ = X.adjugate * ((M-M.adjugate)*(M-M.adjugate)) := by
      rw [sq, mul_smul_comm, mul_one]
    _ = _ := by
      rw [← mul_assoc, he, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc, left_adj, smul_sub]
      module

private theorem power_prefix (E X M : Mat ℚ) (h : E * (X*E) = M) :
    (X*E).trace • E = M + E.det • X.adjugate := by
  conv_lhs =>
    arg 2
    rw [← mul_one E]
  rw [← mul_smul_comm, ← TraceTwo.cayley]
  rw [mul_add, h, adjugate_mul_distrib, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]


private theorem normalize_entry (r D t s u e a n y z v : ℚ) (hr : r ≠ 0)
    (hy : u*y = r*n-z + e*v)
    (hv : (r^2-4*D)*v = t*(r*z-2*D*n) + a*s*(r*n-2*z)) :
    ((1-4*D*r⁻¹^2)*(u/r))*y =
      (1-4*D*r⁻¹^2)*(n-r⁻¹*z) +
      (e*(t/r))*(r⁻¹*z-2*D*r⁻¹^2*n) +
      (e*a*(s/r))*(r⁻¹*(n-2*(r⁻¹*z))) := by
  field_simp
  linear_combination (r^2-4*D)*hy + e*hv

namespace TracePeriod

variable (P : TracePeriod)

def full : Mat ℚ := liftMat (P.B^P.m)

def errorPart (N : Mat ℚ) := P.invDen • (P.full.adjugate * N)

def fixed (N : Mat ℚ) :=
  (1-4*P.full.det*P.invDen^2) • (N-P.errorPart N)

def first (N : Mat ℚ) :=
  P.errorPart N - (2*P.full.det*P.invDen^2) • N

def second (N : Mat ℚ) :=
  P.invDen • (N - (2 : ℚ) • P.errorPart N)

def mix (N : Mat ℚ) (h : ℕ) :=
  P.fixed N + (P.sign h * P.ratio (P.m-2*h)) • P.first N +
    (P.sign (P.m-h) * P.ratio (2*h)) • P.second N

theorem mix_eq (N : Mat ℚ) {h : ℕ} (hh : 2*h ≤ P.m) :
    P.mix N h = ((1-4*P.full.det*P.invDen^2)*P.ratio (P.m-h)) •
      (liftMat (P.B^h) * N) := by
  let E := liftMat (P.B^h)
  let X := liftMat (P.B^(P.m-2*h))
  let A := liftMat (P.B^(2*h))
  have h₁ : X * A = P.full := by
    unfold X A full
    rw [← map_mul, ← pow_add, Nat.sub_add_cancel hh]
  have h₂ : A * X = P.full := by
    unfold A X full
    rw [← map_mul, ← pow_add, Nat.add_sub_of_le hh]
  have h₃ : E * (X*E) = P.full := by
    unfold E X full
    rw [← map_mul, ← map_mul, ← pow_add, ← pow_add, show h+(P.m-2*h+h) = P.m by omega]
  have h₄ : (X*E).trace = (P.tr (P.m-h) : ℚ) := by
    unfold E X tr
    rw [← map_mul, ← pow_add, show P.m-2*h+h = P.m-h by omega, liftMat_trace]
  have h₅ : P.full = (P.den : ℚ) • (1 : Mat ℚ) - P.full.adjugate := by
    have hc := TraceTwo.cayley P.full
    rw [show P.full.trace = (P.den : ℚ) from liftMat_trace _] at hc
    exact eq_sub_of_add_eq hc
  have hy := congrArg (fun Z => Z*N) (power_prefix E X P.full h₃)
  rw [h₄, h₅, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul] at hy
  have hv := congrArg (fun Z => Z*N) (split_adj X A P.full h₁ h₂)
  rw [show P.full.trace = (P.den : ℚ) from liftMat_trace _,
    show P.full-P.full.adjugate = (P.den : ℚ) • (1 : Mat ℚ) - (2 : ℚ) • P.full.adjugate by
      nth_rw 1 [h₅]; module] at hv
  simp only [add_mul, sub_mul, smul_mul_assoc, one_mul] at hv
  have hsign : P.sign (P.m-h) = E.det*X.det := by
    unfold E X sign
    rw [liftMat_det, liftMat_det, det_pow, det_pow, Int.cast_pow, Int.cast_pow, ← pow_add,
      show h+(P.m-2*h) = P.m-h by omega]
  have hsig : P.sign h = E.det := by simp [E, sign, det_pow]
  ext i j
  have he := congrArg (fun Z : Mat ℚ => Z i j) hy
  have hf := congrArg (fun Z : Mat ℚ => Z i j) hv
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he hf
  unfold mix fixed first second errorPart ratio invDen
  rw [hsign, hsig, show (P.tr (P.m-2*h) : ℚ) = X.trace from (liftMat_trace _).symm,
    show (P.tr (2*h) : ℚ) = A.trace from (liftMat_trace _).symm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact (normalize_entry _ _ _ _ _ _ _ _ _ _ _
    (by exact_mod_cast P.den_pos.ne' : (P.den : ℚ) ≠ 0) he hf).symm

end TracePeriod
end TruthMines.ContinuedFractions

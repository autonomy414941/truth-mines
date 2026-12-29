import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Algebra of Estimate.md, equation (1), on a common domain invariant under
all operators. R is the shifted radial derivative, L is multiplication by
the weight derivative, M,N,Q are its successive derivatives.
This extends the calculation in ../Conic/EndEstimate.lean to nonzero [R,A].
-/
namespace CriticalCollar
open scoped RealInnerProductSpace
noncomputable section

private def bracket {B : Type*} [Ring B] (a b : B) := a*b-b*a

section Algebra
variable {B : Type*} [Ring B]

private theorem mul_left (a b d : B) :
    bracket (a*b) d = a*bracket b d + bracket a d*b := by
  unfold bracket
  noncomm_ring

private theorem mul_right (a b d : B) :
    bracket a (b*d) = bracket a b*d + b*bracket a d := by
  unfold bracket
  noncomm_ring

private theorem self (a : B) : bracket a a = 0 := sub_self _

private theorem comm {R A L M N Q C : B}
    (rL : bracket R L = M) (rM : bracket R M = N) (rN : bracket R N = Q)
    (ar' : bracket A R = -C) (aL : bracket A L = 0) (aM : bracket A M = 0)
    (lM : bracket L M = 0) :
    bracket (-(R*R)+A-L*L) (L*R+L*R+M) =
      -(4*(R*M*R))-Q+4*(L*M*L) - (L*C+L*C) := by
  have lr : bracket L R = -M := by
    rw [← rL]
    unfold bracket
    noncomm_ring
  have step (V : B) :
      bracket (-(R*R)+A-L*L) V =
        -bracket (R*R) V + bracket A V - bracket (L*L) V := by
    unfold bracket
    noncomm_ring
  have dbl (V : B) : bracket V (L*R+L*R+M) =
      (bracket V L * R + L * bracket V R) +
      (bracket V L * R + L * bracket V R) + bracket V M := by
    unfold bracket
    noncomm_ring
  rw [step, mul_left, mul_left L L, dbl, dbl, dbl, rL, rM, self, ar', aL, aM,
      self, lr, lM]
  have p : R*M = N + M*R := by
    rw [← rM]
    unfold bracket
    noncomm_ring
  have q : R*N = Q + N*R := by
    rw [← rN]
    unfold bracket
    noncomm_ring
  have m : M*L = L*M := (sub_eq_zero.mp lM).symm
  simp only [zero_mul, mul_zero, add_zero, zero_add, mul_add, add_mul, neg_mul,
    mul_neg, neg_add_rev]
  simp only [← mul_assoc, p, add_mul, q]
  simp only [mul_assoc, m]
  noncomm_ring

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive-commutator pairing. The assumptions are identities on the
common domain, so no boundedness or extension of an operator is needed. -/
theorem pairing (R A L M N Q C : Module.End ℝ E)
    (rL : R*L-L*R = M) (rM : R*M-M*R = N) (rN : R*N-N*R = Q)
    (ar' : A*R-R*A = -C) (aL : A*L-L*A = 0) (aM : A*M-M*A = 0)
    (lM : L*M-M*L = 0)
    (hr : ∀ x y, ⟪R x,y⟫ = -⟪x,R y⟫)
    (hl : ∀ x y, ⟪L x,y⟫ = ⟪x,L y⟫) (v : E) :
    let P := -(R*R)+A-L*L
    let B := L*R+L*R+M
    ⟪(P*B-B*P) v,v⟫ =
      4*⟪M (R v),R v⟫ - ⟪Q v,v⟫ + 4*⟪M (L v),L v⟫ - 2*⟪L (C v),v⟫ := by
  dsimp only
  have h := comm (R:=R) (A:=A) (L:=L) (M:=M) (N:=N) (Q:=Q) (C:=C) rL rM rN ar' aL aM lM
  unfold bracket at h
  rw [h]
  have four (X : Module.End ℝ E) : 4 * X = X+X+X+X := by noncomm_ring
  rw [four, four]
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply,
    Module.End.mul_apply, inner_add_left, inner_sub_left, inner_neg_left, hr, hl]
  ring

/-- The signed Y pairing in the periodic commutator, through the
first perturbation V. The term with H*V is an allowed error. -/
theorem angular (H Z V : ℝ) :
    -(H+Z+V)^2 + 2*(H+Z+V)*(H-V) =
        H^2 - Z^2 - 4*Z*V - 2*H*V - 3*V^2 := by
  ring

/-- A sample uniform error bound for the mixed rho*H*angular term. -/
theorem mixed {c ρ : ℝ} (hρ : 0 ≤ ρ) (small : c^2*ρ ≤ 1/4) (h k : ℝ) :
    c*ρ*h*k ≤ (h^2+ρ*k^2)/4 := by
  have h1 := mul_le_mul_of_nonneg_right small (mul_nonneg hρ (sq_nonneg k))
  linarith only [h1, sq_nonneg (h/2 - c*ρ*k)]

/-- The growing part of the weight can use alpha = 3/4. -/
theorem growing (a g h m : ℝ) (ha : 3/4 ≤ a) (hm : 0 ≤ m) :
    g + h + m ≤ g + h + (4*a-2)*m := by
  linarith only [mul_le_mul_of_nonneg_right ha hm]

/-- Here h is the normalized available singular energy and m is the
weighted mass. The cap condition is the circle estimate times the
square of the chosen rate. -/
theorem capped (a g h m : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m) (gap : 6*m ≤ h) :
    g + h/2 + m ≤ g + h + (4*a-2)*m := by
  linarith only [gap, mul_nonneg ha hm]

theorem string_sign (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1) :
    x*(x-3)/(6*(x+1)) ≤ 0 ∧ (x*(x-3)/(6*(x+1)) = 0 ↔ x = 0) := by
  have hd : 0 < 6*(x+1) := by linarith
  have hn : x-3 < 0 := by linarith
  refine ⟨div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hx hn.le) hd.le, ?_⟩
  simp [div_eq_zero_iff, hd.ne', hn.ne]

/-- Exact divided difference from the equatorial value zero. -/
theorem string_opening (r : ℝ) (hr : r ≠ 0) :
    (-r^2+r)/(6*r^2) = -(r-1)/(6*r) := by
  field_simp
  ring

end
end CriticalCollar

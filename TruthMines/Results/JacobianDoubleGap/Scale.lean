module

public import TruthMines.Results.JacobianDoubleGap.Evaluation

/-!
# Degree bookkeeping for the same Taylor formula in two filtrations
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

/-- Both an ordinary weight bound and two simultaneous bounds with a
prescribed denominator have these properties. -/
structure Scale (K : Type*) [Field K] where
  ok : ℤ → RatY K → Prop
  zero : ∀ a, ok a 0
  coeff : ∀ c : K, ok 0 (con c)
  add : ∀ {a x y}, ok a x → ok a y → ok a (x+y)
  sub : ∀ {a x y}, ok a x → ok a y → ok a (x-y)
  mul : ∀ {a b x y}, ok a x → ok b y → ok (a+b) (x*y)
  grow : ∀ {a b x}, ok a x → a≤b → ok b x

variable {a b : ℤ} {x y : RatY K} {p : Polynomial K}

/-- The index counts multiples of a positive basic weight. -/
def singleScale (r s : ℤ) {d : ℤ} (hd : 0≤d) : Scale K where
  ok a x := Small r s (a*d) x
  zero _ := small_zero _ _ _
  coeff c := by rw [zero_mul]; exact small_con _ _ c
  add h h' := h.add h'
  sub h h' := h.sub h'
  mul h h' := (h.mul h').weaken (by rw [add_mul])
  grow h he := h.weaken (mul_le_mul_of_nonneg_right he hd)

namespace Scale

variable (v : Scale K)

theorem one : v.ok 0 1 := by simpa only [map_one] using v.coeff 1

theorem num (n : ℕ) [n.AtLeastTwo] : v.ok 0 (ofNat(n)) := by
  simpa only [map_ofNat] using v.coeff (ofNat(n))

theorem times (h : v.ok a x) (n : ℕ) [n.AtLeastTwo] : v.ok a (ofNat(n)*x) :=
  v.grow (v.mul (v.num n) h) (by omega)

theorem pow (h : v.ok a x) (n : ℕ) : v.ok (n*a) (x^n) := by
  induction n with
  | zero => simpa using v.one
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact v.mul ih h

theorem eval (h : v.ok 1 x) (p : Polynomial K) : v.ok p.natDegree (ev x p) := by
  induction p using Polynomial.recOnHorner with
  | M0 => rw [map_zero];exact v.zero _
  | MC p c _ _ ih =>
    rw [map_add,ev_C,add_comm p,Polynomial.natDegree_C_add]
    exact v.add ih (v.grow (v.coeff c) (Int.natCast_nonneg _))
  | MX p hp ih =>
    rw [map_mul,ev_X,Polynomial.natDegree_mul_X hp,Nat.cast_succ]
    exact v.mul ih h

variable [CharZero K]

theorem d_eval (h : v.ok 1 x) (p : Polynomial K) :
    v.ok (p.natDegree-1) (ev x p.derivative) := by
  by_cases hp : p.natDegree=0
  · rw [not_ne_iff.mp (mt Polynomial.derivative_ne_zero.mp (not_not.mpr hp)),map_zero]
    exact v.zero _
  exact v.grow (v.eval h _) (by have := p.natDegree_derivative_le;omega)

theorem dd_eval (h : v.ok 1 x) (p : Polynomial K) :
    v.ok (p.natDegree-2) (ev x p.derivative.derivative) := by
  by_cases hp : p.natDegree=0
  · rw [not_ne_iff.mp (mt Polynomial.derivative_ne_zero.mp (not_not.mpr hp)),
      map_zero,map_zero]
    exact v.zero _
  exact v.grow (v.d_eval h _) (by have := p.natDegree_derivative_le;omega)

theorem ddd_eval (h : v.ok 1 x) (p : Polynomial K) :
    v.ok (p.natDegree-3) (ev x p.derivative.derivative.derivative) := by
  by_cases hp : p.natDegree=0
  · rw [not_ne_iff.mp (mt Polynomial.derivative_ne_zero.mp (not_not.mpr hp)),
      map_zero,map_zero,map_zero]
    exact v.zero _
  exact v.grow (v.dd_eval h _) (by have := p.natDegree_derivative_le;omega)

end Scale

end
end TruthMines.JacobianDoubleGap

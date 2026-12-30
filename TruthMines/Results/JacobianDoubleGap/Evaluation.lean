module

public import TruthMines.Results.JacobianDoubleGap.Hamiltonian
public import TruthMines.Results.JacobianConsecutive.Value

/-!
# One-variable polynomials at a rational argument
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {r s a b w t : ℤ} {F G P Q T : LaurentPolyY K} {x y : RatY K}

def ev (x : RatY K) : Polynomial K →+* RatY K := Polynomial.eval₂RingHom con x

def subAt (F : LaurentPolyY K) : Polynomial K →+* LaurentPolyY K :=
  Polynomial.eval₂RingHom (algebraMap K (LaurentPolyY K)) F

variable {p q : Polynomial K} {m n : ℕ}

theorem ev_C (x : RatY K) (c : K) : ev x (Polynomial.C c) = con c :=
  Polynomial.eval₂_C _ _

theorem ev_X (x : RatY K) : ev x Polynomial.X = x := Polynomial.eval₂_X _ _

theorem ev_monomial (x : RatY K) (i : ℕ) (c : K) :
    ev x (Polynomial.monomial i c) = con c*x^i := Polynomial.eval₂_monomial _ _

theorem inc_subAt (F : LaurentPolyY K) (p : Polynomial K) :
    inc (subAt F p) = ev (inc F) p :=
  Polynomial.hom_eval₂ p (algebraMap K _) inc F

theorem subAt_val (F : LaurentPolyY K) (hp : p.natDegree ≤ m) :
    subAt F p = val m p.coeff F :=
  Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp) _

theorem subAt_bound (h : Bound r s a F) (ha : 0≤a) (hp : p.natDegree ≤ m) :
    Bound r s (m*a) (subAt F p) := by
  rw [subAt_val F hp]
  exact val_bound h ha _ _

theorem subAt_deriv (p : Polynomial K) (P F : LaurentPolyY K) :
    laurentBracket P (subAt F p) = subAt F p.derivative*laurentBracket P F := by
  rw [subAt_val F (Nat.le_succ p.natDegree),val_deriv,
    subAt_val F (p.natDegree_derivative_le.trans (Nat.sub_le _ _))]
  have he : grad p.coeff = p.derivative.coeff := by
    funext i
    simp [grad,Polynomial.coeff_derivative,mul_comm]
  rw [he]

theorem subAt_dy (p : Polynomial K) (F : LaurentPolyY K) :
    pderivY (subAt F p) = subAt F p.derivative*pderivY F := by
  simp only [←bracket_X,subAt_deriv]

theorem ham_ev (P : LaurentPolyY K) (x : RatY K) (p : Polynomial K) :
    ham P (ev x p)=ev x p.derivative*ham P x := by
  induction p using Polynomial.recOnHorner with
  | M0 =>
    rw [map_zero,map_zero,map_zero,zero_mul]
    simpa only [map_zero] using ham_con P 0
  | MC p c _ _ h =>
    rw [map_add,ev_C,ham_add,h,ham_con,add_zero,map_add,Polynomial.derivative_C,add_zero]
  | MX p _ h =>
    rw [map_mul,ev_X,ham_mul,h,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,
      map_add,map_mul,ev_X]
    ring

theorem Small.eval (h : Small r s a x) (ha : 0≤a) (hp : p.natDegree ≤ n) :
    Small r s (n*a) (ev x p) := by
  induction p using Polynomial.recOnHorner generalizing n with
  | M0 => rw [map_zero]; exact small_zero _ _ _
  | MC p c _ _ ih =>
    rw [add_comm,Polynomial.natDegree_C_add] at hp
    rw [map_add,ev_C]
    exact (ih hp).add ((small_con _ _ _).weaken (mul_nonneg (Int.natCast_nonneg n) ha))
  | MX p hne ih =>
    rw [Polynomial.natDegree_mul_X hne] at hp
    rw [map_mul,ev_X]
    exact ((ih le_rfl).mul h).weaken (by
      linarith [mul_le_mul_of_nonneg_right (show (p.natDegree:ℤ)+1 ≤ n by omega) ha])

theorem OrderAt.eval (h : OrderAt r s a x) (hr : r ≠ 0) (ha : 0<a) (hp : p ≠ 0) :
    OrderAt r s (p.natDegree*a) (ev x p) := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p c hz hc ih =>
    rw [map_add,ev_C,add_comm p,Polynomial.natDegree_C_add]
    by_cases he : p=0
    · rw [he,map_zero,zero_add,Polynomial.natDegree_zero,Nat.cast_zero,zero_mul,← inc_C]
      exact Sharp.inc_order ⟨bound_C _ _ _,by rw [face_C]; exact Polynomial.C_ne_zero.mpr hc⟩ hr
    have hpos : 0 < p.natDegree := by
      by_contra! hh
      have hu := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hh)
      rw [hz,map_zero] at hu
      exact he hu
    have hx := ih he
    refine ⟨hx.lim.add ((small_con _ _ _).weaken (mul_nonneg (Int.natCast_nonneg _) ha.le)), fun e => hx.high ?_⟩
    have hm : 0 < (p.natDegree:ℤ)*a := mul_pos (by exact_mod_cast hpos) ha
    simpa only [add_sub_cancel_right] using e.sub ((small_con _ _ c).weaken (by omega : 0≤(p.natDegree:ℤ)*a-1))
  | MX p hn ih =>
    rw [Polynomial.natDegree_mul_X hn,Nat.cast_succ,add_mul,one_mul,map_mul,ev_X]
    exact (ih hn).mul h hr

end
end TruthMines.JacobianDoubleGap

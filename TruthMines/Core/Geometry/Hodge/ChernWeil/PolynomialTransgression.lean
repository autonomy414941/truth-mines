module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TruthMines.Core.Geometry.Hodge.ChernWeil.ProjectorTrace

/-!
# Polynomial transgression of projector traces

The polynomial cylinder models an exterior form and its left `dt`
component as an upper-triangular matrix. The odd-trace identity gives
closedness in this cylinder, and formal integration of the `dt`
component makes the difference of the endpoint traces exact.
-/

namespace TruthMines.Core.Geometry.Hodge.PolynomialCylinder

open scoped Polynomial
open Polynomial

noncomputable section

section Polynomial

variable {R : Type*} [Ring R]

/-- Apply a homomorphism of additive groups to every polynomial coefficient. -/
def coeffMap (δ : R →+ R) : R[X] →+ R[X] where
  toFun p := p.sum fun n a => monomial n (δ a)
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (by intro i; simp)
    (by intro i a b; simp only [map_add])

@[simp] theorem coeffMap_monomial (δ : R →+ R) (k : ℕ) (x : R) :
    coeffMap δ (monomial k x) = monomial k (δ x) := by
  show (monomial k x).sum (fun n a => monomial n (δ a)) = _
  exact sum_monomial_index x _ (by rw [map_zero, map_zero])

@[simp] theorem coeff_coeffMap (δ : R →+ R) (p : R[X]) (n : ℕ) :
    (coeffMap δ p).coeff n = δ (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k a =>
      by_cases h : k = n
      · subst n; simp
      · simp [coeff_monomial, h]

theorem coeffMap_mul (σ : R →+* R) (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = δ x * y + σ x * δ y) (p q : R[X]) :
    coeffMap δ (p * q) = coeffMap δ p * q + p.map σ * coeffMap δ q := by
  ext n
  rw [coeff_coeffMap, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff_coeffMap, coeff_map, hδ]

@[simp] theorem coeffMap_derivative (δ : R →+ R) (p : R[X]) :
    coeffMap δ (derivative p) = derivative (coeffMap δ p) := by
  ext n
  rw [coeff_coeffMap, coeff_derivative, coeff_derivative, coeff_coeffMap]
  simpa only [nsmul_eq_mul', Nat.cast_succ] using δ.map_nsmul (n + 1) (p.coeff (n + 1))

theorem coeffMap_sq (δ : R →+ R) (hδ : ∀ x, δ (δ x) = 0) (p : R[X]) :
    coeffMap δ (coeffMap δ p) = 0 := by
  ext n
  simp only [coeff_coeffMap, coeff_zero, hδ]

theorem coeffMap_map_anti (σ : R →+* R) (δ : R →+ R)
    (hδ : ∀ x, δ (σ x) = -(σ (δ x))) (p : R[X]) :
    coeffMap δ (p.map σ) = -((coeffMap δ p).map σ) := by
  ext n
  simp only [coeff_coeffMap, coeff_map, coeff_neg, hδ]

theorem map_involutive (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (p : R[X]) :
    (p.map σ).map σ = p := by
  ext n
  simp only [coeff_map, hσ]

/-- Formally integrate a finite polynomial from zero to one by its coefficients. -/
noncomputable def integral [Module ℝ R] : R[X] →+ R where
  toFun p := p.sum fun k a => ((k + 1 : ℝ)⁻¹) • a
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)

@[simp] theorem integral_monomial [Module ℝ R] (k : ℕ) (a : R) :
    integral (monomial k a) = ((k + 1 : ℝ)⁻¹) • a :=
  sum_monomial_index a _ (smul_zero _)

theorem integral_coeffMap [Module ℝ R] (δ : R →ₗ[ℝ] R) (p : R[X]) :
    integral (coeffMap δ.toAddMonoidHom p) = δ (integral p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
      simp only [coeffMap_monomial, integral_monomial, LinearMap.map_smul]
      rfl

theorem integral_derivative [Module ℝ R] (p : R[X]) :
    integral (derivative p) = p.eval 1 - p.eval 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, eval_add, hp, hq]
      abel
  | monomial k a =>
      cases k with
      | zero => simp
      | succ k =>
          rw [derivative_monomial_succ, integral_monomial]
          simp only [eval_monomial, one_pow, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero,
            sub_zero]
          have hc : (k : R) + 1 = ((k + 1 : ℕ) : R) := (Nat.cast_succ k).symm
          rw [hc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          have h : (k : ℝ) + 1 ≠ 0 := by positivity
          rw [Nat.cast_succ, inv_mul_cancel₀ h, one_smul]

end Polynomial

end

open Matrix

variable {A : Type*} [Ring A]

/-- A form and its left `dt` component, realized in the native matrix ring. -/
def cylinder (σ : A →+* A) : Subring (Matrix (Fin 2) (Fin 2) A) where
  carrier := {X | X 1 0 = 0 ∧ X 0 0 = σ (X 1 1)}
  zero_mem' := by simp
  add_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    exact ⟨by simp [hX, hY], by simp [hX', hY']⟩
  one_mem' := by simp
  mul_mem' := by
    rintro X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hX', hY, hY']
  neg_mem' := by
    rintro X ⟨hX, hX'⟩
    exact ⟨by simp [hX], by simp [hX']⟩

namespace cylinder

variable (σ : A →+* A)

def mk (a b : A) : cylinder σ :=
  ⟨fun i j => if i = 0 then (if j = 0 then σ a else b) else (if j = 0 then 0 else a),
    by exact ⟨rfl, rfl⟩⟩

private theorem lower_left (X : cylinder σ) : X.val 1 0 = 0 := X.property.1

private theorem upper_left (X : cylinder σ) : X.val 0 0 = σ (X.val 1 1) := X.property.2

def body : cylinder σ →+* A where
  toFun X := X.val 1 1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := by change (1 : Matrix (Fin 2) (Fin 2) A) 1 1 = 1; simp
  map_mul' X Y := by
    change (X.val * Y.val) 1 1 = X.val 1 1 * Y.val 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, lower_left]

def dtPart : cylinder σ →+ A where
  toFun X := X.val 0 1
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem body_mk (a b : A) : body σ (mk σ a b) = a := rfl

@[simp] theorem dtPart_mk (a b : A) : dtPart σ (mk σ a b) = b := rfl

@[simp] theorem dtPart_one : dtPart σ 1 = 0 := by
  change (1 : Matrix (Fin 2) (Fin 2) A) 0 1 = 0
  simp

theorem dtPart_mul (X Y : cylinder σ) :
    dtPart σ (X * Y) = σ (body σ X) * dtPart σ Y + dtPart σ X * body σ Y := by
  show (X.val * Y.val) 0 1 = σ (X.val 1 1) * Y.val 0 1 + X.val 0 1 * Y.val 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, upper_left]

theorem ext {X Y : cylinder σ}
    (hbody : body σ X = body σ Y) (hpart : dtPart σ X = dtPart σ Y) : X = Y := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact (upper_left σ X).trans ((congrArg σ hbody).trans (upper_left σ Y).symm)
  · exact hpart
  · exact (lower_left σ X).trans (lower_left σ Y).symm
  · exact hbody

def incl : A →+* cylinder σ where
  toFun a := mk σ a 0
  map_zero' := ext σ (by simp) (by simp)
  map_add' a b := ext σ (by simp) (by simp)
  map_one' := ext σ (by simp) (by simp)
  map_mul' a b := ext σ (by simp) (by simp [dtPart_mul])

@[simp] theorem body_incl (a : A) : body σ (incl σ a) = a := rfl

@[simp] theorem dtPart_incl (a : A) : dtPart σ (incl σ a) = 0 := rfl

theorem incl_commute {a : A} (hp : σ a = a) (hc : ∀ b : A, Commute a b)
    (X : cylinder σ) : Commute (incl σ a) X := by
  apply ext σ
  · simp only [map_mul, body_incl]
    exact (hc _).eq
  · simp only [dtPart_mul, body_incl, dtPart_incl, hp, mul_zero, zero_mul, zero_add, add_zero]
    exact (hc _).eq

/-- The total Koszul parity sends `a + dt ∧ b` to `σ a - dt ∧ σ b`. -/
def parity : cylinder σ →+* cylinder σ where
  toFun X := mk σ (σ (body σ X)) (-(σ (dtPart σ X)))
  map_zero' := ext σ (by simp) (by simp)
  map_add' X Y := ext σ (by simp) (by simp [add_comm])
  map_one' := ext σ (by simp) (by simp)
  map_mul' X Y := ext σ (by simp) (by simp [dtPart_mul, mul_neg, neg_mul, add_comm])

@[simp] theorem body_parity (X : cylinder σ) :
    body σ (parity σ X) = σ (body σ X) := rfl

@[simp] theorem dtPart_parity (X : cylinder σ) :
    dtPart σ (parity σ X) = -(σ (dtPart σ X)) := rfl

theorem parity_incl {a : A} (hp : σ a = a) : parity σ (incl σ a) = incl σ a :=
  ext σ (by simp [hp]) (by simp)

/-- The total differential sends `a + dt ∧ b` to `δa + dt ∧ (dta - δb)`. -/
def diff (δ dt : A →+ A) : cylinder σ →+ cylinder σ where
  toFun X := mk σ (δ (body σ X)) (dt (body σ X) - δ (dtPart σ X))
  map_zero' := ext σ (by simp) (by simp)
  map_add' X Y := ext σ (by simp) (by simp only [dtPart_mk, map_add]; abel)

@[simp] theorem body_diff (δ dt : A →+ A) (X : cylinder σ) :
    body σ (diff σ δ dt X) = δ (body σ X) := rfl

@[simp] theorem dtPart_diff (δ dt : A →+ A) (X : cylinder σ) :
    dtPart σ (diff σ δ dt X) = dt (body σ X) - δ (dtPart σ X) := rfl

theorem diff_mul (δ dt : A →+ A)
    (hinv : ∀ x, σ (σ x) = x)
    (hδ : ∀ x y, δ (x * y) = δ x * y + σ x * δ y)
    (hdt : ∀ x y, dt (x * y) = dt x * y + x * dt y)
    (hanti : ∀ x, δ (σ x) = -(σ (δ x))) (X Y : cylinder σ) :
    diff σ δ dt (X * Y) =
      diff σ δ dt X * Y + parity σ X * diff σ δ dt Y := by
  apply ext σ
  · simp only [body_diff, map_mul, map_add, body_parity, hδ]
  · simp only [dtPart_diff, dtPart_mul, map_mul, map_add, body_diff, body_parity, dtPart_parity,
      hδ, hdt, hanti, hinv, mul_sub, sub_mul, neg_mul]
    abel

theorem diff_sq (δ dt : A →+ A)
    (hδ : ∀ x, δ (δ x) = 0)
    (hcomm : ∀ x, δ (dt x) = dt (δ x)) (X : cylinder σ) :
    diff σ δ dt (diff σ δ dt X) = 0 := by
  apply ext σ
  · simp [hδ]
  · simp [hδ, hcomm]

end cylinder

section MatrixTrace

variable {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem trace_mul_comm_of_entries (P X : Matrix ι ι A)
    (hc : ∀ i j x, Commute (P i j) x) :
    Matrix.trace (P * X) = Matrix.trace (X * P) := by
  change (∑ i : ι, (P * X) i i) = ∑ i : ι, (X * P) i i
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact (hc i j (X j i)).eq

private theorem matrixMap_diff_mul (σ : A →+* A) (δ : A →+ A)
    (hδ : ∀ a b, δ (a * b) = δ a * b + σ a * δ b) (X Y : Matrix ι ι A) :
    δ.mapMatrix (X * Y) = δ.mapMatrix X * Y + σ.mapMatrix X * δ.mapMatrix Y := by
  ext i j
  simp only [AddMonoidHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.mul_apply, Matrix.add_apply, map_sum, hδ, Finset.sum_add_distrib]

private theorem diff_trace_projector (σ : A →+* A) (δ : A →+ A)
    (hδ : ∀ a b, δ (a * b) = δ a * b + σ a * δ b)
    (hδδ : ∀ a, δ (δ a) = 0)
    (P : Matrix ι ι A) (hP : P * P = P)
    (hpar : σ.mapMatrix P = P)
    (hcentral : ∀ i j x, Commute (P i j) x) (n : ℕ) :
    δ (Matrix.trace (P * (δ.mapMatrix P) ^ (2 * n))) = 0 := by
  let S := δ.mapMatrix P
  have hPS : P * S + S * P = S := by
    have h := matrixMap_diff_mul σ δ hδ P P
    rw [hP, hpar, add_comm] at h
    exact h.symm
  have hS : δ.mapMatrix S = 0 := by
    ext i j
    exact hδδ (P i j)
  have h₁ : δ 1 = 0 := by
    have h := hδ 1 1
    simp only [mul_one, map_one, one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hpow (k : ℕ) : δ.mapMatrix (S ^ k) = 0 := by
    induction k with
    | zero =>
        rw [pow_zero]
        ext i j
        by_cases h : i = j <;>
          simp [AddMonoidHom.mapMatrix_apply, h, h₁]
    | succ k ih =>
        rw [pow_succ, matrixMap_diff_mul σ δ hδ, ih, hS, zero_mul, mul_zero, add_zero]
  change δ (Matrix.trace (P * S ^ (2 * n))) = 0
  rw [AddMonoidHom.map_trace, ← show δ.mapMatrix (P * S ^ (2 * n)) =
    (P * S ^ (2 * n)).map δ from rfl, matrixMap_diff_mul σ δ hδ, hpow,
    mul_zero, add_zero, ← pow_succ']
  exact trace_odd_power_of_projector hP hPS (trace_mul_comm_of_entries P · hcentral) n

end MatrixTrace

section PolynomialTrace

open scoped Polynomial
open Polynomial

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem commute_of_coeff {p : R[X]} (hp : ∀ k x, Commute (p.coeff k) x) (q : R[X]) :
    Commute p q := by
  show p * q = q * p
  ext n
  simp only [coeff_mul]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro ik _
  exact (hp ik.2 (q.coeff ik.1)).eq

/-- The derivative in the path parameter of an even projector trace is
an exterior coboundary, realized by the `dt` component of the closed trace
in the ordinary differential algebra of a polynomial cylinder. -/
theorem trace_transgression (σ : R →+* R) (δ : R →+ R)
    (hinv : ∀ a, σ (σ a) = a)
    (hδ : ∀ a b, δ (a * b) = δ a * b + σ a * δ b)
    (hsq : ∀ a, δ (δ a) = 0) (hanti : ∀ a, δ (σ a) = -(σ (δ a)))
    (P : Matrix ι ι R[X]) (hp : P * P = P)
    (hpσ : ∀ i j k, σ ((P i j).coeff k) = (P i j).coeff k)
    (hpcentral : ∀ i j k a, Commute ((P i j).coeff k) a) (n : ℕ) :
    ∃ q : R[X],
      derivative (Matrix.trace (P * (P.map (coeffMap δ)) ^ (2 * n))) = coeffMap δ q := by
  let s := mapRingHom σ
  let d := coeffMap δ
  let dt := (derivative (R := R)).toAddMonoidHom
  let Q := (cylinder.incl s).mapMatrix P
  let D := cylinder.diff s d dt
  have hQ : Q * Q = Q := by
    change (cylinder.incl s).mapMatrix P * (cylinder.incl s).mapMatrix P =
      (cylinder.incl s).mapMatrix P
    rw [← map_mul, hp]
  have hPpar (i j : ι) : s (P i j) = P i j := by
    ext k
    exact (coeff_map σ k).trans (hpσ i j k)
  have hpar : (cylinder.parity s).mapMatrix Q = Q := by
    ext1 i j
    exact cylinder.parity_incl s (hPpar i j)
  have hcentral (i j : ι) (x : cylinder s) : Commute (Q i j) x :=
    cylinder.incl_commute s (hPpar i j) (commute_of_coeff (hpcentral i j)) x
  have hDm := cylinder.diff_mul s d dt (map_involutive σ hinv) (coeffMap_mul σ δ hδ)
    (fun _ _ => derivative_mul) (coeffMap_map_anti σ δ hanti)
  have hDs := cylinder.diff_sq s d dt (coeffMap_sq δ hsq) (coeffMap_derivative δ)
  have hz := diff_trace_projector (cylinder.parity s) D hDm hDs Q hQ hpar hcentral n
  let C := Matrix.trace (Q * (D.mapMatrix Q) ^ (2 * n))
  have ht : D C = 0 := hz
  have hbody : cylinder.body s C =
      Matrix.trace (P * (P.map d) ^ (2 * n)) := by
    dsimp only [C]
    rw [AddMonoidHom.map_trace]
    change Matrix.trace ((cylinder.body s).mapMatrix (Q * (D.mapMatrix Q) ^ (2 * n))) = _
    have h₁ : (cylinder.body s).mapMatrix Q = P := rfl
    have h₂ : (cylinder.body s).mapMatrix (D.mapMatrix Q) = P.map d := rfl
    rw [map_mul, map_pow, h₁, h₂]
  refine ⟨cylinder.dtPart s C, ?_⟩
  have hc := congrArg (cylinder.dtPart s) ht
  change cylinder.dtPart s (cylinder.diff s d dt C) = cylinder.dtPart s 0 at hc
  rw [cylinder.dtPart_diff, map_zero, sub_eq_zero, hbody] at hc
  exact hc

private def evalEndpoint (t : Bool) : R[X] →+* R :=
  eval₂RingHom' (RingHom.id R) (if t then 1 else 0) (by
    intro x
    cases t <;> simp [Commute])

private theorem evalEndpoint_apply (t : Bool) (p : R[X]) :
    evalEndpoint t p = p.eval (if t then 1 else 0) := rfl

private theorem evalEndpoint_coeffMap (δ : R →+ R) (t : Bool) (p : R[X]) :
    evalEndpoint t (coeffMap δ p) = δ (evalEndpoint t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
      cases t with
      | false =>
          simp only [coeffMap_monomial, evalEndpoint_apply, Bool.false_eq_true,
            ite_false, ← coeff_zero_eq_eval_zero, ← coeff_coeffMap δ (monomial k a) 0,
            coeffMap_monomial]
      | true => simp [evalEndpoint_apply, eval_monomial]

/-- Endpoint traces of an idempotent polynomial path differ by an exterior
coboundary. The proof uses formal integration, so the parameter path needs
no extra analytic integration assumptions. -/
public theorem trace_endpoints_exact [Module ℝ R] (σ : R →+* R) (δ : R →ₗ[ℝ] R)
    (hinv : ∀ a, σ (σ a) = a)
    (hδ : ∀ a b, δ (a * b) = δ a * b + σ a * δ b)
    (hsq : ∀ a, δ (δ a) = 0) (hanti : ∀ a, δ (σ a) = -(σ (δ a)))
    (P : Matrix ι ι R[X]) (hp : P * P = P)
    (hpσ : ∀ i j k, σ ((P i j).coeff k) = (P i j).coeff k)
    (hpcentral : ∀ i j k a, Commute ((P i j).coeff k) a)
    (P₀ P₁ : Matrix ι ι R)
    (h₀ : ∀ i j, (P i j).eval 0 = P₀ i j) (h₁ : ∀ i j, (P i j).eval 1 = P₁ i j)
    (n : ℕ) :
    ∃ b : R, Matrix.trace (P₁ * (P₁.map δ) ^ (2 * n)) -
      Matrix.trace (P₀ * (P₀.map δ) ^ (2 * n)) = δ b := by
  obtain ⟨q, hq⟩ := trace_transgression σ δ.toAddMonoidHom hinv hδ hsq hanti P hp hpσ hpcentral n
  let T := Matrix.trace (P * (P.map (coeffMap δ.toAddMonoidHom)) ^ (2 * n))
  have hdiff : derivative T = coeffMap δ.toAddMonoidHom q := hq
  refine ⟨integral q, ?_⟩
  have hT : T.eval 1 - T.eval 0 = δ (integral q) := by
    rw [← integral_derivative, hdiff, integral_coeffMap]
  have heval (t : Bool) (Y : Matrix ι ι R) (hy : ∀ i j,
      (P i j).eval (if t then 1 else 0) = Y i j) :
      T.eval (if t then 1 else 0) = Matrix.trace (Y * (Y.map δ) ^ (2 * n)) := by
    let f : R[X] →+* R := evalEndpoint t
    have hleft : f.mapMatrix P = Y := Matrix.ext hy
    have hright : f.mapMatrix (P.map (coeffMap δ.toAddMonoidHom)) = Y.map δ := by
      ext1 i j
      change evalEndpoint t (coeffMap δ.toAddMonoidHom (P i j)) = δ (Y i j)
      rw [evalEndpoint_coeffMap]
      exact congrArg δ (hy i j)
    change f T = _
    dsimp only [T]
    rw [AddMonoidHom.map_trace]
    change Matrix.trace (f.mapMatrix (P * (P.map (coeffMap δ.toAddMonoidHom)) ^ (2 * n))) = _
    rw [map_mul, map_pow, hleft, hright]
  exact (congrArg₂ (· - ·) (heval true P₁ h₁).symm (heval false P₀ h₀).symm).trans hT

/-- Formal integration of the left dt-part works for every closed cylinder
element, not just the trace attached to a polynomial projector. -/
private theorem closedCylinder_endpoints_exact {R : Type*} [Ring R] [Module ℝ R]
    (σ : R →+* R) (d : R →ₗ[ℝ] R) (X : cylinder (mapRingHom σ))
    (hX : cylinder.diff (mapRingHom σ) (coeffMap d.toAddMonoidHom)
      (derivative (R := R)).toAddMonoidHom X = 0) :
    (cylinder.body (mapRingHom σ) X).eval 1 - (cylinder.body (mapRingHom σ) X).eval 0 =
      d (integral (cylinder.dtPart (mapRingHom σ) X)) := by
  have h := congrArg (cylinder.dtPart (mapRingHom σ)) hX
  rw [cylinder.dtPart_diff, map_zero, sub_eq_zero] at h
  change derivative (cylinder.body (mapRingHom σ) X) =
    coeffMap d.toAddMonoidHom (cylinder.dtPart (mapRingHom σ) X) at h
  rw [← integral_derivative, h, integral_coeffMap]

private theorem diff_parity_anti {A : Type*} [Ring A] (σ : A →+* A)
    (δ dt : A →+ A) (hδ : ∀ x, δ (σ x) = -(σ (δ x)))
    (hdt : ∀ x, dt (σ x) = σ (dt x)) (X : cylinder σ) :
    cylinder.diff σ δ dt (cylinder.parity σ X) =
      -(cylinder.parity σ (cylinder.diff σ δ dt X)) := by
  apply cylinder.ext σ
  · simp only [cylinder.body_diff, cylinder.body_parity, map_neg, hδ]
  · simp only [cylinder.dtPart_diff, cylinder.dtPart_parity, cylinder.body_parity,
      map_neg, hδ, hdt, neg_neg, map_sub]
private theorem commuteTwisted_of_coeff {R : Type*} [Ring R] (σ : R →+* R)
    {p : R[X]} (hp : ∀ k x, p.coeff k * x = σ x * p.coeff k) (q : R[X]) :
    p * q = q.map σ * p := by
  ext n
  simp only [coeff_mul, coeff_map]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  intro ik _
  exact hp ik.2 (q.coeff ik.1)
private theorem evenCylinder_commutes {R : Type*} [Ring R] (σ : R →+* R)
    (hEven : ∀ a b, σ a = a → Commute a b)
    (hOdd : ∀ a b, σ a = -a → a * b = σ b * a)
    (X Y : cylinder (mapRingHom σ)) (hX : cylinder.parity (mapRingHom σ) X = X) :
    Commute X Y := by
  let s := mapRingHom σ
  have he : s (cylinder.body s X) = cylinder.body s X := congrArg (cylinder.body s) hX
  have ho : s (cylinder.dtPart s X) = -(cylinder.dtPart s X) := by
    have h : -(s (cylinder.dtPart s X)) = cylinder.dtPart s X :=
      congrArg (cylinder.dtPart s) hX
    exact neg_eq_iff_eq_neg.mp h
  have hE (q : R[X]) : Commute (cylinder.body s X) q :=
    commute_of_coeff (fun k a => hEven _ a (by
      have h := congrArg (fun p : R[X] => p.coeff k) he
      change ((cylinder.body s X).map σ).coeff k = (cylinder.body s X).coeff k at h
      rw [coeff_map] at h
      exact h)) q
  have hO (q : R[X]) : cylinder.dtPart s X * q = s q * cylinder.dtPart s X :=
    commuteTwisted_of_coeff σ (fun k a => hOdd _ a (by
      have h := congrArg (fun p : R[X] => p.coeff k) ho
      change ((cylinder.dtPart s X).map σ).coeff k = (-(cylinder.dtPart s X)).coeff k at h
      rw [coeff_map, coeff_neg] at h
      exact h)) q
  apply cylinder.ext s
  · simp only [map_mul]
    exact (hE _).eq
  · rw [cylinder.dtPart_mul, cylinder.dtPart_mul, he, (hE _).eq, hO, add_comm]
private theorem projectedPowerBianchi {A : Type*} [Ring A] (σ : A →+* A) (d : A →+ A)
    (hd : ∀ a b, d (a * b) = d a * b + σ a * d b)
    (hdd : ∀ a, d (d a) = 0) (P C : A) (hP : σ P = P) (hC : σ C = -C)
    (hp : d P = P * C - C * P) (hF : σ (d C + C*C) = d C + C*C) (n : ℕ) :
    d (P * (d C + C*C) ^ n) = P * (d C + C*C) ^ n * C - C * (P * (d C + C*C) ^ n) := by
  let F := d C + C*C
  have hb : d F = F * C - C * F := by
    dsimp only [F]
    rw [map_add, hdd, zero_add, hd, hC, neg_mul]
    noncomm_ring
  have h₁ : d 1 = 0 := by
    have h := hd 1 1
    simp only [mul_one, map_one, one_mul] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hPow (k : ℕ) : d (F ^ k) = F ^ k * C - C * F ^ k := by
    induction k with
    | zero => simp [h₁]
    | succ k ih =>
      have hF' : σ F = F := hF
      rw [pow_succ', hd, hF', hb, ih]
      noncomm_ring
  change d (P * F ^ n) = _
  rw [hd, hP, hp, hPow]
  noncomm_ring
variable [Module ℝ R]

private theorem trace_of_projectedPolynomialConnection_endpoints
    (σ : R →+* R) (δ : R →ₗ[ℝ] R)
    (hinv : ∀ x, σ (σ x) = x)
    (hδ : ∀ x y, δ (x * y) = δ x * y + σ x * δ y)
    (hsq : ∀ x, δ (δ x) = 0) (hanti : ∀ x, δ (σ x) = -(σ (δ x)))
    (hEven : ∀ a b, σ a = a → Commute a b)
    (hOdd : ∀ a b, σ a = -a → a * b = σ b * a)
    (P : Matrix ι ι R) (A : Matrix ι ι R[X])
    (hP : σ.mapMatrix P = P) (hA : (mapRingHom σ).mapMatrix A = -A)
    (hpar : (C : R →+* R[X]).mapMatrix (δ.toAddMonoidHom.mapMatrix P) =
      (C : R →+* R[X]).mapMatrix P * A - A * (C : R →+* R[X]).mapMatrix P)
    (n : ℕ) :
    let A₀ := (evalEndpoint (R := R) false).mapMatrix A
    let A₁ := (evalEndpoint (R := R) true).mapMatrix A
    ∃ b : R,
      Matrix.trace (P * (δ.toAddMonoidHom.mapMatrix A₁ + A₁*A₁)^n) -
        Matrix.trace (P * (δ.toAddMonoidHom.mapMatrix A₀ + A₀*A₀)^n) = δ b := by
  dsimp only
  let s := mapRingHom σ
  let d := coeffMap δ.toAddMonoidHom
  let dt := (derivative (R := R)).toAddMonoidHom
  let j := cylinder.incl s
  let S := cylinder.parity s
  let D := cylinder.diff s d dt
  let Q := j.mapMatrix ((C : R →+* R[X]).mapMatrix P)
  let G := j.mapMatrix A
  let F := D.mapMatrix G + G*G
  let Z := Q * F ^ n
  have hDm := cylinder.diff_mul s d dt (map_involutive σ hinv) (coeffMap_mul σ δ.toAddMonoidHom hδ)
    (fun _ _ => derivative_mul) (coeffMap_map_anti σ δ.toAddMonoidHom hanti)
  have hDs := cylinder.diff_sq s d dt (coeffMap_sq δ.toAddMonoidHom hsq)
    (coeffMap_derivative δ.toAddMonoidHom)
  have hDanti := diff_parity_anti s d dt (coeffMap_map_anti σ δ.toAddMonoidHom hanti)
    (fun p => derivative_map p σ)
  have hDmatAnti (L : Matrix ι ι (cylinder s)) :
      D.mapMatrix (S.mapMatrix L) = -(S.mapMatrix (D.mapMatrix L)) := by
    ext1 i j
    exact hDanti (L i j)
  have hQ : S.mapMatrix Q = Q := by
    ext1 i j
    apply cylinder.parity_incl s
    change (C (P i j)).map σ = C (P i j)
    rw [Polynomial.map_C]
    exact congrArg (fun M : Matrix ι ι R => C (M i j)) hP
  have hG : S.mapMatrix G = -G := by
    ext1 i k
    apply cylinder.ext s
    · change s (A i k) = -(A i k)
      exact congrArg (fun M : Matrix ι ι R[X] => M i k) hA
    · change -(s 0) = -0
      rw [map_zero]
  have hF : S.mapMatrix F = F := by
    have h : S.mapMatrix (D.mapMatrix G) = D.mapMatrix G := by
      have he := hDmatAnti G
      rw [hG, map_neg] at he
      exact (neg_injective he).symm
    change S.mapMatrix (D.mapMatrix G + G*G) = _
    rw [map_add, h, map_mul, hG, neg_mul_neg]
  have hparallel : D.mapMatrix Q = Q * G - G * Q := by
    have hdQ : D.mapMatrix Q =
        j.mapMatrix ((C : R →+* R[X]).mapMatrix (δ.toAddMonoidHom.mapMatrix P)) := by
      ext1 i k
      apply cylinder.ext s
      · change coeffMap δ.toAddMonoidHom (C (P i k)) = C (δ (P i k))
        simp only [← monomial_zero_left, coeffMap_monomial]
        rfl
      · change derivative (C (P i k)) - (d 0) = 0
        simp [d]
    rw [hdQ, hpar, map_sub, map_mul, map_mul]
  have hz : D.mapMatrix Z = Z * G - G * Z :=
    projectedPowerBianchi S.mapMatrix D.mapMatrix (matrixMap_diff_mul S D hDm)
      (fun L => Matrix.ext fun i j => hDs (L i j)) Q G hQ hG hparallel hF n
  have hZ : S.mapMatrix Z = Z := by
    change S.mapMatrix (Q * F^n) = _
    rw [map_mul, map_pow, hQ, hF]
  have htr : D (Matrix.trace Z) = 0 := by
    rw [AddMonoidHom.map_trace]
    change Matrix.trace (D.mapMatrix Z) = 0
    rw [hz, Matrix.trace_sub,
      trace_mul_comm_of_entries Z G (fun i k X => evenCylinder_commutes σ hEven hOdd
        (Z i k) X (congrArg (fun M : Matrix ι ι (cylinder s) => M i k) hZ)), sub_self]
  let b := integral (cylinder.dtPart s (Matrix.trace Z))
  have hexact := closedCylinder_endpoints_exact σ δ (Matrix.trace Z) htr
  refine ⟨b, ?_⟩
  have e (t : Bool) :
      evalEndpoint t (cylinder.body s (Matrix.trace Z)) =
        Matrix.trace (P * (δ.toAddMonoidHom.mapMatrix ((evalEndpoint t).mapMatrix A) +
          (evalEndpoint t).mapMatrix A * (evalEndpoint t).mapMatrix A)^n) := by
    let e := (evalEndpoint (R := R) t).comp (cylinder.body s)
    change e (Matrix.trace Z) = _
    rw [AddMonoidHom.map_trace]
    change Matrix.trace (e.mapMatrix (Q * F^n)) = _
    have eQ : e.mapMatrix Q = P := by
      ext1 i k
      change evalEndpoint t (C (P i k)) = P i k
      rw [evalEndpoint_apply, eval_C]
    have eG : e.mapMatrix G = (evalEndpoint t).mapMatrix A := rfl
    have eDG : e.mapMatrix (D.mapMatrix G) =
        δ.toAddMonoidHom.mapMatrix ((evalEndpoint t).mapMatrix A) := by
      ext1 i k
      exact evalEndpoint_coeffMap δ.toAddMonoidHom t (A i k)
    rw [map_mul, map_pow, eQ, show e.mapMatrix F =
      e.mapMatrix (D.mapMatrix G + G*G) from rfl, map_add, map_mul, eDG, eG]
  have ha := e true
  have hb := e false
  rw [evalEndpoint_apply] at ha hb
  exact (congrArg₂ (· - ·) ha.symm hb.symm).trans hexact


/-- The trace powers of two connections preserving the same even projector
differ by an exact element, by polynomial interpolation of the connections. -/
public theorem projectedConnection_trace_endpoints_exact
    (σ : R →+* R) (δ : R →ₗ[ℝ] R)
    (hinv : ∀ x, σ (σ x) = x)
    (hδ : ∀ x y, δ (x * y) = δ x * y + σ x * δ y)
    (hsq : ∀ x, δ (δ x) = 0) (hanti : ∀ x, δ (σ x) = -(σ (δ x)))
    (hEven : ∀ a b, σ a = a → Commute a b)
    (hOdd : ∀ a b, σ a = -a → a * b = σ b * a)
    (P A₀ A₁ : Matrix ι ι R) (hP : σ.mapMatrix P = P)
    (hA₀ : σ.mapMatrix A₀ = -A₀) (hA₁ : σ.mapMatrix A₁ = -A₁)
    (hpar₀ : δ.toAddMonoidHom.mapMatrix P = P*A₀ - A₀*P)
    (hpar₁ : δ.toAddMonoidHom.mapMatrix P = P*A₁ - A₁*P)
    (n : ℕ) :
    ∃ b : R, Matrix.trace (P * (δ.toAddMonoidHom.mapMatrix A₁ + A₁ * A₁)^n) -
      Matrix.trace (P * (δ.toAddMonoidHom.mapMatrix A₀ + A₀ * A₀)^n) = δ b := by
  let lift : Matrix ι ι R →+* Matrix ι ι R[X] := (C : R →+* R[X]).mapMatrix
  let Z : Matrix ι ι R[X] := diagonal (fun _ => X)
  let A := lift A₀ + Z * lift (A₁ - A₀)
  have hc : Commute (lift P) Z := by
    show lift P * Z = Z * lift P
    ext1 i j
    simp only [Z, Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact (X_mul_C (P i j)).symm
  have hdiff : P*(A₁ - A₀) = (A₁ - A₀)*P := by
    apply sub_eq_zero.mp
    calc
      _ = (P*A₁ - A₁*P) - (P*A₀ - A₀*P) := by noncomm_ring
      _ = 0 := by rw [← hpar₀, ← hpar₁, sub_self]
  have hpar : lift (δ.toAddMonoidHom.mapMatrix P) = lift P * A - A * lift P := by
    have h := congrArg lift hdiff
    rw [map_mul, map_mul] at h
    symm
    calc
      _ = lift P * lift A₀ - lift A₀ * lift P +
          (lift P * Z) * lift (A₁ - A₀) - Z * (lift (A₁ - A₀) * lift P) := by
        dsimp only [A]
        noncomm_ring
      _ = lift (P*A₀ - A₀*P) := by
        rw [hc.eq, mul_assoc Z, h, add_sub_cancel_right, map_sub, map_mul, map_mul]
      _ = _ := congrArg lift hpar₀.symm
  let S : Matrix ι ι R[X] →+* Matrix ι ι R[X] := (mapRingHom σ).mapMatrix
  have hZ : S Z = Z := by
    ext1 i j
    by_cases hij : i = j
    · subst j
      change (Z i i).map σ = Z i i
      simp [Z]
    · change (Z i j).map σ = Z i j
      simp [Z, hij]
  have hS_lift (W : Matrix ι ι R) : S (lift W) = lift (σ.mapMatrix W) := by
    ext1 i j
    change (C (W i j)).map σ = C (σ (W i j))
    rw [Polynomial.map_C]
  have hA : S A = -A := by
    have hn : -A₁ - -A₀ = -(A₁ - A₀) := by abel
    change S (lift A₀ + Z * lift (A₁-A₀)) = -(lift A₀ + Z * lift (A₁-A₀))
    rw [map_add, map_mul, hZ, hS_lift, hS_lift, map_sub, hA₁, hA₀,
      hn, map_neg, map_neg, mul_neg, ← neg_add]
  have eLift (t : Bool) (W : Matrix ι ι R) :
      (evalEndpoint t).mapMatrix (lift W) = W := by
    ext1 i j
    change evalEndpoint t (C (W i j)) = W i j
    rw [evalEndpoint_apply, eval_C]
  have eZ (t : Bool) : (evalEndpoint t).mapMatrix Z = if t then 1 else 0 := by
    ext1 i j
    by_cases h : i = j <;> cases t <;>
      simp [Z, Matrix.one_apply, h, evalEndpoint_apply, eval_X]
  have e₀ : (evalEndpoint false).mapMatrix A = A₀ := by
    dsimp only [A]
    rw [map_add, map_mul, eLift, eLift, eZ]
    simp
  have e₁ : (evalEndpoint true).mapMatrix A = A₁ := by
    dsimp only [A]
    rw [map_add, map_mul, eLift, eLift, eZ]
    simp
  have h := trace_of_projectedPolynomialConnection_endpoints σ δ hinv hδ hsq hanti hEven hOdd P A hP hA hpar n
  dsimp only at h
  simpa only [e₀, e₁] using h

end PolynomialTrace

end TruthMines.Core.Geometry.Hodge.PolynomialCylinder

namespace TruthMines.Core.Geometry.Hodge

open scoped Polynomial
open Matrix Polynomial
noncomputable section

variable {A : Type*} [CommRing A] {ι κ : Type*} [Fintype ι] [Fintype κ]

private theorem map_polynomial_id {i j k : Type*} [Fintype j] {L : Matrix i j A} {R : Matrix j k A}
    {S : Matrix i k A} (h : L * R = S) :
    L.map (C : A →+* A[X]) * R.map (C : A →+* A[X]) = S.map (C : A →+* A[X]) :=
  (Matrix.map_mul (f := (C : A →+* A[X]))).symm.trans (congrArg (·.map (C : A →+* A[X])) h)

private theorem evalRingHom_map_smul_C {i j : Type*} (W : Matrix i j A) (x : A[X]) (t : A) :
    (x • W.map (C : A →+* A[X])).map (evalRingHom t) = x.eval t • W := by
  ext1 i j
  simp [Matrix.smul_apply, smul_eq_mul]

/-- Isomorphic finite projectors, after adding zero blocks, are joined by a
polynomial path of idempotents. The two polynomial pairs satisfy a Bézout
identity, replacing any analytic rotation by an exact finite calculation. -/
public theorem polynomial_stabilized_projector_path
    (p : Matrix ι ι A) (q : Matrix κ κ A) (u : Matrix κ ι A) (v : Matrix ι κ A)
    (hp : p * p = p) (hq : q * q = q)
    (hup : u * p = u) (hqu : q * u = u) (hpv : p * v = v) (hvq : v * q = v)
    (huv : u * v = q) (hvu : v * u = p) :
    ∃ P : Matrix (ι ⊕ κ) (ι ⊕ κ) A[X], P * P = P ∧
      P.map (evalRingHom 0) = fromBlocks p 0 0 0 ∧
      P.map (evalRingHom 1) = fromBlocks 0 0 0 q := by
  let pp := p.map (C : A →+* A[X])
  let qq := q.map (C : A →+* A[X])
  let uu := u.map (C : A →+* A[X])
  let vv := v.map (C : A →+* A[X])
  have hpp : pp * pp = pp := map_polynomial_id hp
  have hqq : qq * qq = qq := map_polynomial_id hq
  have huup : uu * pp = uu := map_polynomial_id hup
  have hqqu : qq * uu = uu := map_polynomial_id hqu
  have hppv : pp * vv = vv := map_polynomial_id hpv
  have hvvq : vv * qq = vv := map_polynomial_id hvq
  have huuv : uu * vv = qq := map_polynomial_id huv
  have hvvu : vv * uu = pp := map_polynomial_id hvu
  let a : A[X] := 1 - X
  let b : A[X] := X
  let c : A[X] := (1 - X) * (1 + 2 * X)
  let d : A[X] := X * (3 - 2 * X)
  have hid : a * c + b * d = 1 := by dsimp [a, b, c, d]; ring
  have hab (s t : A[X]) : (a * t) * (s * c) + (b * t) * (s * d) = s * t := by
    calc
      _ = (s * t) * (a * c + b * d) := by ring
      _ = _ := by rw [hid, mul_one]
  let P : Matrix (ι ⊕ κ) (ι ⊕ κ) A[X] :=
    fromBlocks ((a * c) • pp) ((a * d) • vv) ((b * c) • uu) ((b * d) • qq)
  refine ⟨P, ?_, ?_, ?_⟩
  · dsimp only [P]
    rw [fromBlocks_multiply]
    simp only [Matrix.smul_mul, Matrix.mul_smul, hpp, hqq, huup, hqqu,
      hppv, hvvq, huuv, hvvu, smul_smul, ← add_smul, hab]
  · dsimp only [P, pp, qq, uu, vv]
    simp only [fromBlocks_map, evalRingHom_map_smul_C]
    simp [a, b, c, d]
  · dsimp only [P, pp, qq, uu, vv]
    simp only [fromBlocks_map, evalRingHom_map_smul_C]
    simp [a, b, c, d, show (3 : A) - 2 = 1 by ring]

end
end TruthMines.Core.Geometry.Hodge

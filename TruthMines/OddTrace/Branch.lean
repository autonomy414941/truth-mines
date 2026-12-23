module

public import TruthMines.OddTrace.Fiber
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Independence of the two quadratic extensions at a generic point

Over the generic abscissa the ordinate and the common lift give two
quadratic extensions. Each of the three square classes is nontrivial,
as witnessed by a different simple zero at one of the two branch
values. The argument is valid over any coefficient field of
characteristic zero, including a function field in the base parameter.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Branch

open Polynomial

variable {k : Type*} [Field k]

theorem rational_square {P : k[X]} (h : IsSquare (algebraMap k[X] (RatFunc k) P)) :
    IsSquare P := by
  obtain ⟨z,hz⟩ := h
  have hi : IsIntegral k[X] (z^2) := by
    rw [sq,← hz]
    exact isIntegral_algebraMap
  obtain ⟨Q,hQ⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (by decide : 0 < 2) hi
  refine ⟨Q,IsFractionRing.injective k[X] (RatFunc k) ?_⟩
  rw [map_mul,hQ,hz]

theorem simple_zero (a : k) (P : k[X]) (ha : P.eval a ≠ 0) :
    ¬IsSquare (algebraMap k[X] (RatFunc k) ((X-C a)*P)) := by
  intro h
  obtain ⟨Q,hQ⟩ := rational_square h
  have hd : X - C a ∣ Q*Q := ⟨P,hQ.symm⟩
  have he := (prime_X_sub_C a).dvd_mul.mp hd
  obtain ⟨T,rfl⟩ := he.elim id id
  have hp : P = T*((X-C a)*T) := by
    apply mul_left_cancel₀ (prime_X_sub_C a).ne_zero
    rw [hQ,mul_assoc]
  exact ha (by rw [hp];simp)

def disc (k : Type*) [Field k] : k[X] := X^2 - 4

def phi (g : k) : k[X] := X^5 - 5*X^3 + 5*X + C g

def branch (g σ : k) : k[X] := (X+C (2*σ))*phi g

variable [CharZero k] {g σ : k}

omit [CharZero k] in
theorem disc_factor (hs : σ^2 = 1) :
    disc k = (X-C (2*σ))*(X+C (2*σ)) := by
  rw [mul_comm,← sq_sub_sq,← map_pow,mul_pow,hs]
  norm_num [disc]
  exact (map_ofNat C 4).symm

theorem values (hs : σ^2 = 1) (g : k) :
    (phi g).eval (2*σ) = g+2*σ ∧ (phi g).eval (-2*σ) = g-2*σ := by
  simp [phi]
  grind

theorem offset (hs : σ^2 = 1) : 2*σ + 2*σ ≠ 0 := by
  have hn : σ ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero hn)

theorem disc_nonsquare (k : Type*) [Field k] [CharZero k] :
    ¬IsSquare (algebraMap k[X] (RatFunc k) (disc k)) := by
  rw [disc_factor (one_pow 2 : (1:k)^2=1)]
  apply simple_zero
  norm_num

theorem branch_nonsquare (hs : σ^2 = 1) (hg : g ≠ 2*σ) :
    ¬IsSquare (algebraMap k[X] (RatFunc k) (branch g σ)) := by
  rw [branch,← sub_neg_eq_add,← map_neg]
  apply simple_zero
  rw [← neg_mul,(values hs g).2]
  exact sub_ne_zero.mpr hg

theorem product_nonsquare (hs : σ^2 = 1) (hg : g ≠ -(2*σ)) :
    ¬IsSquare (algebraMap k[X] (RatFunc k) (disc k * branch g σ)) := by
  rw [disc_factor hs,mul_assoc]
  apply simple_zero
  rw [branch,eval_mul,eval_mul,eval_add,eval_X,eval_C,(values hs g).1]
  exact mul_ne_zero (offset hs) (mul_ne_zero (offset hs) (fun e => hg (eq_neg_of_add_eq_zero_left e)))

end Branch

end Twist

end

end TruthMines.OddTrace

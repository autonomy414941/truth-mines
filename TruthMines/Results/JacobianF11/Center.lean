module

public import TruthMines.Results.JacobianF11.Balance
public import TruthMines.Results.JacobianF11.OddLadder


/-!
# Completing the square without denominators

Put S = 2YX + p and multiply the second component by (2Y)^6. The odd
coefficients of the resulting polynomial in S have a triangular differential
system. We prove the identities by explicit combinations of the original rows.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Numerator of the derivative of the term independent of the centered variable. -/
def axis (p t : K[X]) : K[X] :=
  4 * (X ^ 2 * derivative t) + (p ^ 2 - 2 * X * p * derivative p)

/-- Even coefficients after substituting `(S-p)/(2Y)` in the Jacobian and
multiplying by `(2Y)^7`. Here `X` in the coefficient ring denotes `Y`. -/
def even6 (a L : K) (p : K[X]) : K[X] :=
  C a * (X ^ 2 * (4 * C L - 7 * p))

def even4 (a b L M : K) (p : K[X]) : K[X] :=
  X ^ 2 * (8 * C b * X ^ 2 + (16 * C L * C M * C a * X -
    40 * C M * C a * X * p + (60 * C L * C a * p ^ 2 -
    20 * C L ^ 2 * C a * p - 35 * C a * p ^ 3)))

def even2 (a b L M : K) (p : K[X]) : K[X] :=
  (2 * X) ^ 5 * (C b * C M) -
  3 * p * (2 * X) ^ 4 * (C a * C M ^ 2 + C b * C L) +
  6 * p ^ 2 * (2 * X) ^ 3 * (2 * C a * C L * C M + C b * X) -
  10 * p ^ 3 * (2 * X) ^ 2 * (C a * (C L ^ 2 + 2 * C M * X)) +
  15 * p ^ 4 * (2 * X) * (2 * C a * C L * X) - 21 * p ^ 5 * (C a * X ^ 2)

def even0 (a b c L M h : K) (p : K[X]) : K[X] :=
  (2 * X) ^ 7 * C h - p * (2 * X) ^ 6 * C c +
  p ^ 2 * (2 * X) ^ 5 * (C b * C M) -
  p ^ 3 * (2 * X) ^ 4 * (C a * C M ^ 2 + C b * C L) +
  p ^ 4 * (2 * X) ^ 3 * (2 * C a * C L * C M + C b * X) -
  p ^ 5 * (2 * X) ^ 2 * (C a * (C L ^ 2 + 2 * C M * X)) +
  p ^ 6 * (2 * X) * (2 * C a * C L * X) - p ^ 7 * (C a * X ^ 2)


def odd5 (p : K[X]) (g : ℤ → K[X]) : K[X] := 2 * X * g 5 - 6 * p * g 6

def odd3 (p : K[X]) (g : ℤ → K[X]) : K[X] :=
  (2 * X) ^ 3 * g 3 - 4 * p * (2 * X) ^ 2 * g 4 +
  10 * p ^ 2 * (2 * X) * g 5 - 20 * p ^ 3 * g 6

def odd1 (p : K[X]) (g : ℤ → K[X]) : K[X] :=
  (2 * X) ^ 5 * g 1 - 2 * p * (2 * X) ^ 4 * g 2 + 3 * p ^ 2 * (2 * X) ^ 3 * g 3 -
  4 * p ^ 3 * (2 * X) ^ 2 * g 4 + 5 * p ^ 4 * (2 * X) * g 5 - 6 * p ^ 5 * g 6


variable {p t : K[X]} {g : ℤ → K[X]} {a b d e l u : K}

theorem Balance.high (h : Balance p t g a b d e l u) :
    diagonal 7 (odd5 p g) = even6 a l p := by
  simp only [diagonal, odd5, even6, derivative_sub, derivative_mul, derivative_X,
    derivative_ofNat, Nat.cast_ofNat]
  linear_combination 2 * X * h.r6 - 7 * p * h.r7

theorem Balance.middle (h : Balance p t g a b d e l u) :
    diagonal 9 (odd3 p g) = even4 a b l u p + 5 * (axis p t * odd5 p g) := by
  simp only [diagonal, odd5, odd3, even4, axis, derivative_add, derivative_sub,
    derivative_mul, derivative_X, derivative_ofNat, derivative_pow, Nat.reduceSub,
    Nat.cast_ofNat, map_ofNat]
  linear_combination (2 * X) ^ 3 * h.r4 - 5 * p * (2 * X) ^ 2 * h.r5 +
    15 * p ^ 2 * (2 * X) * h.r6 - 35 * p ^ 3 * h.r7

theorem Balance.low (h : Balance p t g a b d e l u) :
    diagonal 11 (odd1 p g) = even2 a b l u p + 3 * (axis p t * odd3 p g) := by
  simp only [diagonal, odd3, odd1, even2, axis, derivative_add, derivative_sub,
    derivative_mul, derivative_X, derivative_ofNat, derivative_pow, Nat.reduceSub,
    Nat.cast_ofNat, map_ofNat]
  linear_combination (2 * X) ^ 5 * h.r2 - 3 * p * (2 * X) ^ 4 * h.r3 +
    6 * p ^ 2 * (2 * X) ^ 3 * h.r4 - 10 * p ^ 3 * (2 * X) ^ 2 * h.r5 +
    15 * p ^ 4 * (2 * X) * h.r6 - 21 * p ^ 5 * h.r7

theorem Balance.constant (h : Balance p t g a b d e l u) :
    -(axis p t * odd1 p g) = even0 a b d l u e p := by
  unfold axis odd1 even0
  linear_combination (2 * X) ^ 7 * h.r0 - p * (2 * X) ^ 6 * h.r1 +
    p ^ 2 * (2 * X) ^ 5 * h.r2 - p ^ 3 * (2 * X) ^ 4 * h.r3 +
    p ^ 4 * (2 * X) ^ 3 * h.r4 - p ^ 5 * (2 * X) ^ 2 * h.r5 +
    p ^ 6 * (2 * X) * h.r6 - p ^ 7 * h.r7

theorem Balance.ladder (h : Balance p t g a b d e l u) :
    Ladder (axis p t) (even6 a l p) (even4 a b l u p) (even2 a b l u p)
      (even0 a b d l u e p) (odd5 p g) (odd3 p g) (odd1 p g) :=
  ⟨h.high, h.middle, h.low, h.constant⟩

end
end TruthMines.JacobianF11

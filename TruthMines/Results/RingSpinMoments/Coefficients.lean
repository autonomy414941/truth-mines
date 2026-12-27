module

public import TruthMines.Results.RingSpinMoments.AtInfinity
public import TruthMines.Results.RingSpinMoments.PrincipalPart
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The five coefficients of the polynomial identity for the regular and polar parts. -/
@[expose] public noncomputable section
open Polynomial
namespace TruthMines.Results.RingSpinMoments


def quart (a b c d e : ℂ) : ℂ[X] :=
  C a + C b*X^1 + C c*X^2 + C d*X^3 + C e*X^4

lemma quart_zero (a b c d e : ℂ) (h : quart a b c d e = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have hc (i : ℕ) := congrArg (fun q : ℂ[X] => q.coeff i) h
  simp only [quart, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_zero] at hc
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using hc 0
  · simpa using hc 1
  · simpa using hc 2
  · simpa using hc 3
  · simpa using hc 4

def rows (z l n a b c d e : ℂ) : Prop :=
    -a*l + 2*b - 4*d*z - e*(1+l^2-n^2) = 0 ∧
    -2*a*n + 2*a + b*l + 4*c + 2*d - e*(2*l*(1+n)) = 0 ∧
    3*l*(a+c) + 6*d*z = 0 ∧
    4*a*n + b*l + 2*c*n - 2*c + e*(2*l*n*(1+n)) = 0 ∧
    2*b*n - c*l - e*(n*(1-l^2-n^2)) = 0

namespace RingData

variable (r : RingData)

def scale : ℂ := -8/(1-(r.nu:ℂ))^2

lemma scaled : -4*r.P = C r.scale * r.diagonal := by
  unfold P scale
  rw [show (-8:ℂ) / (1-r.nu)^2 = -4 * (2 / (1-(r.nu:ℂ))^2) by ring,
    map_mul, map_neg, map_ofNat]
  ring

lemma equations {a b c d : ℂ}
    (h : radial r.G (quadratic a b c) + C d*r.poleImage = -4*r.P) :
    rows r.z r.l r.nu a b c d r.scale := by
  rw [r.scaled] at h
  unfold rows
  apply quart_zero
  rw [← sub_eq_zero] at h
  rw [← h]
  unfold radial quadratic G poleImage repeated diagonal quart
  dsimp only
  simp only [derivative_mul, derivative_X_sq, derivative_X, derivative_one, derivative_C,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one]
  ring

end RingData

end TruthMines.Results.RingSpinMoments

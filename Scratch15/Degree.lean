import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass

set_option autoImplicit false
noncomputable section
namespace Projection.Degree

variable {R : Type*} [CommRing R]

/-- The normalized average of Yun's ideal-counting series, with the factors
for the degrees 1 through d removed. Parameter a is the trace divided by p. -/
def N (q a y : R) : ℕ → R
  | 0 => 0
  | 1 => 1-q
  | n+2 => (1+q-a*y^(n+1))*N q a y (n+1) -
      q*(1-y^(n+1))*(1-y^n)*N q a y n

theorem wall (q a : R) (n : ℕ) :
    N q a 1 (n+1) = (1-q)*(1+q-a)^n := by
  induction n with
  | zero => simp [N]
  | succ n ih =>
    rw [N, ih]
    simp only [one_pow, mul_one, sub_self, mul_zero, zero_mul, sub_zero]
    ring

theorem cubic (q a y : R) :
    N q a y 3 = (1-q)*(1+q+q^2+(q-a*(1+q))*(y+y^2)+(a^2-q)*y^3) := by
  simp only [N,pow_zero,pow_one]
  ring

def lInv (q a v : R) := 1 - a*v + q*v^2

/-- The term of weight two that remains after extracting the extra Hasse--Weil factor. -/
theorem step (q a v w A B : R) :
    (1+q-a*w)*A-q*(1-w)*(1-v)*B - lInv q a w * A =
    q*(1-w)*((w+v)*A+(1-v)*(A-B)) := by
  unfold lInv
  ring

theorem primeGap (q a y : R) (n : ℕ) :
    N q a y (n+2) - lInv q a (y^(n+1)) * N q a y (n+1) =
    q*(1-y^(n+1))*((y^(n+1)+y^n)*N q a y (n+1)+
      (1-y^n)*(N q a y (n+1)-N q a y n)) := by
  rw [N, step]

theorem gapTerm (v y : R) :
    (1-v*y)*(v*y+v) = v + v*y - v^2*y - v^2*y^2 := by ring

end Projection.Degree

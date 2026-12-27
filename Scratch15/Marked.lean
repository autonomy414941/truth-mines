import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.RingTheory.Ideal.Operations

set_option autoImplicit false
noncomputable section
namespace Projection.Marked

variable {R : Type*} [CommRing R]
open Polynomial

def evalImage (J : Ideal R[X]) : Ideal R := J.map (evalRingHom 0)
def nextLayer (J : Ideal R[X]) (p : R) (b : ℕ) (f : R[X]) :=
  Ideal.span {f} ⊔ Ideal.span {C (p^b)} * J

/-- One run of b equal part sizes. The image ideal of evaluation records the
valuation of the constant term, clipped at the length of the run. -/
theorem step (J : Ideal R[X]) (p : R) (b : ℕ) (f : R[X]) :
    evalImage (nextLayer J p b f) =
       Ideal.span {f.eval 0} ⊔ Ideal.span {p^b} * evalImage J := by
  simp [nextLayer, evalImage, Ideal.map_span, Ideal.map_sup, Ideal.map_mul]

theorem liftConst (p h : R) (b : ℕ) (f g : R[X]) :
    ((X+C h)*f+C (p^b)*g).eval 0 = h*f.eval 0 + p^b*g.eval 0 := by simp

variable {K : Type*} [Field K]
def sumProd (x y : K) (k : ℕ) := ∏ i ∈ Finset.range k, (1-x*y^i)

theorem markedZero (y : K) (hy : y ≠ 0) {k d : ℕ} (hk : k < d) :
    sumProd (y^k)⁻¹ y d = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
  exact sub_eq_zero.mpr (inv_mul_cancel₀ (pow_ne_zero k hy)).symm

theorem firstStep (q y x : K) (h : 1-q*x ≠ 0) (hy : 1-y ≠ 0) :
    ((1-q)/((1-y)*(1-q*x))) - (1/(1-y)) =
    (-q)*(1-x)/((1-y)*(1-q*x)) := by field_simp; ring

theorem conductorStep (q w : K) (j : ℕ) :
    (q*w)^j * (q*w - q) =
    -q * (q*w)^j * (1-w) := by ring

theorem monoStep (q x y : K) (j d : ℕ) :
    let Q := q*x
    Q^(d*j)*y^((d*(d-1))*j) *
      (y^(d*j) * (Q*y^d)^j) =
      Q^((d+1)*j)*y^(((d+1)*d)*j) := by
  intro Q
  rw [mul_pow Q (y^d) j, ← pow_mul]
  have h : d*(d-1)*j+d*j+d*j = (d+1)*d*j := by
    cases d with
    | zero => simp
    | succ d => simp; ring
  rw [← h, Nat.add_mul d 1 j, one_mul, pow_add Q]
  simp only [pow_add]
  ring

end Projection.Marked

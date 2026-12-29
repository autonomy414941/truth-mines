import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of the directional equation and the exact trapping test. -/
namespace DirectionalTransport

/-- Hodge decomposition of the commutator on a derivative. -/
theorem hodge {A : Type*} [Ring A] (R H : A) :
    R*H-H*R = R*H*(1-R)-(1-R)*H*R := by noncomm_ring

/-- A symmetric coefficient and a skew test use only the commutator. -/
theorem skew {one two three : ℝ} (s : one = two) (k : three = -one) :
    one = (two-three)/2 := by linarith

/-- The full differential of the tested symbol at zero trace, zero
divergence and zero characteristic polynomial. -/
theorem symbol (p C X Y s t u v dp dC dX dY ds dt du dv : ℝ)
    (hp : p = 0) (hx : X = 0) (hy : Y = 0) (hs : s = 0) (ht : t = 0)
    (hu : u = 0) (hv : v = 0) :
    dp*(C-s*t)+p*(dC-ds*t-s*dt)-2*(dX*Y+X*dY)+ds*v+s*dv+dt*u+t*du =
    dp*C := by
  rw [hp,hx,hy,hs,ht,hu,hv]
  ring

/-- Covector normalization and the moment use the same quadratic weight. -/
theorem normalizeSection (r p a b : ℝ) : r^2*p*(a*b) = p*(r*a)*(r*b) := by ring

/-- Completing the square with Hessian lower bound 1/3. -/
theorem bottom (x y u v : ℝ) :
    -(3/2)*(u^2+v^2) ≤ x*u + y*v + (x^2+y^2)/6 := by
  nlinarith [sq_nonneg (x+3*u),sq_nonneg (y+3*v)]

/-- Two separated oscillators have a zero total energy if the sum of
the minima is nonpositive and that of the smaller endpoints nonnegative. -/
theorem energies {l h a b : ℝ} (x : l ≤ h) (y : a ≤ b)
    (low : l + a ≤ 0) (high : 0 ≤ h+b) :
    ∃ e : ℝ, l ≤ e ∧ e ≤ h ∧ a ≤ -e ∧ -e ≤ b := by
  rcases le_total l (-b) with z | z
  · exact ⟨-b,z,by linarith,by linarith,by linarith⟩
  · exact ⟨l,le_refl _,x,by linarith,by linarith⟩

/-- A lower virial inequality bounds energy above the minimum by
kinetic energy, including the zero kinetic case. -/
theorem virial {a V K D : ℝ} (h : a*V ≤ 2*K) (s : K+V = D) :
    a*D ≤ (a+2)*K := by
  rw [← s]
  linarith

/-- Every entry of the square of the angular period limit vanishes. -/
theorem nilpotent {ι : Type*} [Fintype ι] (v p : ι → ℝ) (i j : ι)
    (null : ∑ k, p k*v k = 0) :
    ∑ k, (v i*p k)*(v k*p j) = 0 := by
  calc
    _ = ∑ k, v i*(p k*v k)*p j := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = v i*(∑ k, p k*v k)*p j := by
      rw [Finset.mul_sum, Finset.sum_mul]
    _ = 0 := by rw [null,mul_zero,zero_mul]

end DirectionalTransport

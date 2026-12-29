import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Some algebra for propagation of angular independence in the orthogonal
ansatz. Only these steps, not the geometric argument, are formalized. -/
namespace BlockConstraints

def vol (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

/-- Invert the three contractions on the plane annihilated by the
angular covector. The three coordinates include the doubled mixed slot. -/
theorem recover (a b c d e f g h i x y z : ℝ) :
    let t := a*x+b*y+c*z
    let u := d*x+e*y+f*z
    let v := g*x+h*y+i*z
    let w := vol a b c d e f g h i
    w*x = (e*i-f*h)*t+(c*h-b*i)*u+(b*f-c*e)*v ∧
    w*y = (f*g-d*i)*t+(a*i-c*g)*u+(c*d-a*f)*v ∧
    w*z = (d*h-e*g)*t+(b*g-a*h)*u+(a*e-b*d)*v := by
  dsimp [vol]
  constructor
  · ring
  constructor <;> ring

/-- A common projective root annihilates the Bezout matrix. -/
theorem common (a b c d e f g h s t : ℝ)
    (p : a*s^3+b*s^2*t+c*s*t^2+d*t^3 = 0)
    (q : e*s^3+f*s^2*t+g*s*t^2+h*t^3 = 0) :
    let A := a*f-b*e
    let B := a*g-c*e
    let C := a*h-d*e
    let D := C+b*g-c*f
    let E := b*h-d*f
    let F := c*h-d*g
    (A*s^2+B*s*t+C*t^2 = 0 ∧ B*s^2+D*s*t+E*t^2 = 0 ∧
     C*s^2+E*s*t+F*t^2 = 0) := by
  dsimp
  by_cases h0 : t = 0
  · subst t
    by_cases h1 : s = 0
    · subst s
      simp
    · simp [h1] at p q
      simp [p, q]
  have r₀ : (a*f-b*e)*s^2+(a*g-c*e)*s*t+(a*h-d*e)*t^2 = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination a*q-e*p
  have r₁ : (a*g-c*e)*s^2+(a*h-d*e+b*g-c*f)*s*t+(b*h-d*f)*t^2 = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination b*q-f*p+s*r₀
  have r₂ : (a*h-d*e)*s^2+(b*h-d*f)*s*t+(c*h-d*g)*t^2 = 0 := by
    apply mul_left_cancel₀ h0
    linear_combination c*q-g*p+s*r₁
  exact ⟨r₀,r₁,r₂⟩

/-- Polynomial numerator from the regular components. The columns in
the first two slots have the common extra factor (x-y)^2. -/
theorem cancel (r t u v tx ux vx ty uy vy : ℝ) :
    vol (r^2*t) (r^2*u) v (2*r*t+r^2*tx) (2*r*u+r^2*ux) vx
      (-2*r*t+r^2*ty) (-2*r*u+r^2*uy) vy =
    r^3*(r*((t*ux-tx*u)*vy-(t*uy-ty*u)*vx+v*(tx*uy-ty*ux))+
      2*v*((t*ux-tx*u)+(t*uy-ty*u))) := by
  unfold vol
  ring

/-- The weight grows too fast at a one-sided maximum. Here d is
the absolute determinant, E the error allowance and M the active size. -/
theorem barrier {d E M A H c v : ℝ} (hm : 0 < M)
    (ha : 0 ≤ A) (large : 2*A < H*c) (he : E ≤ M)
    (active : H*c*M ≤ d*v) (bound : d*v ≤ A*(M+E)) : False := by
  have h := mul_lt_mul_of_pos_right large hm
  have hz := mul_le_mul_of_nonneg_left he ha
  linarith only [h, hz, active, bound]

end BlockConstraints

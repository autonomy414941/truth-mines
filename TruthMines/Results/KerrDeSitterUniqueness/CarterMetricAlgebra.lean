module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Exact Carter-square completion of the Boyer–Lindquist cyclic metric -/

public section
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

theorem carter_square_completion {R D a b X ξ σ A N:ℝ}
    (hs:σ=X-a^2*b)(hA:A=X^2*D-a^2*b*R)(hN:N=a*(X*D-R))
    (hσ:σ≠0)(hA0:A≠0)(hξ:ξ≠0):
    -(R*D*σ/(ξ^2*A))+(b*A/(ξ^2*σ))*(N/A)^2=(-R+a^2*b*D)/(ξ^2*σ) ∧
    -(b*A/(ξ^2*σ))*(N/A)=(a*b*R-a*b*X*D)/(ξ^2*σ) ∧
    b*A/(ξ^2*σ)=(-R*a^2*b^2+b*D*X^2)/(ξ^2*σ):=by
  refine ⟨?_,?_,?_⟩
  · field_simp [hσ,hA0,hξ]
    rw [hs,hA,hN]
    ring
  · field_simp [hσ,hA0,hξ]
    rw [hN]
    ring
  · field_simp [hσ,hξ]
    rw [hA]
    ring

/-- Pullback of a cyclic homogeneous square by a positive time
rescaling and a constant corotating shift. -/
theorem carter_cyclic_pullback {R P u v A B C D m00 m01 m11 s β ξ σ:ℝ}
    (hξ:ξ≠0)(hσ:σ≠0)
    (e00:m00=(-R*A^2+P*C^2)/(ξ^2*σ))
    (e01:m01=(-R*A*B+P*C*D)/(ξ^2*σ))
    (e11:m11=(-R*B^2+P*D^2)/(ξ^2*σ))
    (eA:u=A*s-B*β)(eB:v=C*s-D*β):
    s^2*m00-2*s*β*m01+β^2*m11=(-R*u^2+P*v^2)/(ξ^2*σ) ∧
    s*m01-β*m11=(-R*u*B+P*v*D)/(ξ^2*σ):=by
  rw [e00,e01,e11,eA,eB]
  constructor <;> field_simp [hξ,hσ] <;> ring

end TruthMines.Results.KerrDeSitterUniqueness.TypeD

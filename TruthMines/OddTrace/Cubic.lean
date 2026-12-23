module

public import TruthMines.OddTrace.Infinity

/-!
# Cutting out a five-point fiber by a cubic section

The section y-u(x+2σ)(x²-σx-1) misses both points at
infinity when u² differs from one. Its norm has one fixed linear
factor and a moving factor of degree five.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch
open scoped Matrix

variable {k : Type*} [Field k] {g σ u : k}

def cubic (σ u : k) : k[X] :=
  C u * ((X+C (2*σ))*(X^2-C σ*X-1))

theorem cubic_eval (t : k) : (cubic σ u).eval t = u*factor σ t := by
  simp [cubic,factor]

theorem cubic_pole (g σ : k) (hu : u^2 ≠ 1) :
    FullPole 3 (line g σ (cubic σ u)) := by
  let U := MvPolynomial.X (R := k) (0 : Fin 2)
  let V := MvPolynomial.X (R := k) (1 : Fin 2)
  let A : MvPolynomial (Fin 2) k := MvPolynomial.C σ
  refine ⟨V - MvPolynomial.C u * ((1+2*A*U)*(1-A*U-U^2)),?_,?_⟩
  · intro L _ i hx
    simp [chart,U,V,A,line,cubic,map_ofNat]
    field_simp
  · intro j hj
    simpa [U,V,A] using sub_ne_zero.mpr (show j ≠ u by
      rintro rfl
      exact hu hj)

theorem cubic_factor [CharZero k] (hs : σ^2 = 1) :
    (X+C (2*σ))*(X^2-C σ*X-1)^2 = phi (0 : k)+C (2*σ) := by
  have he : (C σ)^2 = 1 := by rw [← map_pow,hs,map_one]
  simp only [phi,map_zero,map_mul,map_ofNat]
  grind

theorem norm_factor [CharZero k] (hs : σ^2 = 1) (p : Surface g σ) :
    branch g σ - (cubic σ (plane p))^2 =
    C (1-plane p^2)*((X-C (-(2*σ)))*phi (-dickson p.x)) := by
  have hp := congrArg (C : k →+* k[X]) (plane_eqn hs p)
  have hc := cubic_factor hs
  have hz : phi g = phi (0:k)+C g := by simp [phi]
  have ht : phi (-dickson p.x) = phi (0:k)-C (dickson p.x) := by simp [phi,sub_eq_add_neg]
  rw [cubic,mul_pow,mul_pow,branch,hz,ht,map_neg,map_sub,map_one,map_pow,sub_neg_eq_add]
  rw [map_mul,map_pow,map_add,map_add] at hp
  linear_combination -(C (plane p))^2*(X+C (2*σ))*hc - (X+C (2*σ))*hp

end Divisors

end Twist

end

end TruthMines.OddTrace

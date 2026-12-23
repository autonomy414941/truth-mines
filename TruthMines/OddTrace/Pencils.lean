module

public import TruthMines.OddTrace.Principal
public import TruthMines.OddTrace.ZeroProduct

/-!
# The two return terms on degree-zero cycles

Each pencil takes a difference of two points to the divisor of an
explicit rational function. For the five-point pencil the common
fixed ideal and the pole orders at both infinities cancel.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Cover
open scoped Matrix

variable {k : Type*} [Field k] {g σ ζ : k}

theorem base_ne (g σ x : k) : base g σ (X-C x) ≠ 0 := by
  intro e
  have he := congrArg QuadraticAlgebra.re e
  exact X_sub_C_ne_zero x he

theorem line_ne (g σ : k) (q : k[X]) : line g σ q ≠ 0 := by
  intro e
  have he := congrArg QuadraticAlgebra.im e
  simp [line,ordinate,base] at he

variable [CharZero k]

theorem hyper_pair (p q : Surface g σ) : Principal (hyper g σ (pt p - pt q)) := by
  refine ⟨Fin 2,Fin 2,inferInstance,inferInstance,![p,p.reverse],![q,q.reverse],?_,
    base g σ (X-C p.x),base g σ (X-C q.x),1,base_ne _ _ _,base_ne _ _ _,
    simple_pole _ _ _,simple_pole _ _ _,?_⟩
  · simp [Fin.sum_univ_succ,hyper]
    abel
  · simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
    change ideal p * ideal p.reverse * _ = ideal q * ideal q.reverse * _
    rw [hyper_product,hyper_product,mul_comm]

variable [IsAlgClosed k] (h : IsPrimitiveRoot ζ 5) (hs : σ^2 = 1)

theorem pentagon_pair (hg : g ≠ 2*σ) (p q : Surface g σ) :
    Principal (pentagon h g hs (pt p - pt q)) := by
  obtain ⟨a,rfl⟩ := project_surjective hs p
  obtain ⟨b,rfl⟩ := project_surjective hs q
  refine ⟨Fin 5,Fin 5,inferInstance,inferInstance,vertex h hs a,vertex h hs b,
    by rw [map_sub,full_fiber,full_fiber],line g σ (cubic σ (plane (project hs a))),
    line g σ (cubic σ (plane (project hs b))),3,line_ne _ _ _,line_ne _ _ _,
    cubic_pole _ _ (plane_ne hs hg _),cubic_pole _ _ (plane_ne hs hg _),?_⟩
  rw [← pentagon_product h hs hg,← pentagon_product h hs hg]
  generalize (∏ i, ideal (vertex h hs a i)) = A
  generalize (∏ i, ideal (vertex h hs b i)) = B
  rw [mul_left_comm A,mul_left_comm B,mul_comm A B]

end Divisors

end Twist

end

end TruthMines.OddTrace

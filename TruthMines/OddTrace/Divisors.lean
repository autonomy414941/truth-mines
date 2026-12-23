module

public import TruthMines.OddTrace.AtRoot
public import TruthMines.OddTrace.Branch
public import TruthMines.OddTrace.Planes
public import Mathlib.RingTheory.Ideal.Operations

/-!
# The affine coordinate ring of the complete finite chart

We work on the entire affine curve of a fiber when recording zeros
of regular functions. Points on the smaller open determine ideals
in this ring, so equality of products controls the boundary of the
open as well.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Divisors

open Polynomial Branch

variable {k : Type*} [Field k] {g σ : k}

abbrev Coord (g σ : k) := QuadraticAlgebra k[X] (branch g σ) 0

def base (g σ : k) : k[X] →+* Coord g σ := algebraMap k[X] _

def ordinate (g σ : k) : Coord g σ := ⟨0,1⟩

def eval (p : Surface g σ) : Coord g σ →+* k :=
  Graph.extend (Polynomial.evalRingHom p.x)
    (a := branch g σ) (u := p.y) (by
      change p.y^2 = (branch g σ).eval p.x
      simp [branch,phi,dickson,p.eqn])

def ideal (p : Surface g σ) : Ideal (Coord g σ) := RingHom.ker (eval p)

def principal (f : Coord g σ) : Ideal (Coord g σ) := Ideal.span {f}

theorem eval_formula (p : Surface g σ) (f : Coord g σ) :
    eval p f = f.re.eval p.x + f.im.eval p.x*p.y :=
  Graph.extend_apply _ _

theorem eval_base (p : Surface g σ) (P : k[X]) :
    eval p (base g σ P) = P.eval p.x := by
  simp [eval_formula,base]

theorem eval_ordinate (p : Surface g σ) : eval p (ordinate g σ) = p.y := by
  simp [eval_formula,ordinate]

theorem eval_surj (p : Surface g σ) : Function.Surjective (eval p) :=
  fun x => ⟨base g σ (C x),by rw [eval_base,eval_C]⟩

theorem ideal_maximal (p : Surface g σ) : (ideal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (eval_surj p)

theorem distinguishes (p q : Surface g σ) (h : ideal p = ideal q) : p = q := by
  have he (z) : eval p z = eval q z := by
    have hz : z-base g σ (C (eval p z)) ∈ ideal p := by
      change eval p _ = 0
      rw [map_sub,eval_base,eval_C,sub_self]
    rw [h] at hz
    change eval q _ = 0 at hz
    rw [map_sub,eval_base,eval_C,sub_eq_zero] at hz
    exact hz.symm
  exact Surface.ext (by simpa only [eval_base,eval_X] using he (base g σ X))
    (by simpa only [eval_ordinate] using he (ordinate g σ))

theorem coprime {p q : Surface g σ} (h : p ≠ q) :
    IsCoprime (ideal p) (ideal q) := by
  have := ideal_maximal p
  have := ideal_maximal q
  exact Ideal.isCoprime_of_isMaximal (fun e => h (distinguishes p q e))

theorem domain [CharZero k] (hs : σ^2 = 1) (hg : g ≠ 2*σ) : IsDomain (Coord g σ) := by
  let f := algebraMap k[X] (RatFunc k)
  have hf : Function.Injective f := IsFractionRing.injective k[X] _
  have h : Fact (∀ r, r ^ 2 ≠ f (branch g σ) + f 0 * r) :=
    ⟨fun r he => branch_nonsquare hs hg ⟨r,by simpa [sq] using he.symm⟩⟩
  let i := QuadraticAlgebra.mapRingHom f (branch g σ) 0
  have hi := QuadraticAlgebra.mapRingHom_injective f (branch g σ) 0 hf
  have : NoZeroDivisors (Coord g σ) := ⟨by
    intro p q e
    have ep := congrArg i e
    rwa [map_mul i,map_zero i,mul_eq_zero,map_eq_zero_iff _ hi,map_eq_zero_iff _ hi] at ep⟩
  exact NoZeroDivisors.to_isDomain _

end Divisors

end Twist

end

end TruthMines.OddTrace

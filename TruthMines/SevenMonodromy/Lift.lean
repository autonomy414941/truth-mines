module

public import TruthMines.SevenMonodromy.Forms

/-!
# Lifting the five cone generators to the K3 lattice

The fifth generator is at infinity. The four other local actions are
products of ordinary root reflections of the marked K3 lattice, extended
by the identity on its fixed hyperbolic summand. The definition records
the full relation on the ambient lattice, not only on the rank-six part.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


/-- The action induced on the integral rank-six system by a local isometry. -/
structure LiftAt (b : Rect 20 6) (x : Sq 6) (a : Sq 20) : Prop where
  order : a * a = 1
  preserves : aᵀ * k3 * a = k3
  agrees : a * b = b * x

/-- At a finite cone point the lift belongs to the Weyl group. -/
structure FiniteLift (b : Rect 20 6) (x : Sq 6) (a : Sq 20) : Prop extends LiftAt b x a where
  weyl : Weyl k3 a
  roots : ∃ (k : ℕ) (R : Rect 20 k), OrthogonalRoots k3 a R

theorem finiteLift_of_roots {b : Rect 20 6} {x : Sq 6} {a : Sq 20}
    {k : ℕ} {R : Rect 20 k} (hr : OrthogonalRoots k3 a R)
    (e : a * b = b * x) : FiniteLift b x a :=
  ⟨⟨hr.involution, hr.isometry k3_symm, e⟩, hr.weyl, k, R, hr⟩

/-- A common integral lift of the five local operators for the Gram matrix q.
The marking need not have saturated image. -/
def AdmitsLift (q : Sq 6) : Prop :=
  ∃ (b : Rect 20 6) (a₀ a₁ a₂ a₃ a₄ : Sq 20),
    Function.Injective b.mulVec ∧ bᵀ * k3 * b = q ∧
    LiftAt b local0 a₀ ∧ FiniteLift b local1 a₁ ∧ FiniteLift b local2 a₂ ∧
    FiniteLift b local3 a₃ ∧ FiniteLift b local4 a₄ ∧
    a₁ * a₂ * a₃ * a₄ * a₀ = 1

theorem marking_injective {b : Rect 20 6} {q t : Sq 6} {d : ℤ}
    (hg : bᵀ * k3 * b = q) (ht : t * q = d • (1 : Sq 6)) (hd : d ≠ 0) :
    Function.Injective b.mulVec := by
  intro x y h
  have he := congrArg (fun z => t *ᵥ (bᵀ * k3) *ᵥ z) h
  change t *ᵥ (bᵀ * k3) *ᵥ b *ᵥ x = t *ᵥ (bᵀ * k3) *ᵥ b *ᵥ y at he
  simp only [Matrix.mulVec_mulVec, hg, ht, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  funext i
  exact mul_left_cancel₀ hd (congrFun he i)

end TruthMines.SevenMonodromy

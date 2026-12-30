module

public import TruthMines.Results.JacobianIntermediate.Weight
public import TruthMines.Results.JacobianIntermediate.Fraction

/-!
# Extending weights to rational functions
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}
variable {x y t u v : Plane K}

/-- Total degree on the original plane. -/
def totalWeight : WeightFn (MvPolynomial (Fin 2) K) where
  val F := F.totalDegree
  mul := by
    intro F G hf hg
    have h := total_sharp (mul_ne_zero hf hg)
    rw [map_mul] at h
    exact sharp_unique h ((total_sharp hf).mul (total_sharp hg))
  add := by
    intro F G _ _ _
    have := MvPolynomial.totalDegree_add F G
    omega

def Route.weight (L : Route P Q) : WeightFn (MvPolynomial (Fin 2) K) where
  val := L.wt
  mul := L.wt_mul
  add := by
    intro F G hf hg hh
    apply vWeight_le_of_bound (L.sharp hh).ne
    rw [map_add]
    exact ((L.sharp hf).lim.weaken (le_max_left _ _)).add
      ((L.sharp hg).lim.weaken (le_max_right _ _))

namespace WeightFn

variable (W : WeightFn (MvPolynomial (Fin 2) K))

theorem represents (x : Plane K) :
    ∃ a : ℤ, ∀ F G : MvPolynomial (Fin 2) K, F≠0 → G≠0 → x=inc F/inc G → a=W.val F-W.val G := by
  by_cases hx : x=0
  · refine ⟨0,fun F G hf hg e => ?_⟩
    exact (div_ne_zero (inc_ne hf) (inc_ne hg) (e.symm.trans hx)).elim
  obtain ⟨F,G,hf,hg,_,he⟩ := fraction hx
  refine ⟨W.val F-W.val G,?_⟩
  intro X Y hh hy hy'
  have e := (div_eq_div_iff (inc_ne hg) (inc_ne hy)).mp (he.symm.trans hy')
  have hxy : F*Y=X*G := inc_inj (by rw [map_mul,map_mul,e])
  have h := congrArg W.val hxy
  rw [W.mul hf hy,W.mul hh hg] at h
  omega

def rat (x : Plane K) := (W.represents x).choose

theorem rat_eq (hf : F≠0) (hg : G≠0) (he : x=inc F/inc G) :
    W.rat x=W.val F-W.val G := (W.represents x).choose_spec F G hf hg he

end WeightFn

end
end TruthMines.JacobianIntermediate

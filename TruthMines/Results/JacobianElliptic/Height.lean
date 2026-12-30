module

public import TruthMines.Results.JacobianElliptic.Find

/-!
# The deficit in the contact weight of the multiplier
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}
variable {m n g : ℕ} {a b x y t : Plane K}

namespace Contact

variable (D : Contact P Q)

/-- The contact gives a strict bound because some base coefficient varies. -/
def height (T : MvPolynomial (Fin 2) K) : ℤ := -D.wt Q-D.wt T

/-- At a root z, the terminal deficit increases by the order of the multiplier times d. -/
def index (T : MvPolynomial (Fin 2) K) (z : K) : ℤ :=
  D.height T+D.wt P*((D.init T).rootMultiplicity z:ℤ)

theorem growth : Estimate P D.W (-D.wt Q) := by
  have h := D.estimate D.pn
  rw [D.level,show D.wt P-(D.wt P+D.wt Q)= -D.wt Q by omega] at h
  exact h

theorem coefficients [CharZero K] (f : Flow P a b x y (inc T)) :
    AtMost D.W (4*D.height T) a ∧ AtMost D.W (6*D.height T) b := by
  have h := f.coefficients D.growth
  rw [D.inc_wt ((map_ne_zero_iff _ inc_inj).mp f.tn)] at h
  exact h

theorem abscissa [CharZero K] (f : Flow P a b x y (inc T)) :
    D.W.val x≤2*D.height T := by
  have h := (f.estimates D.growth).1
  rw [D.inc_wt ((map_ne_zero_iff _ inc_inj).mp f.tn)] at h
  exact h

theorem height_pos [CharZero K] [IsAlgClosed K]
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T)) : 0<D.height T := by
  obtain ⟨ha,hb⟩ := D.coefficients f.toFlow
  obtain ⟨L⟩ := has_lens D.keller
  have positive (U : Polynomial K) (hu : 0<U.natDegree) :
      baseAt P U≠0 ∧ 0<D.W.val (baseAt P U) := by
    have hn : U≠0 := fun e => hu.ne' (by rw [e,Polynomial.natDegree_zero])
    refine ⟨baseAt_ne L hn,?_⟩
    change 0<D.W.val (inc (Polynomial.aeval P U))
    rw [D.inc_wt (L.base_ne hn),(D.base_top D.pn D.first hn).1]
    exact mul_pos (by exact_mod_cast hu) D.first
  rcases f.varying with h|h
  · have hh := positive _ h
    have := hh.2.trans_le (ha hh.1)
    omega
  have hh := positive _ h
  have := hh.2.trans_le (hb hh.1)
  omega

end Contact

end
end TruthMines.JacobianElliptic

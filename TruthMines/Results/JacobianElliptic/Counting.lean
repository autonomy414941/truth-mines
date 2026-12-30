module

public import TruthMines.Results.JacobianElliptic.Zeros

/-!
# Counting finite zeros against the degree at infinity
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
variable {D : Contact P Q} {L : Pole P Q}

open Polynomial
open Classical

theorem count_orders [IsAlgClosed K] {I J U : Polynomial K} {e : ℕ}
    (hi : I≠0) (hj : J≠0) (hu : U≠0)
    (h : ∀ z : K, J.rootMultiplicity z+U.rootMultiplicity z≤
      I.rootMultiplicity z+(if z=0 then e else 0)) :
    J.natDegree+U.natDegree≤I.natDegree+e := by
  classical
  by_contra! hd
  have hn : (I*Polynomial.X^e).natDegree<(J*U).natDegree := by
    rw [natDegree_mul hi (pow_ne_zero _ X_ne_zero),natDegree_X_pow,natDegree_mul hj hu]
    exact hd
  obtain ⟨z,hz⟩ := missing_order hn
  rw [rootMultiplicity_mul (mul_ne_zero hi (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_mul (mul_ne_zero hj hu),mult_power X_ne_zero] at hz
  apply hz.not_ge
  have hh := h z
  by_cases he : z=0
  · rw [ite_eq_left he] at hh
    rw [he] at hh ⊢
    have hx : (Polynomial.X:Polynomial K).rootMultiplicity 0=1 := by
      rw [rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,comp_X]
      simp
    rw [hx,mul_one]
    exact hh
  rw [ite_eq_right he] at hh
  rw [rootMultiplicity_eq_zero (show ¬(Polynomial.X:Polynomial K).IsRoot z by
    rw [IsRoot.def,eval_X];exact he),mul_zero]
  exact hh

theorem Leg.count [CharZero K] [IsAlgClosed K] (p : Leg D 0 L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x)
    (ht : 0<(D.init T).rootMultiplicity 0)
    (hf : F≠0) (hg : G≠0) (vg : Vertical P G) (he : x=inc F/inc G) :
    (D.init G).natDegree+(D.init P).natDegree≤
      (D.init F).natDegree+(1+2*(D.init T).rootMultiplicity 0) := by
  classical
  apply count_orders (D.init_ne hf) (D.init_ne hg) (D.init_ne D.pn)
  intro z
  by_cases hz : z=0
  · subst z
    rw [ite_eq_left rfl,D.simple D.origin]
    have := (p.centered f hp hf hg vg he).2
    omega
  rw [ite_eq_right hz,add_zero]
  by_cases h : (D.init P).IsRoot z
  · rw [D.simple h]
    exact p.zeros f hp ht hf hg vg he h hz
  rw [D.supported vg h,rootMultiplicity_eq_zero h,zero_add]
  exact Nat.zero_le _

end
end TruthMines.JacobianElliptic

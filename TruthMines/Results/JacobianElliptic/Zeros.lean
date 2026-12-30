module

public import TruthMines.Results.JacobianElliptic.Centered

/-!
# Zeros on all the other roots of the contact polynomial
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

variable [CharZero K] [IsAlgClosed K]

theorem Contact.supported (D : Contact P Q) (vg : Vertical P G)
    (hz : ¬(D.init P).IsRoot z) : (D.init G).rootMultiplicity z=0 := by
  obtain ⟨A,ha,hg⟩ := vg
  obtain ⟨L⟩ := has_lens D.keller
  obtain ⟨H,hH⟩ := D.init_dvd hg (L.base_ne ha)
  obtain ⟨c,hc,hi⟩ := (D.base_top D.pn D.first ha).2
  apply Polynomial.rootMultiplicity_eq_zero
  intro h
  have e := congrArg (Polynomial.eval z) (hH.symm.trans hi)
  rw [Polynomial.eval_mul,Polynomial.IsRoot.def.mp h,zero_mul,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow] at e
  exact (mul_ne_zero hc (pow_ne_zero _ (show (D.init P).eval z≠0 from hz))) e.symm

theorem Leg.zeros (p : Leg D 0 L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x)
    (ht : 0<(D.init T).rootMultiplicity 0)
    (hf : F≠0) (hg : G≠0) (vg : Vertical P G) (he : x=inc F/inc G)
    (hz : (D.init P).IsRoot z) (hn : z≠0) :
    (D.init G).rootMultiplicity z<(D.init F).rootMultiplicity z := by
  obtain ⟨R,q⟩ := D.follow hz
  have hw := p.distinct q f hp ht hn
  have hl : R.wt F-R.wt G≤0 := (R.weight.rat_eq hf hg he).symm.trans_le hw
  have hh : 0<D.wt F-D.wt G :=
    (D.weight.rat_eq hf hg he).symm.trans_gt
      ((p.centered f hp hf hg vg he).1.trans_gt (mul_pos (by decide) (D.height_pos f)))
  rw [q.exact_weight vg] at hl
  apply Int.ofNat_lt.mp
  apply lt_of_mul_lt_mul_left _ D.first.le
  linarith only [hl,hh,(q.bounds hf).1]

end
end TruthMines.JacobianElliptic

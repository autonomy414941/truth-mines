module

public import TruthMines.Results.JacobianElliptic.Edge
public import TruthMines.Results.JacobianElliptic.Marked

/-!
# Contact weight and finite order of an abscissa centered at a pole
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

namespace Leg

variable [CharZero K] [IsAlgClosed K]

theorem centered (p : Leg D z L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x)
    (hf : F≠0) (hg : G≠0) (vg : Vertical P G) (he : x=inc F/inc G) :
    D.W.val x=2*D.height T ∧
      ((D.init F).rootMultiplicity z:ℤ)-(D.init G).rootMultiplicity z=
      -2*((D.init T).rootMultiplicity z:ℤ) := by
  obtain ⟨hx,h₂⟩ := p.infinity f hp
  have h₁ : L.wt F-L.wt G=2*D.index T z :=
    (L.weight.rat_eq hf hg he).symm.trans hx.first
  rw [he,(terminal_refines D.keller L).div_value (inc_ne hf) (inc_ne hg),
    terminal_degree_inc D.keller L hf,terminal_degree_inc D.keller L hg] at h₂
  have h₃ : D.W.val x=D.wt F-D.wt G := D.weight.rat_eq hf hg he
  have h₄ := D.abscissa f.toFlow
  have hm : L.wt F-L.wt G+
      D.wt P*(((L.lens.initial F).natDegree:ℤ)-(L.lens.initial G).natDegree)=2*D.height T := by
    rw [h₁,h₂,Contact.index]
    ring
  obtain ⟨h₅,h₆⟩ := p.equality hf vg (by omega)
  rw [h₆,p.degree vg] at h₂
  exact ⟨by omega,h₂⟩

theorem distinct (p : Leg D 0 L) {R : Pole P Q} (p' : Leg D z R)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x)
    (ht : 0<(D.init T).rootMultiplicity 0) (hz : z≠0) :
    (liftWeight R.weight).val x≤0 := by
  by_contra! hh
  have hL : OnFiber P (liftWeight L.weight) := pole_fiber L
  have hR : OnFiber P (liftWeight R.weight) := pole_fiber R
  have hq : (liftWeight L.weight).val (inc Q)=D.wt Q := (lift_inc _ D.qn).trans p.weight
  have hq' : (liftWeight R.weight).val (inc Q)=D.wt Q := (lift_inc _ D.qn).trans p'.weight
  have hx := f.same hL hR (p.infinity f hp).1 (p'.infinity f hh).1
    (inc_ne D.qn) (hq.trans_gt D.second) (hq.trans hq'.symm)
  rw [Contact.index,Contact.index,D.unique_mark f ht p'.root hz,Nat.cast_zero,mul_zero] at hx
  have := mul_pos D.first (Int.ofNat_lt.mpr ht)
  omega

end Leg

end
end TruthMines.JacobianElliptic

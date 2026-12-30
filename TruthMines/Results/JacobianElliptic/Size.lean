module

public import TruthMines.Results.JacobianElliptic.Counting
public import TruthMines.Results.JacobianElliptic.Opposite

/-!
# The contact inequality for the transverse degree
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

theorem relative_bound (p : Leg D 0 L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x)
    (hf : F≠0) (hg : G≠0) (vg : Vertical P G) (he : x=inc F/inc G) :
    D.wt P*(((D.init F).natDegree:ℤ)-(D.init G).natDegree)≤
      2*D.height T*(D.init P).natDegree := by
  obtain ⟨hw,hs⟩ := p.centered f hp hf hg vg he
  have h₀ : D.relative (Place.finite 0) x=2*D.index T 0 := by
    rw [D.relative_div _ hf hg he,hw]
    change D.wt P*(-((D.init F).rootMultiplicity 0:ℤ) - -((D.init G).rootMultiplicity 0:ℤ))-
      (-((D.init P).rootMultiplicity 0:ℤ))*(2*D.height T)=_
    rw [D.simple D.origin,Nat.cast_one,Contact.index]
    linear_combination -D.wt P*hs
  have hi := D.opposite f hw (h₀.trans_gt (mul_pos (by decide) (p.infinity f hp).1.pos))
  rw [D.relative_div _ hf hg he,hw] at hi
  change D.wt P*(((D.init F).natDegree:ℤ)-(D.init G).natDegree)-
    ((D.init P).natDegree:ℤ)*(2*D.height T)≤0 at hi
  rw [mul_comm (2*D.height T)]
  exact sub_nonpos.mp hi

end Leg

theorem Contact.size [CharZero K] [IsAlgClosed K] (D : Contact P Q)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (ht : 0<(D.init T).rootMultiplicity 0) :
    (D.wt P-2*D.height T)*(((D.init P).natDegree:ℤ)-1)≤2*D.index T 0 := by
  obtain ⟨L,p⟩ := D.follow D.origin
  obtain ⟨U,V,h,hp⟩ := center D.keller f L
  obtain ⟨F,G,hf,hg,hr,he⟩ := fraction h.xn
  have vg := h.denominator L hp hf hg hr he
  have h₁ := p.relative_bound h hp hf hg vg he
  have h₂ := p.count h hp ht hf hg vg he
  have h₃ : ((D.init P).natDegree:ℤ)-1-2*(D.init T).rootMultiplicity 0≤
      ((D.init F).natDegree:ℤ)-(D.init G).natDegree := by omega
  unfold Contact.index
  linarith only [h₁,mul_le_mul_of_nonneg_left h₃ D.first.le]

end
end TruthMines.JacobianElliptic

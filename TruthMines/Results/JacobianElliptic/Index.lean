module

public import TruthMines.Results.JacobianElliptic.Height
public import TruthMines.Results.JacobianElliptic.Transport
public import TruthMines.Results.JacobianElliptic.Slope

/-!
# The terminal index divides every valuation on the plane field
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

theorem deficit (p : Leg D z L) (hv : Vertical P T) :
    -L.wt Q-L.wt T=D.index T z := by
  rw [p.weight,p.exact_weight hv,Contact.index,Contact.height]
  ring

theorem infinity (p : Leg D z L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hp : 0<(liftWeight L.weight).val x) :
    AtInfinity (liftWeight L.weight) x y (D.index T z) ∧
      terminalDegree D.keller L x= -2*((D.init T).rootMultiplicity z:ℤ) := by
  have h := pole_values D.keller L f hp
  rw [p.deficit (f.vertical D.keller),p.degree (f.vertical D.keller)] at h
  exact h

theorem divides (p : Leg D z L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hf : F≠0) : D.index T z ∣ L.wt F := by
  obtain ⟨X,Y,hg,hp⟩ := center D.keller f L
  have hf' : OnFiber P (liftWeight L.weight) := pole_fiber L
  have h := hg.every hf' (p.infinity hg hp).1 (inc_ne hf)
  rw [lift_inc _ hf] at h
  exact h

theorem divides_initial (p : Leg D z L)
    (f : Model P (baseAt P A) (baseAt P B) x y (inc T))
    (hf : F≠0) (hz : (D.init F).eval z≠0) : D.index T z ∣ D.wt F := by
  obtain ⟨h₁,h₂⟩ := p.bounds hf
  rw [Polynomial.rootMultiplicity_eq_zero (show ¬(D.init F).IsRoot z from hz),
    Nat.cast_zero,mul_zero,sub_zero] at h₁
  have ht := mul_nonneg D.first.le (Int.natCast_nonneg (L.lens.initial F).natDegree)
  rw [show D.wt F=L.wt F by omega]
  exact p.divides f hf

end Leg

end
end TruthMines.JacobianElliptic

module

public import TruthMines.Results.JacobianElliptic.Level
public import TruthMines.Results.JacobianElliptic.Chart
public import TruthMines.Results.JacobianElliptic.Constant

/-!
# A nonconstant vertical polynomial from the elliptic presentation
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianElliptic

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)
open JacobianIntermediate

noncomputable section

variable {K : Type*} [Field K]

variable {P Q F G E H Z T : MvPolynomial (Fin 2) K}
variable {r s d j w i l u v : ℤ} {z c : K} {A B : Polynomial K}
variable {f : MvPolynomial (Fin 2) K →+* LaurentPolyY K}

variable [CharZero K]

theorem terminal_estimate (h : IsPlanarKellerPair P Q) (L : Pole P Q) :
    Estimate P (liftWeight L.weight) (-L.wt Q) := by
  let C : Chart K := ⟨L.f,L.inj,L.constants,L.r,L.s,L.pos,
    preserves_of_pair h L.constants L.pair⟩
  have hp : P≠0 := by simpa using fiber_ne h 0
  have hs : L.r+L.s=L.wt Q := terminal_level L.pair L.first
    (L.sharp L.lens.q_ne) L.varying L.positive
  have he : C.wt P-(C.r+C.s)= -L.wt Q := by
    change L.wt P-(L.r+L.s)=_
    rw [Route.wt,wt_sharp L.first,hs,zero_sub]
  have ht := C.estimate hp
  rw [he] at ht
  exact ht

theorem Model.nonunit [IsAlgClosed K] {a b x y : Plane K}
    (f : Model P a b x y (inc T)) (h : IsPlanarKellerPair P Q) : ¬IsUnit T := by
  intro hu
  obtain ⟨L⟩ := has_pole h
  obtain ⟨ha,hb⟩ := f.coefficients (terminal_estimate h L)
  have ht : (liftWeight L.weight).val (inc T)=0 :=
    (lift_inc _ hu.ne_zero).trans (L.lens.unit_wt hu)
  have hj := L.positive
  have hw : OnFiber P (liftWeight L.weight) := pole_fiber L
  have h₁ : a=0 := hw.reduce f.left (ha.weaken (by omega))
  have h₂ : b=0 := hw.reduce f.right (hb.weaken (by omega))
  exact f.nonsingular (by rw [h₁,h₂];ring)

end
end TruthMines.JacobianElliptic

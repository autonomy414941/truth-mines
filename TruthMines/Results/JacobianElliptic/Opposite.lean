module

public import TruthMines.Results.JacobianElliptic.Relative

/-!
# If the relative order at zero is positive, the one at infinity cannot be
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

variable [CharZero K] [IsAlgClosed K] (D : Contact P Q)

theorem relative_coordinates (V : Place K) (f : Model P a b x y (inc T))
    (hw : D.W.val x=2*D.height T) (hx : 0<D.relative V x) :
    ∃ c : ℤ, 0<c ∧ D.relative V x=2*c ∧ D.relative V y=3*c := by
  obtain ⟨ha,hb⟩ := D.coefficients f.toFlow
  have h := (D.relative_refines V).cubic f.toFlow
    (fun hn => by
      rw [D.relative_base V f.left hn]
      have := ha hn
      omega)
    (fun hn => by
      rw [D.relative_base V f.right hn]
      have := hb hn
      omega)
  exact ⟨D.relative V y-D.relative V x,by omega,by omega,by omega⟩

omit [IsAlgClosed K] in
theorem relative_zero : D.relative (Place.finite 0) (inc Q)=D.wt Q := by
  rw [D.relative_inc _ D.qn]
  change D.wt P*(-((D.init Q).rootMultiplicity 0:ℤ))-
    (-((D.init P).rootMultiplicity 0:ℤ))*D.wt Q=D.wt Q
  rw [Polynomial.rootMultiplicity_eq_zero (show ¬(D.init Q).IsRoot 0 from
    (D.regular D.origin).2),D.simple D.origin,Nat.cast_zero,Nat.cast_one]
  ring

theorem opposite (f : Model P a b x y (inc T)) (hw : D.W.val x=2*D.height T)
    (hz : 0<D.relative (Place.finite 0) x) : D.relative Place.infinity x≤0 := by
  by_contra! hi
  obtain ⟨c,hc,hx,hy⟩ := D.relative_coordinates _ f hw hi
  obtain ⟨d,hd,hx',hy'⟩ := D.relative_coordinates _ f hw hz
  obtain ⟨n,h₁,h₂⟩ := D.compatible.field_values f hc hd ⟨hx,hx'⟩ ⟨hy,hy'⟩ (inc_ne D.qn)
  have hq : D.relative Place.infinity (inc Q)=0 := by
    rw [D.relative_inc _ D.qn]
    change D.wt P*(D.init Q).natDegree-((D.init P).natDegree:ℤ)*D.wt Q=0
    rw [D.balance,mul_comm,sub_self]
  rw [hq] at h₁
  have hn := (mul_eq_zero.mp h₁.symm).resolve_right hc.ne'
  rw [hn,zero_mul,D.relative_zero] at h₂
  exact D.second.ne' h₂

end Contact

end
end TruthMines.JacobianElliptic

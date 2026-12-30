module

public import TruthMines.Results.JacobianElliptic.Index

/-!
# Removing the base contribution from the secondary order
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

variable (D : Contact P Q) (V : Place K)

/-- The relative order is zero on the base even when the primary weight is positive. -/
def relative (x : Plane K) := D.wt P*D.secondary V x-V.val (D.init P)*D.W.val x

theorem relative_refines : Refines D.W (D.relative V) :=
  (D.secondary_refines V).adjust D.first _

theorem relative_inc (hf : F≠0) :
    D.relative V (inc F)=D.wt P*V.val (D.init F)-V.val (D.init P)*D.wt F := by
  rw [relative,D.inc_wt hf,D.secondary_inc V hf]

theorem relative_div (hf : F≠0) (hg : G≠0) (he : x=inc F/inc G) :
    D.relative V x=D.wt P*(V.val (D.init F)-V.val (D.init G))-V.val (D.init P)*D.W.val x := by
  have h : D.secondary V x=D.secondary V (inc F)-D.secondary V (inc G) := by
    rw [he,(D.secondary_refines V).div_value (inc_ne hf) (inc_ne hg)]
  rw [relative,h,D.secondary_inc V hf,D.secondary_inc V hg]

variable [CharZero K] [IsAlgClosed K]

theorem relative_poly (ha : A≠0) : D.relative V (baseAt P A)=0 := by
  obtain ⟨L⟩ := has_lens D.keller
  obtain ⟨hw,c,hc,hi⟩ := D.base_top D.pn D.first ha
  change D.relative V (inc (Polynomial.aeval P A))=0
  rw [D.relative_inc V (L.base_ne ha),hi,hw,V.mul (Polynomial.C_ne_zero.mpr hc)
    (pow_ne_zero _ (D.init_ne D.pn)),V.const,V.pow (D.init_ne D.pn)]
  ring

theorem relative_base (hx : x∈ground P) (hn : x≠0) : D.relative V x=0 := by
  obtain ⟨L⟩ := has_lens D.keller
  obtain ⟨A,B,ha,hb,h⟩ := base_fraction hn hx
  change x=baseAt P A/baseAt P B at h
  rw [h,(D.relative_refines V).div_value (baseAt_ne L ha) (baseAt_ne L hb),
    D.relative_poly V ha,D.relative_poly V hb,sub_zero]

theorem compatible :
    Compatible P (D.relative Place.infinity) (D.relative (Place.finite 0)) :=
  refined_pair (D.relative_refines _) (D.relative_refines _)
    fun hx hn => ⟨D.relative_base _ hx hn,D.relative_base _ hx hn⟩

end Contact

end
end TruthMines.JacobianElliptic

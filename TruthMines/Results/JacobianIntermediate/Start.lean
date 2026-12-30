module

public import TruthMines.Results.JacobianIntermediate.Tilt
public import TruthMines.Results.JacobianIntermediate.Contact

/-!
# Simultaneous preservation of total degree in the initial chart
-/

set_option autoImplicit false

@[expose] public section

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianIntermediate

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive
open JacobianDoubleGap (Sharp sharp_exact sharp_one)

noncomputable section

variable {K : Type*} [Field K]

variable {P Q H F G E Z W T U V : MvPolynomial (Fin 2) K}
variable {m n d k : ℕ} {B : Polynomial K} {z c : K} {A : ℕ → Polynomial K}

private theorem rotated (t : K) (i j : ℕ) :
    (beginChart t P).coeff (↑i,j) = (shearAut (-1) t (ofPoly P)).coeff (↑j,i) := by
  rw [beginChart_eq,orient,coeff_ofPoly_nat,coeffXY_swapPoly,coeffXY_toPoly]

theorem total_sharp (h : P≠0) : Sharp 1 1 P.totalDegree (ofPoly P) := by
  rcases Nat.eq_zero_or_pos P.totalDegree with he|he
  · have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he
    have hn : P.coeff 0≠0 := fun hh => h (e.trans (by rw [hh,map_zero]))
    rw [he,Nat.cast_zero,e,ofPoly_C]
    exact ⟨bound_C _ _ _,by rw [face_C];exact Polynomial.C_ne_zero.mpr hn⟩
  exact ⟨(total_top he rfl).1,(total_top he rfl).2⟩

theorem beginChart_top (t : K) (h : P≠0) :
    Sharp 1 1 P.totalDegree (beginChart t P) := by
  have hs : (1:ℤ) * -(-1) = 1 := by decide
  have hp := total_sharp h
  constructor
  · rintro ⟨i,j⟩ hh
    have hi : 0 ≤ i := reg_iff.mp (beginChart_reg t P) _ hh
    lift i to ℕ using hi
    rw [Finsupp.mem_support_iff,rotated,← Finsupp.mem_support_iff] at hh
    simpa only [weight,one_mul,add_comm] using hp.lim.shear hs.le t _ hh
  have hn : face 1 1 P.totalDegree (shearAut (-1) t (ofPoly P)) ≠ 0 := by
    rw [hp.lim.shear_face hs.le t,ite_eq_left hs,ne_eq,Polynomial.comp_X_add_C_eq_zero_iff]
    exact hp.top
  obtain ⟨i,hi,he⟩ := top_point hn
  have hi' : 0 ≤ i := reg_iff.mp
    ((reg_iff.mpr (isPolynomialSupport_ofPoly P)).shear (k:=-1) (by decide) t) _ hi
  lift i to ℕ using hi'
  let j := (face 1 1 P.totalDegree (shearAut (-1) t (ofPoly P))).natDegree
  have ht : Tip j i (beginChart t P) := by
    rw [Tip,rotated]
    exact Finsupp.mem_support_iff.mp hi
  exact ht.face_ne (by decide) (by simpa only [weight,one_mul,add_comm,j] using he)

theorem beginChart_bracket (t : K) :
    laurentBracket (beginChart t P) (beginChart t T)= -beginChart t (jacobianBracket P T) := by
  have h : jacobianBracket (toPoly (shearAut (-1) t (ofPoly P)))
      (toPoly (shearAut (-1) t (ofPoly T))) =
      toPoly (shearAut (-1) t (ofPoly (jacobianBracket P T))) := by
    apply ofPoly_injective
    rw [ofPoly_jacobianBracket,
      ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp
        ((reg_iff.mpr (isPolynomialSupport_ofPoly P)).shear (k:=-1) (by decide) t)),
      ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp
        ((reg_iff.mpr (isPolynomialSupport_ofPoly T)).shear (k:=-1) (by decide) t)),
      ofPoly_toPoly_of_isPolynomialSupport (reg_iff.mp
        ((reg_iff.mpr (isPolynomialSupport_ofPoly (jacobianBracket P T))).shear
          (k:=-1) (by decide) t)),laurentBracket_shearAut,ofPoly_jacobianBracket]
  rw [beginChart_eq,beginChart_eq,beginChart_eq,orient,orient,orient,
    ← ofPoly_jacobianBracket,jacobianBracket_swapPoly,h,map_neg]

end
end TruthMines.JacobianIntermediate

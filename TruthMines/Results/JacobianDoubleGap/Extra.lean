module

public import TruthMines.Results.JacobianDoubleGap.Variation

/-!
# Controlling the leading nonzero coefficient of the correction polynomial
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianDoubleGap

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn JacobianConsecutive

noncomputable section

variable {K : Type*} [Field K]

variable {m : ℕ} {r s u v d D L a b k w o : ℤ}
variable {P Q F G Z H S R A B E : LaurentPolyY K} {I J : Polynomial K}

theorem subAt_degree (hh : Bound r s d H) (hd : 0<d)
    {c : K} (hc : c≠0) (fh : face r s d H=Polynomial.C c * Polynomial.X)
    (hi : I≠0) :
    (face r s (I.natDegree*d) (subAt H I)).natDegree=I.natDegree ∧
      face r s (I.natDegree*d) (subAt H I)≠0 := by
  rw [subAt_val H le_rfl,val_top hh hd,fh,mul_pow,← mul_assoc,← map_pow,← map_mul]
  have hx : I.coeff I.natDegree * c ^ I.natDegree ≠ 0 :=
    mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi) (pow_ne_zero _ hc)
  exact ⟨Polynomial.natDegree_C_mul_X_pow _ _ hx,
    mul_ne_zero (Polynomial.C_ne_zero.mpr hx) (pow_ne_zero _ Polynomial.X_ne_zero)⟩

theorem cap_sum (hf : Cap r s w a F) (hg : Cap r s w a G) :
    Cap r s w a (F+G) := by
  intro p hp hw
  by_cases ha : p ∈ F.coeff.support
  · exact hf _ ha hw
  rw [Finsupp.notMem_support_iff] at ha
  rw [Finsupp.mem_support_iff,coeff_add,ha,zero_add] at hp
  exact hg _ (Finsupp.mem_support_iff.mpr hp) hw

/-- On the last high layer the product term is already controlled.
Any larger incoming order from G would survive the transverse bracket. -/
theorem Control.extra_bound [CharZero K] (h : Control m r s u v d D L P H S B E)
    {t : K} (ht : t ≠ 0) (hz : Bound r s (m*d) Z) (fz : face r s (m*d) Z=Polynomial.C t)
    (hv : Bound r s (I.natDegree*d) F) (hv' : Bound u v (L+(m*D-D)/2) F)
    (hk : I.natDegree ≤ m-2)
    (hr : Bound r s (m*d-d) R)
    (he : E=3*(Z*(F+subAt H I))+R) :
    Bound u v (L+(m*D-D)/2) (subAt H I) := by
  apply (subAt_bound h.hh' h.hD.le (le_refl I.natDegree)).weaken
  by_contra! ho
  have hm := h.hm
  have hl := h.pos
  have hd := h.hd
  have hj := h.room
  have hn : I≠0 := by intro h';rw [h',Polynomial.natDegree_zero,Nat.cast_zero,zero_mul] at ho;omega
  obtain ⟨c,hc,fh⟩ := h.fh
  obtain ⟨hf,hf'⟩ := subAt_degree h.hh hd hc fh hn
  have ha : 0 ≤ I.natDegree*d := mul_nonneg (by positivity) hd.le
  have hcap : Cap r s (I.natDegree*d) (m-2) (F+subAt H I) :=
    cap_sum (h.cap hv' (by omega)) (cap_of_face h.hr.ne' (by rw [hf];omega))
  have hi := h.rule ht hz fz (hv.add (subAt_bound h.hh hd.le le_rfl)) hcap
    (hr.weaken (by omega)) he (by omega) (o:=2*L) (by linarith [h.scale])
  obtain ⟨l,hh,hw⟩ := top_point hf'
  rw [hf] at hh hw
  let j := I.natDegree
  have hx : u*l+v*j = j*D := by
    apply mul_left_cancel₀ h.hr.ne'
    change r*l+s*j=j*d at hw
    linear_combination u*hw - (j:ℤ)*h.slope
  have hab : (l,j) ∈ (F+subAt H I).coeff.support := by
    rw [Finsupp.mem_support_iff,coeff_add,coeff_absent hv' (by rw [hx];exact ho),zero_add]
    exact Finsupp.mem_support_iff.mp hh
  have hy : u*l+v*j ≤ 2*L := hi _ hab hw
  rw [hx] at hy
  dsimp [j] at hy
  omega

end
end TruthMines.JacobianDoubleGap

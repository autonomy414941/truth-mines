module

public import TruthMines.Results.JacobianConsecutive.Partition


/-!
# Dividing the high transverse terms of a single layer
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v w o i : ℤ} {j : ℕ} {F : LaurentPolyY K} {c : K}

private def cutSet (F : LaurentPolyY K) (r s w : ℤ) (j : ℕ) :=
  F.coeff.support.filter fun p => weight r s p = w ∧ j ≤ p.2

private theorem cut_coeff {a : ℤ} {b : ℕ} (hw : r*a+s*b = w) (hb : j ≤ b) :
    (∑ p ∈ cutSet F r s w j, monom p.1 p.2 (F.coeff p)).coeff (a,b) =
      F.coeff (a,b) := by
  rw [coeff_sum]
  rw [Finset.sum_eq_single (a,b)]
  · exact coeff_monom_same _ _ _
  · intro p _ hp
    rw [coeff_monom,ite_eq_right (by simpa only [Prod.mk.eta] using hp)]
  intro hn
  have h' : (a,b) ∉ F.coeff.support :=
    fun h => hn (Finset.mem_filter.mpr ⟨h,hw,hb⟩)
  rw [coeff_monom_same]
  exact Finsupp.notMem_support_iff.mp h'

theorem divide_layer (h : Bound u v o F) (hc : c ≠ 0) (i : ℤ) (j : ℕ)
    (r s w : ℤ) :
    ∃ J : LaurentPolyY K,
      Bound r s (w-(r*i+s*j)) J ∧ Bound u v (o-(u*i+v*j)) J ∧
      Cap r s w (j-1) (F - monom i j c * J) := by
  let f := fun p : ℤ × ℕ => monom (p.1-i) (p.2-j) (c⁻¹*F.coeff p)
  let S := cutSet F r s w j
  have diff (p : ℤ × ℕ) (hp : p ∈ S) (r' s' : ℤ) :
      r'*(p.1-i)+s'*(↑(p.2-j):ℤ) = weight r' s' p - (r'*i+s'*j) := by
    rw [Nat.cast_sub (Finset.mem_filter.mp hp).2.2]
    unfold weight; ring
  refine ⟨∑ p ∈ S, f p, ?_, ?_, ?_⟩
  · apply limit_sum
    intro p hp
    apply (bound_monom _ _ _ _ _).weaken
    rw [diff p hp, (Finset.mem_filter.mp hp).2.1]
  · apply limit_sum
    intro p hp
    apply (bound_monom _ _ _ _ _).weaken
    rw [diff p hp]
    have := h _ (Finset.mem_filter.mp hp).1
    omega
  have he : monom i j c * (∑ p ∈ S, f p) = ∑ p ∈ S, monom p.1 p.2 (F.coeff p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    dsimp only [f]
    rw [monom_mul_monom,add_sub_cancel,Nat.add_sub_of_le (Finset.mem_filter.mp hp).2.2,
      ← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  rw [he]
  rintro ⟨a,b⟩ hp hw
  change (b:ℤ) ≤ (j:ℤ)-1
  by_contra! hn
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff_sub,cut_coeff (F:=F) (j:=j) (show r*a+s*b=w from hw) (by omega),sub_self]

theorem cap_replace (hr : r ≠ 0) {G : LaurentPolyY K}
    (h : Cap r s w i F) (he : face r s w G = face r s w F) : Cap r s w i G := by
  rintro ⟨a,b⟩ hp hw
  apply h (a,b) _ hw
  rw [Finsupp.mem_support_iff,← coeff_face hr (show r*a+s*b=w from hw),← he,
    coeff_face hr (show r*a+s*b=w from hw)]
  exact Finsupp.mem_support_iff.mp hp

end
end TruthMines.JacobianConsecutive

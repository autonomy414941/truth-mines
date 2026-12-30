module

public import TruthMines.Results.JacobianConsecutive.Bands


/-!
# A term of the product that survives both weight cutoffs
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianConsecutive

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY JacobianF11 JacobianDegreeColumn

noncomputable section

variable {K : Type*} [Field K]

variable {r s u v w o : ℤ} {F G : LaurentPolyY K} {p q : ℤ × ℕ}

theorem product_point (hp : p ∈ F.coeff.support) (hq : q ∈ G.coeff.support)
    (h : ∀ a ∈ F.coeff.support, ∀ b ∈ G.coeff.support, a+b = p+q → a=p) :
    p+q ∈ (F*G).coeff.support := by
  rw [Finsupp.mem_support_iff,eq_sum_support F,Finset.sum_mul,coeff_sum]
  rw [Finset.sum_eq_single_of_mem p hp]
  · rw [eq_sum_support G,Finset.mul_sum,coeff_sum,Finset.sum_eq_single_of_mem q hq]
    · rw [monom_mul_monom,coeff_monom,ite_eq_left (by rfl)]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hp) (Finsupp.mem_support_iff.mp hq)
    intro b _ hb
    rw [monom_mul_monom,coeff_monom,ite_eq_right]
    exact fun he => hb (add_left_cancel (show p+b=p+q from he))
  intro a ha hne
  by_contra hn
  obtain ⟨c,hc,b,hb,he,-⟩ := exists_add_of_mem_support_mul (Finsupp.mem_support_iff.mpr hn)
  rw [Finsupp.mem_support_iff,coeff_monom] at hc
  have heq : a=c := by
    by_contra ht
    exact hc (ite_eq_right (show ¬ (a.1,a.2)=c from ht))
  exact hne (h a ha b hb (heq.symm ▸ he))

theorem high_peak (hf : ¬Bound r s w F) :
    ∃ p ∈ F.coeff.support, w < weight r s p ∧
      ∀ a ∈ F.coeff.support, w < weight r s a →
        weight u v a ≤ weight u v p ∧
        (weight u v a = weight u v p → weight r s a ≤ weight r s p) := by
  unfold Bound at hf
  push Not at hf
  obtain ⟨p,hp,hw⟩ := hf
  let S := F.coeff.support.filter fun a => w < weight r s a
  have h₀ : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,hw⟩⟩
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image S (weight u v) h₀
  let T := S.filter fun a => weight u v a = weight u v q
  obtain ⟨z,hz,hz'⟩ := Finset.exists_max_image T (weight r s)
    ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩⟩
  obtain ⟨hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hz₁
  refine ⟨z,hs,hw,?_⟩
  intro a ha h
  have hi : a ∈ S := Finset.mem_filter.mpr ⟨ha,h⟩
  exact ⟨(hmax a hi).trans_eq hz₂.symm,fun he =>
    hz' a (Finset.mem_filter.mpr ⟨hi,he.trans hz₂⟩)⟩

theorem peak_mul (hs : u*s < r*v) (hr : 0 < r)
    (hg : Bound r s (weight r s q) G) (ho : Bound u v (weight u v q) G)
    (hq : q ∈ G.coeff.support)
    (hp : p ∈ F.coeff.support) (hw : w < weight r s p)
    (h : ∀ a ∈ F.coeff.support, w < weight r s a →
        weight u v a ≤ weight u v p ∧
        (weight u v a = weight u v p → weight r s a ≤ weight r s p)) :
    p+q ∈ (F*G).coeff.support := by
  apply product_point hp hq
  intro a ha b hb he
  have h₁ := congrArg (weight r s) he
  have h₂ := congrArg (weight u v) he
  rw [weight_add,weight_add] at h₁ h₂
  have h₃ := hg b hb
  have h₄ := ho b hb
  obtain ⟨hle,hlt⟩ := h a ha (by omega)
  have ho' : weight u v a = weight u v p := by omega
  have hw' : weight r s a = weight r s p :=
    le_antisymm (hlt ho') (by omega)
  have hz := weights r s u v a
  rw [ho',hw',weights] at hz
  have hy := Int.ofNat_inj.mp (mul_left_cancel₀ (sub_pos.mpr hs).ne' hz)
  apply Prod.ext _ hy.symm
  unfold weight at hw'
  rw [hy] at hw'
  exact mul_left_cancel₀ hr.ne' (add_right_cancel hw')

end
end TruthMines.JacobianConsecutive

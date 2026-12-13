import TruthMines.CubicMoment.Orientation
import TruthMines.CubicMoment.Average
import Mathlib.Data.Fintype.Perm

/-! # Primitive triples admitting a short relation with full support -/

open Finset Real
open scoped Classical
noncomputable section
namespace CubicMoment

lemma Primitive.perm {x : Triple} (h : Primitive x) (e : Perm) : Primitive (x ∘ e) := by
  intro d hd
  refine h d fun i => ?_
  simpa using hd (e.symm i)

theorem short_bound {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B U : ℕ}, 0 < U → U ≤ B → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x ∧ Primitive x ∧ ¬ Long U x) →
      (#s : ℝ) ≤ C * (B:ℝ)^(1+ε) * U^2 := by
  obtain ⟨A,hA,h⟩ := cost_sum he
  have hp := Fintype.card_pos (α := Perm)
  refine ⟨Fintype.card Perm * A,by positivity,?_⟩
  intro B U hu hb s hs
  let t (r : Perm × Coeff) := s.filter fun x =>
    Conic r.2.1 r.2.2.1 r.2.2.2 (x ∘ r.1)
  have hc : s ⊆ (univ ×ˢ forms U).biUnion t := by
    intro x hx
    obtain ⟨e,w,hw,heq⟩ := short_witness (hs x hx).1 (hs x hx).2.2
    exact mem_biUnion.mpr ⟨(e,w),mem_product.mpr ⟨mem_univ _,hw⟩,mem_filter.mpr ⟨hx,heq⟩⟩
  have ht (r : Perm × Coeff) (hr : r ∈ univ ×ˢ forms U) :
      (#(t r):ℝ) ≤ cost B U (prod r.2) := by
    obtain ⟨ha,hb',hc⟩ := mem_forms.mp (mem_product.mp hr).2
    rw [← card_image_iff.mpr (r.1.surjective.injective_comp_right.injOn)]
    refine conic_bound (hu.trans_le hb) ha.1 hb'.1 hc.1 hc.2 ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨fun i => (hs x hx).1 _,(hs x hx).2.1.perm _,he⟩
  calc
    _ ≤ ∑ r ∈ univ ×ˢ forms U, (#(t r):ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ ∑ r ∈ univ ×ˢ forms U, cost B U (prod r.2) := sum_le_sum ht
    _ ≤ _ := by
      rw [sum_product]
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc _ _ ((U:ℝ)^2),mul_assoc,← mul_assoc A]
      exact mul_le_mul_of_nonneg_left (h hu hb) (by positivity)

end CubicMoment

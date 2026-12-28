module

public import TruthMines.Results.PowerMoment.Curves
public import TruthMines.Results.PowerMoment.Orientation
public import TruthMines.Results.PowerMoment.Average
public import Mathlib.Data.Fintype.Perm

/-! # Primitive triples admitting a short relation with full support -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

lemma Primitive.perm {x : Triple} (h : Primitive x) (e : Perm) : Primitive (x ∘ e) := by
  intro d hd
  refine h d fun i => ?_
  simpa using hd (e.symm i)

private lemma curve_cost {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hd : 0 < δ) :
    ∃ G : ℝ, 0 < G ∧ ∀ {B U : ℕ}, 0 < U → U ≤ B → ∀ w ∈ forms U,
    ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x ∧ Primitive x ∧ Curve (k-1) w.1 w.2.1 w.2.2 x) →
      (#s : ℝ) ≤ G * (B:ℝ)^δ * cost B U (prod w) := by
  obtain ⟨G,hG,h⟩ := curve_bound k hd
  refine ⟨max G 1,by positivity,?_⟩
  intro B U hu hb w hw s hs
  obtain ⟨ha,hb',hc⟩ := mem_forms.mp hw
  have hp := hu.trans_le hb
  rcases hk.eq_or_lt with rfl|hl
  · have h₁ := one_le_rpow (show 1 ≤ (B:ℝ) by exact_mod_cast hp) hd.le
    refine le_trans (conic_bound hp ha.1 hb'.1 hc.1 hc.2 ?_) (le_mul_of_one_le_left
      (cost_nn _ _ _) (one_le_mul_of_one_le_of_one_le (le_max_right _ _) h₁))
    intro x hx
    exact ⟨(hs x hx).1,(hs x hx).2.1,(hs x hx).2.2⟩
  · have hc' : w.2.2 * B ^ (k-1) ≤ B ^ k := by
      calc
        _ ≤ B * B ^ (k-1) := Nat.mul_le_mul_right _ (hc.2.trans hb)
        _ = B ^ k := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    have hf := ((mem_Icc.mp (prod_mem hw)).2.trans (Nat.pow_le_pow_left hb 3)).trans
      (Nat.pow_le_pow_right hp hk)
    have h₁ : 1 ≤ cost B U (prod w) := by
      unfold cost
      apply one_le_mul_of_one_le_of_one_le
      · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
      · apply le_add_of_nonneg_left
        unfold rate
        positivity
    refine le_trans (h (by omega) ha.1 hb'.1 hc.1 hp hf hc' s hs) ?_
    exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (le_mul_of_one_le_right (by positivity) h₁)

theorem short_bound {k : ℕ} (hk : 3 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B U : ℕ}, 0 < U → U ≤ B → ∀ s : Finset Triple,
      (∀ x ∈ s, Box B x ∧ Primitive x ∧ ¬ Long k U x) →
      (#s : ℝ) ≤ C * (B:ℝ)^(1+ε) * U^2 := by
  obtain ⟨A,hA,h⟩ := cost_sum (half_pos he)
  obtain ⟨G,hG,hcst⟩ := curve_cost hk (half_pos he)
  have hp := Fintype.card_pos (α := Perm)
  refine ⟨Fintype.card Perm * G * A,by positivity,?_⟩
  intro B U hu hb s hs
  let t (r : Perm × Coeff) := s.filter fun x =>
    Curve (k-1) r.2.1 r.2.2.1 r.2.2.2 (x ∘ r.1)
  have hc : s ⊆ (univ ×ˢ forms U).biUnion t := by
    intro x hx
    obtain ⟨e,w,hw,heq⟩ := short_witness (hs x hx).1 (hs x hx).2.2
    exact mem_biUnion.mpr ⟨(e,w),mem_product.mpr ⟨mem_univ _,hw⟩,mem_filter.mpr ⟨hx,heq⟩⟩
  have ht (r : Perm × Coeff) (hr : r ∈ univ ×ˢ forms U) :
      (#(t r):ℝ) ≤ G * (B:ℝ)^(ε/2) * cost B U (prod r.2) := by
    rw [← card_image_iff.mpr (r.1.surjective.injective_comp_right.injOn)]
    refine hcst hu hb _ (mem_product.mp hr).2 _ ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨fun i => (hs x hx).1 _,(hs x hx).2.1.perm _,he⟩
  calc
    _ ≤ ∑ r ∈ univ ×ˢ forms U, (#(t r):ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    _ ≤ ∑ r ∈ univ ×ˢ forms U, G * (B:ℝ)^(ε/2) * cost B U (prod r.2) := sum_le_sum ht
    _ ≤ _ := by
      rw [sum_product]
      dsimp only
      rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h hu hb)
        (by positivity)) (by positivity))
      rw [show 1 + ε = (ε / 2) + (1 + ε / 2) by ring, rpow_add
        (Nat.cast_pos.mpr (hu.trans_le hb)) (ε/2) (1 + ε/2)]
      exact le_of_eq (by ring)

end PowerMoment

module

public import TruthMines.RelativeLehmer.Powers

/-!
# Descent to an orbit without power collisions

Take the product of the relative conjugates in one fiber of the power
map. Its conjugates are fiber products as well. This reduces relative
degree without increasing relative degree times height.
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open TotallyPadic Core.NumberTheory.Arith Finset
open scoped Classical

variable {p : Nat.Primes} {x : A}

private def fold (s : Finset A) (a : ℕ) (u : A) := ∏ z ∈ s with z^a = u, z

private lemma conjugate_image (p : Nat.Primes) (σ : A ≃ₐ[totallyPadic p] A) (x : A) :
    (conjugates p x).image σ = conjugates p x := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ σ.injective).ge
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact mem_conjugates.mpr ((mem_conjugates.mp hy).trans (isConjRoot_of_algEquiv y σ))

private lemma conjugate_fold (p : Nat.Primes) (a : ℕ) (x : A) :
    conjugates p (fold (conjugates p x) a (x^a)) ⊆
      ((conjugates p x).image (fun y ↦ y^a)).image (fold (conjugates p x) a) := by
  intro z hz
  obtain ⟨σ,rfl⟩ := relative_aut hz
  refine mem_image.mpr ⟨(σ x)^a,mem_image_of_mem _
    (mem_conjugates.mpr (isConjRoot_of_algEquiv x σ)),?_⟩
  have he : (conjugates p x).filter (fun y ↦ y^a = (σ x)^a) =
      ((conjugates p x).filter (fun y ↦ y^a = x^a)).image σ := by
    conv_lhs => rw [← conjugate_image p σ x,filter_image]
    simp only [← map_pow,σ.injective.eq_iff]
  rw [fold,fold,map_prod,he,prod_image σ.injective.injOn]

private lemma fold_nt (p : Nat.Primes) (hx : Nontorsion x) {a : ℕ} (ha : 0 < a) :
    Nontorsion (fold (conjugates p x) a (x^a)) := by
  let t := (conjugates p x).filter (fun y ↦ y^a = x^a)
  have ht : 0 < #t := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_conjugates.mpr IsConjRoot.refl,rfl⟩⟩
  have he : (fold (conjugates p x) a (x^a))^a = (x^a)^(#t) := by
    rw [fold,← prod_pow,← prod_const]
    exact prod_congr rfl fun y hy ↦ (mem_filter.mp hy).2
  have hn := power_nt (power_nt hx ha) ht
  rw [← he] at hn
  exact ⟨fun h ↦ hn.1 (by rw [h,zero_pow ha.ne']),fun j hj h ↦
    hn.2 j hj (by rw [pow_right_comm,h,one_pow])⟩

private lemma sum_height (p : Nat.Primes) (x : A) :
    ∑ y ∈ conjugates p x, height y = relativeDegree p x * height x := by
  rw [sum_congr rfl (fun y (hy : y ∈ conjugates p x) ↦ height_conjugate hy),
    sum_const,card_conjugates,nsmul_eq_mul]

theorem descend (hx : Nontorsion x) (h : ¬Separated p x) :
    ∃ b : A, Nontorsion b ∧ relativeDegree p b < relativeDegree p x ∧
      relativeDegree p b * height b ≤ relativeDegree p x * height x := by
  unfold Separated at h
  obtain ⟨k,hk⟩ := not_forall.mp h
  let a := p.val^k
  let s := conjugates p x
  let t := s.image (fun z ↦ z^a)
  have ht : #t < #s := lt_of_le_of_ne card_image_le (mt card_image_iff.mp hk)
  have hf := conjugate_fold p a x
  refine ⟨fold s a (x^a),fold_nt p hx (pow_pos p.property.pos k),?_,?_⟩
  · rw [← card_conjugates,← card_conjugates]
    exact (card_le_card hf).trans_lt (card_image_le.trans_lt ht)
  · rw [← sum_height,← sum_height]
    refine (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ ↦ height_nonneg _)).trans
      ((sum_image_le_of_nonneg (fun _ _ ↦ height_nonneg _)).trans ?_)
    have hm (y) (hy : y ∈ s) : y^a ∈ t := mem_image_of_mem _ hy
    refine le_trans ?_ (sum_fiberwise_of_maps_to hm height).le
    exact sum_le_sum fun u _ ↦ height_prod_le _ id

end TruthMines.RelativeLehmer

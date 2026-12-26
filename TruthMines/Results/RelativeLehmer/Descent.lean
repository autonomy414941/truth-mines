module

public import TruthMines.Results.RelativeLehmer.Powers

/-!
# Descent to an orbit without power collisions

Take the product of the relative conjugates in one fiber of the power
map. Its conjugates are fiber products as well. This reduces relative
degree without increasing relative degree times height.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.RelativeLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Finset
open scoped Classical

variable {F : Subfield A} {x : A}

def FreePowers (p : Nat.Primes) (F : Subfield A) (x : A) :=
  ∀ k : ℕ, Set.InjOn (fun y : A ↦ y^(p.val^k)) (orbit F x)

private def fold (s : Finset A) (a : ℕ) (u : A) := ∏ z ∈ s with z^a = u, z

private lemma conjugate_image (F : Subfield A) (σ : A ≃ₐ[F] A) (x : A) :
    (orbit F x).image σ = orbit F x := by
  apply eq_of_subset_of_card_le _ (card_image_of_injective _ σ.injective).ge
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  exact mem_orbit.mpr ((mem_orbit.mp hy).trans (isConjRoot_of_algEquiv y σ))

private lemma conjugate_fold (F : Subfield A) (a : ℕ) (x : A) :
    orbit F (fold (orbit F x) a (x^a)) ⊆
      ((orbit F x).image (fun y ↦ y^a)).image (fold (orbit F x) a) := by
  intro z hz
  obtain ⟨σ,rfl⟩ := orbit_aut hz
  refine mem_image.mpr ⟨(σ x)^a,mem_image_of_mem _
    (mem_orbit.mpr (isConjRoot_of_algEquiv x σ)),?_⟩
  have he : (orbit F x).filter (fun y ↦ y^a = (σ x)^a) =
      ((orbit F x).filter (fun y ↦ y^a = x^a)).image σ := by
    conv_lhs => rw [← conjugate_image F σ x,filter_image]
    simp only [← map_pow,σ.injective.eq_iff]
  rw [fold,fold,map_prod,he,prod_image σ.injective.injOn]

private lemma fold_nt (F : Subfield A) (hx : Nontorsion x) {a : ℕ} (ha : 0 < a) :
    Nontorsion (fold (orbit F x) a (x^a)) := by
  let t := (orbit F x).filter (fun y ↦ y^a = x^a)
  have ht : 0 < #t := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_orbit.mpr IsConjRoot.refl,rfl⟩⟩
  have he : (fold (orbit F x) a (x^a))^a = (x^a)^(#t) := by
    rw [fold,← prod_pow,← prod_const]
    exact prod_congr rfl fun y hy ↦ (mem_filter.mp hy).2
  have hn := power_nt (power_nt hx ha) ht
  rw [← he] at hn
  exact ⟨fun h ↦ hn.1 (by rw [h,zero_pow ha.ne']),fun j hj h ↦
    hn.2 j hj (by rw [pow_right_comm,h,one_pow])⟩

private lemma sum_height (F : Subfield A) (x : A) :
    ∑ y ∈ orbit F x, height y = degreeOver F x * height x := by
  rw [sum_congr rfl (fun y (hy : y ∈ orbit F x) ↦ orbit_height hy),
    sum_const,card_orbit,nsmul_eq_mul]

theorem descend_over {p : Nat.Primes} (hx : Nontorsion x) (h : ¬FreePowers p F x) :
    ∃ b : A, Nontorsion b ∧ degreeOver F b < degreeOver F x ∧
      degreeOver F b * height b ≤ degreeOver F x * height x := by
  unfold FreePowers at h
  obtain ⟨k,hk⟩ := not_forall.mp h
  let a := p.val^k
  let s := orbit F x
  let t := s.image (fun z ↦ z^a)
  have ht : #t < #s := lt_of_le_of_ne card_image_le (mt card_image_iff.mp hk)
  have hf := conjugate_fold F a x
  refine ⟨fold s a (x^a),fold_nt F hx (pow_pos p.property.pos k),?_,?_⟩
  · rw [← card_orbit,← card_orbit]
    exact (card_le_card hf).trans_lt (card_image_le.trans_lt ht)
  · rw [← sum_height,← sum_height]
    refine (sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ ↦ height_nonneg _)).trans
      ((sum_image_le_of_nonneg (fun _ _ ↦ height_nonneg _)).trans ?_)
    have hm (y) (hy : y ∈ s) : y^a ∈ t := mem_image_of_mem _ hy
    refine le_trans ?_ (sum_fiberwise_of_maps_to hm height).le
    exact sum_le_sum fun u _ ↦ height_prod_le _ id

theorem descend {p : Nat.Primes} (hx : Nontorsion x) (h : ¬Separated p x) :
    ∃ b : A, Nontorsion b ∧ relativeDegree p b < relativeDegree p x ∧
      relativeDegree p b * height b ≤ relativeDegree p x * height x := by
  exact descend_over (F := totallyPadic p) (p := p) hx h

end TruthMines.Results.RelativeLehmer

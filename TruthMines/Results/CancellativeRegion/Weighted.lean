module

public import TruthMines.Core.Combinatorics.CancellativeFamily
public import TruthMines.Results.CancellativeRegion.Interpolation

/-!
# A weighted inequality for one-sided cancellative families

Each coordinate i has its own weights xᵢ ∈ [0,1] and yᵢ ≥ 0.
A member contributes the product of its coordinate weights.
The bound uses only unique decoding on the first side.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Cancellative

open Finset Filter Real
open TruthMines.Core.Combinatorics.CancellativeFamily
open scoped Classical
variable {I : Type*} [DecidableEq I] {F G : Finset (Finset I)}

/-- The multivariate weight of a finite family. -/
def weight (F : Finset (Finset I)) (x : I → ℝ) := ∑ a ∈ F, ∏ i ∈ a, x i

omit [DecidableEq I] in
theorem weight_nonneg {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) (F : Finset (Finset I)) :
    0 ≤ weight F x :=
  sum_nonneg fun _ _ ↦ prod_nonneg fun i _ ↦ hx i

theorem weight_split (i : I) (F : Finset (Finset I)) (x : I → ℝ) :
    weight F x = weight (nonMemberSubfamily i F) x + x i * weight (memberSubfamily i F) x := by
  unfold weight nonMemberSubfamily memberSubfamily
  rw [sum_image,mul_sum,add_comm]
  · have he (a : Finset I) (ha : a ∈ F.filter (fun a ↦ i ∈ a)) :
        x i * ∏ j ∈ a.erase i, x j = ∏ j ∈ a, x j := by
      exact (mul_comm ..).trans (prod_erase_mul _ _ (mem_filter.mp ha).2)
    rw [sum_congr rfl he]
    exact (sum_filter_add_sum_filter_not F (fun a ↦ i ∈ a) _).symm
  intro a ha b hb he
  dsimp only at he
  exact (erase_injOn' i) (mem_filter.mp ha).2 (mem_filter.mp hb).2 he

omit [DecidableEq I] in
private theorem empty_ground {x : I → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : F ⊆ (∅ : Finset I).powerset) : weight F x ≤ 1 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg h (fun a _ _ ↦
    prod_nonneg (fun i (_ : i ∈ a) ↦ hx i))) ?_
  simp

/-- If the elements of F can be decoded after erasure of any member
of G, their generating polynomials satisfy this product inequality. -/
theorem Decodes.weighted {t : ℝ} (ht : 1 ≤ t)
    {x y : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, x i ≤ 1) (hy : ∀ i, 0 ≤ y i)
    (h : Decodes F G) {s : Finset I} (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) :
    (weight F x)^t * weight G y ≤ ∏ i ∈ s, factor t (x i) (y i) := by
  induction s using Finset.induction_on generalizing F G with
  | empty =>
    have hu := rpow_le_rpow (weight_nonneg hx F) (empty_ground hx hf)
      (zero_le_one.trans ht)
    rw [one_rpow] at hu
    rw [prod_empty]
    simpa using mul_le_mul hu (empty_ground hy hg) (weight_nonneg hy G) zero_le_one
  | @insert i s hi ih =>
    obtain ⟨hl,hr⟩ := slices_subset_powerset hf
    obtain ⟨gl,gr⟩ := slices_subset_powerset hg
    have hu := ih (h.nonMember i) hl gl
    have hv := ih (h.member_nonMember i) hr gl
    have hw : (weight (nonMemberSubfamily i F) x + weight (memberSubfamily i F) x)^t *
        weight (memberSubfamily i G) y ≤ ∏ j ∈ s, factor t (x j) (y j) := by
      rcases (memberSubfamily i G).eq_empty_or_nonempty with he|he
      · rw [he,show weight ∅ y = 0 by simp [weight],mul_zero]
        exact le_trans (mul_nonneg (rpow_nonneg (weight_nonneg hx _) _)
          (weight_nonneg hy _)) hu
      have hh := ih (h.union_member i) (union_subset hl hr) gr
      rwa [weight,sum_union (h.disjoint_slices he)] at hh
    rw [weight_split i F,weight_split i G,prod_insert hi]
    exact combine ht (hx i) (hx' i) (hy i) (weight_nonneg hx _) (weight_nonneg hx _)
      (weight_nonneg hy _) (weight_nonneg hy _) hu hv hw

/-- One weight per family. -/
theorem Decodes.enumerators {t x y : ℝ} (ht : 1 ≤ t)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (h : Decodes F G) {s : Finset I} (hf : F ⊆ s.powerset) (hg : G ⊆ s.powerset) :
    (∑ a ∈ F, x^a.card)^t * (∑ b ∈ G, y^b.card) ≤
      (max (1+y) ((1+x)^t*(1+y/2^t)))^s.card := by
  simpa only [factor,weight,prod_const] using
    Decodes.weighted ht (fun _ ↦ hx) (fun _ ↦ hx') (fun _ ↦ hy) h hf hg


end TruthMines.Cancellative

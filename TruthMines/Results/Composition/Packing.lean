module

public import TruthMines.Results.Composition.Price
public import TruthMines.Results.Composition.Translation

/-!
# Packing weighted records on the suffix and controlling repeated items
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {A : Type} [Fintype A] {q a b s : ℕ} {t : ℝ}

theorem bill_bad (ht : 0 ≤ t) (f : A → Word a) (g : A → Column q b) :
    ∑ u ∈ bad s f, bill t g u ≤ loss s b (4*t) * (bad s f).card := by
  have he (u : Tuple s A) : bill t g u ≤ loss s b (4*t) := by
    have hg : variance q s ≤ 2*s := mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (by positivity))
    have hh := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) b)
    have hl : 0 ≤ ∑ i, normSq (diff g u i) :=
      sum_nonneg (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    unfold bill loss
    linarith [mul_le_mul_of_nonneg_left (show b * variance q s - ∑ i, normSq (diff g u i)
      ≤ b * (2*(s:ℝ)) by linarith) ht]
  exact (sum_le_sum (fun u _ ↦ he u)).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

theorem pack_rows (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t)
    {f : A → Word a} {g : A → Column q b} (hc : Blocks s f (expand g)) :
    energy s f ≤ labels s * partition q s t ^ b + loss s b (4*t) * (bad s f).card := by
  have hi : ∑ u ∈ simple s f, bill t g u ≤ labels s * partition q s t ^ b := by
    refine (sum_le_sum (fun u _ ↦ bill_le t g u)).trans ?_
    have hw := multiplicity (by omega) hc (payment q b t)
      (fun z ↦ prod_nonneg (fun _ _ ↦ price_nonneg _ _))
    rwa [payment_sum] at hw
  have hh := add_le_add hi (bill_bad (s := s) ht f g)
  rw [simple,bad,sum_filter_add_sum_filter_not] at hh
  exact (bill_lower hq hs ht f g).trans hh

theorem finite_blocks (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t)
    {f : A → Column q a} {g : A → Column q b} (hc : Blocks s (expand f) (expand g)) :
    (Fintype.card A : ℝ)^s ≤
      2 * labels s * partition q s t ^ b + inverseChance q s ^ a * (1 + coeff s b (4*t) ^ s) := by
  have hpre := (zero_lt_one.trans (prefix_gt hq hs)).le
  have hsuf := zero_le_one.trans (partition_ge hq hs ht)
  apply positive_root (pow_nonneg hpre _)
    (mul_nonneg (mul_nonneg (by norm_num) (labels_nonneg _)) (pow_nonneg hsuf _))
    (by unfold coeff loss; positivity)
  have he : energy s (expand f) ≤ 2 * labels s * partition q s t ^ b +
      (coeff s b (4*t) * Fintype.card A)^s := by
    have hh := absorb_bad (by omega : 1 ≤ s) (expand f)
      (by unfold loss; positivity : 0 ≤ 2 * loss s b (4*t))
    unfold coeff
    linarith [pack_rows hq hs ht hc]
  have hi := (prefix_bound hq s f).trans (mul_le_mul_of_nonneg_left he (pow_nonneg hpre _))
  rwa [← pow_mul,Nat.mul_comm s 2, ← mul_pow]

theorem finite_separation (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t)
    {f : A → Column q (a+b)} (hc : Separates (2*s) f) :
    (Fintype.card A : ℝ)^s ≤
      2 * labels s * partition q s t ^ b + inverseChance q s ^ a * (1 + coeff s b (4*t) ^ s) :=
  finite_blocks hq hs ht (blocks hc)

end TruthMines.Results.Composition

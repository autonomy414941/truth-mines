module

public import TruthMines.Results.RandomTranslateCoverage.Sample
public import TruthMines.Results.RandomTranslateCoverage.Concentration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Sampling a shift set by finite uniform labels

The label word has one coordinate for each element of B. Retain the
elements whose label belongs to a prescribed set A.
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset
open scoped BigOperators

variable {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
variable (B : Finset β) (A : Finset α)

noncomputable def indexOfSet : Fin B.card ≃ ↥B :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm

noncomputable def selected (x : Fin B.card → α) : Finset β :=
  B.filter fun b => if h : b ∈ B then x ((indexOfSet B).symm ⟨b, h⟩) ∈ A else False

omit [Fintype α] in
lemma selected_subset (x : Fin B.card → α) : selected B A x ⊆ B :=
  filter_subset _ _

omit [Fintype α] in
lemma mem_selected (x : Fin B.card → α) (i : Fin B.card) :
    (indexOfSet B i).val ∈ selected B A x ↔ x i ∈ A := by
  simp [selected, (indexOfSet B i).prop]

omit [Fintype α] in
private lemma selected_eq_iff (S : Finset β) (hS : S ⊆ B) (x : Fin B.card → α) :
    selected B A x = S ↔ ∀ i, (x i ∈ A ↔ (indexOfSet B i).val ∈ S) := by
  constructor
  · intro h i
    rw [← h, mem_selected]
  · intro h
    ext b
    by_cases hb : b ∈ B
    · obtain ⟨i, hi⟩ := (indexOfSet B).surjective ⟨b, hb⟩
      have he : (indexOfSet B i).val = b := congrArg Subtype.val hi
      rw [← he, mem_selected, h]
    · exact iff_of_false (fun hx => hb (selected_subset _ _ _ hx)) (fun hx => hb (hS hx))

/-- The probability of a specific subset under uniform labels. -/
theorem selected_count (S : Finset β) (hS : S ⊆ B) :
    (univ.filter fun x => selected B A x = S).card =
      A.card ^ S.card * (Fintype.card α - A.card) ^ (B \ S).card := by
  let G (b : β) := if b ∈ S then A else Aᶜ
  have he : (univ.filter fun x => selected B A x = S) =
      Fintype.piFinset (fun i => G (indexOfSet B i).val) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, selected_eq_iff B A S hS, Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    by_cases h : (indexOfSet B i).val ∈ S <;> simp [h, G]
  rw [he, Fintype.card_piFinset, (indexOfSet B).prod_comp (fun b => (G b.val).card),
    prod_coe_sort B (fun b => (G b).card)]
  simp only [G, apply_ite Finset.card, card_compl]
  rw [prod_ite (fun _ => A.card) (fun _ => Fintype.card α - A.card),
    filter_mem_eq_of_subset hS, filter_notMem_eq_sdiff, prod_const, prod_const]

variable [Nonempty α]

theorem selected_expect (f : Finset β → ℂ) :
    (𝔼 x, f (selected B A x)) =
      ∑ S ∈ B.powerset, (subsetMass B S (A.card / (Fintype.card α : ℝ)) : ℂ) * f S := by
  have hm (x : Fin B.card → α) (_ : x ∈ univ) : selected B A x ∈ B.powerset :=
    mem_powerset.mpr (selected_subset _ _ _)
  rw [expect_eq_sum_div_card, ← sum_fiberwise_of_maps_to hm, sum_div]
  refine sum_congr rfl fun S hS => ?_
  have h := mem_powerset.mp hS
  have hs : ∑ x ∈ univ.filter (fun x => selected B A x = S), f (selected B A x) =
      ∑ _x ∈ univ.filter (fun x => selected B A x = S), f S :=
    sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
  rw [hs, sum_const, nsmul_eq_mul, selected_count B A S h, card_univ, Fintype.card_fun,
    Fintype.card_fin, subsetMass]
  have hc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  push_cast [Nat.cast_sub (card_le_univ A)]
  rw [show 1 - A.card / (Fintype.card α : ℂ) =
    (Fintype.card α - (A.card : ℂ)) / Fintype.card α by field_simp, div_pow, div_pow,
    div_mul_div_comm, ← pow_add, show S.card + (B \ S).card = B.card by
      rw [card_sdiff_of_subset h, Nat.add_sub_of_le (card_le_card h)]]
  ring

lemma expected_size :
    (𝔼 x, ((selected B A x).card : ℝ)) = B.card * (A.card / (Fintype.card α : ℝ)) := by
  let f (a : α) : ℝ := if a ∈ A then 1 else 0
  have he (x : Fin B.card → α) : ((selected B A x).card : ℝ) = ∑ i, f (x i) := by
    have hu := (indexOfSet B).sum_comp (fun b => if b.val ∈ selected B A x then (1 : ℝ) else 0)
    rw [sum_coe_sort B (fun b => if b ∈ selected B A x then (1 : ℝ) else 0)] at hu
    simp only [mem_selected, sum_boole, filter_mem_eq_of_subset (selected_subset _ _ _)] at hu
    simpa [f, sum_boole] using hu.symm
  simp_rw [he]
  rw [expect_word_sum, expect_eq_sum_div_card]
  simp [f]

/-- At most half the labelings produce samples above twice the expected size. -/
theorem oversized_count {T t : ℝ} (hT : B.card ≤ T) (hT' : 0 < T)
    (ht : 0 < t) (ha : A.card / (Fintype.card α : ℝ) = t) :
    ((univ.filter fun x => 2 * t * T < (selected B A x).card).card : ℝ) ≤
      (Fintype.card α : ℝ) ^ B.card / 2 := by
  let D := univ.filter fun x => 2 * t * T < (selected B A x).card
  have hs : (D.card : ℝ) * (2 * t * T) ≤ ∑ x, ((selected B A x).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ D) (fun _ _ _ => by positivity))
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2.le
  have he := expected_size B A
  rw [ha, expect_eq_sum_div_card, div_eq_iff (by exact_mod_cast
    (card_pos.mpr (univ_nonempty : (univ : Finset (Fin B.card → α)).Nonempty)).ne'),
    card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at he
  rw [he] at hs
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT ht.le)
    (show 0 ≤ (Fintype.card α : ℝ) ^ B.card by positivity)
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < 2 * t * T)).mp
  change (D.card : ℝ) * _ ≤ _
  linarith only [hs, hb]

omit [Fintype α] [Nonempty α] in
lemma selected_change (x y : Fin B.card → α) (i : Fin B.card)
    (hxy : ∀ j, j ≠ i → x j = y j) :
    let b := (indexOfSet B i).val
    selected B A x = selected B A y ∨
    selected B A x = insert b (selected B A y) ∨
    selected B A y = insert b (selected B A x) := by
  intro b
  have hs : (selected B A x).erase b = (selected B A y).erase b := by
    ext a
    by_cases hab : a = b
    · simp [hab]
    by_cases h : a ∈ B
    · obtain ⟨j, hj⟩ := (indexOfSet B).surjective ⟨a, h⟩
      have he : (indexOfSet B j).val = a := congrArg Subtype.val hj
      have hji : j ≠ i := fun hi => hab (he.symm.trans (congrArg (fun t => (indexOfSet B t).val) hi))
      rw [← he]
      simp only [mem_erase, mem_selected, hxy j hji]
    · simp [selected, h]
  by_cases hx : b ∈ selected B A x
  · have hh := congrArg (insert b) hs
    rw [insert_erase hx, insert_erase_eq_insert] at hh
    exact .inr (.inl hh)
  rw [erase_eq_of_notMem hx] at hs
  by_cases hy : b ∈ selected B A y
  · exact .inr (.inr (by rw [hs, insert_erase hy]))
  · rw [erase_eq_of_notMem hy] at hs
    exact .inl hs

end TruthMines.Results.RandomTranslateCoverage

module

public import TruthMines.Results.ErasureGap.Masks

/-!
# Summing the price of all pairs of exceptional sets
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

variable {I : Type} [Fintype I]

private theorem choices (f g : I → ℝ) :
    (∑ m : Finset I, ∏ i, if i ∈ m then f i else g i) = ∏ i, (f i+g i) := by
  rw [prod_add,powerset_univ]
  apply sum_congr rfl
  intro m _
  rw [prod_ite f g,filter_mem_eq_inter,univ_inter]
  have he : univ.filter (fun i ↦ i ∉ m) = univ \ m := by ext; simp
  rw [he]

private theorem price_indicator (m : Finset I) (z : ℝ) :
    (∏ i, if i ∈ m then z else (1:ℝ)) = z^m.card := by
  rw [prod_ite_mem univ m (fun _ ↦ z),univ_inter,prod_const]

private theorem price_entry (u v : Finset I) (z : ℝ) :
    8^(u ∩ v).card * binaryPrice ^ (u ∪ v)ᶜ.card * (z^u.card * z^v.card) =
    ∏ i, if i ∈ v then (if i ∈ u then 8*z^2 else z) else
      (if i ∈ u then z else binaryPrice) := by
  rw [← price_indicator,← price_indicator,← price_indicator,← price_indicator,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> simp [hu,hv,sq]

theorem price_sum (I : Type) [Fintype I] (z : ℝ) :
    (∑ u : Finset I, ∑ v : Finset I,
      8^(u ∩ v).card * binaryPrice ^ (u ∪ v)ᶜ.card * (z^u.card * z^v.card)) =
      (binaryPrice + 2*z + 8*z^2) ^ Fintype.card I := by
  trans ∑ u : Finset I, ∏ i, if i ∈ u then 8*z^2+z else z+binaryPrice
  · apply sum_congr rfl
    intro u _
    simp only [price_entry]
    rw [choices (fun i ↦ if i ∈ u then 8*z^2 else z) (fun i ↦ if i ∈ u then z else binaryPrice)]
    apply prod_congr rfl
    intro i _
    split <;> rfl
  rw [choices (fun _ ↦ 8*z^2+z) (fun _ ↦ z+binaryPrice),prod_const,card_univ]
  ring

end TruthMines.Results.ErasureGap

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.TwoCutNeutralTuples
import Mathlib.Tactic.Positivity

/-!
# Nonnegative scalar weights of aggregate-neutral cut tuples

The signs on the two opposite cuts are allowed to disagree, and either
off-diagonal block may vanish on arbitrary spin or noncrossing
coordinates. Equal minor sizes and aggregate holonomy neutrality force
an even power on each of the two cut coefficients separately.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A crossing coefficient is zero outside its own supported
coordinates, and is the signed common coefficient on the two cuts. -/
def signedCrossingCoefficient (r : ℝ) (cut enabled : ι → Bool) (i : ι) : ℝ :=
  if enabled i then (if cut i then r else -r) else 0

/-- Frequency one on the first cut and zero on the second; the
common temporal half angle cancels since the minor sizes agree. -/
def firstCutFrequency (cut : ι → Bool) (i : ι) : ℤ :=
  if cut i then 1 else 0

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_firstCutFrequency (cut : ι → Bool) (s : Finset ι) :
    (∑ i ∈ s, firstCutFrequency cut i) =
      ((s.filter fun i ↦ cut i = true).card : ℤ) := by
  simp [firstCutFrequency]

/-- The total number of selected positions on the first cut. -/
def firstCutCount {M : ℕ} (cut : ι → Bool) (s : Fin M → Finset ι) : ℕ :=
  ∑ a, ((s a).filter fun i ↦ cut i = true).card

/-- The total number of selected positions on the opposite cut. -/
def secondCutCount {M : ℕ} (cut : ι → Bool) (s : Fin M → Finset ι) : ℕ :=
  ∑ a, ((s a).filter fun i ↦ ¬ cut i = true).card

omit [Fintype ι] [DecidableEq ι] in
private theorem cutCount_sum {M : ℕ} (cut : ι → Bool) (s : Fin M → Finset ι) :
    firstCutCount cut s + secondCutCount cut s = ∑ a, (s a).card := by
  unfold firstCutCount secondCutCount
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.card_filter_add_card_filter_not (s := s a) _

omit [DecidableEq ι] in
/-- Aggregate angle neutrality is equivalent to equal endpoint count
on the first cut. -/
theorem aggregateCharge_firstCut (M : ℕ) (cut : ι → Bool)
    (t : Fin M → CutMinorIndex ι) :
    aggregateCharge M (firstCutFrequency cut) t = 0 ↔
      firstCutCount cut (fun a ↦ (t a).leftRows) =
        firstCutCount cut (fun a ↦ (t a).rightRows) := by
  unfold aggregateCharge CutMinorIndex.charge firstCutCount
  simp only [sum_firstCutFrequency, Finset.sum_sub_distrib, ← Nat.cast_sum]
  exact sub_eq_zero.trans Int.natCast_inj

omit [DecidableEq ι] in
/-- The opposite cut is balanced as well, since the total row and
column counts agree for each flavor. -/
theorem aggregateCharge_secondCut (M : ℕ) (cut : ι → Bool)
    (t : Fin M → CutMinorIndex ι) (ht : aggregateCharge M (firstCutFrequency cut) t = 0) :
    secondCutCount cut (fun a ↦ (t a).leftRows) =
      secondCutCount cut (fun a ↦ (t a).rightRows) := by
  have h₁ := (aggregateCharge_firstCut M cut t).mp ht
  have h₂ : (∑ a : Fin M, (t a).leftRows.card) = ∑ a : Fin M, (t a).rightRows.card :=
    Finset.sum_congr rfl fun a _ ↦ (t a).card_eq
  rw [← cutCount_sum cut (fun a ↦ (t a).leftRows),
    ← cutCount_sum cut (fun a ↦ (t a).rightRows), h₁] at h₂
  exact Nat.add_left_cancel h₂

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_signedCut {M : ℕ} (r : ℝ) (cut enabled : ι → Bool)
    (s : Fin M → Finset ι) (hs : ∀ a i, i ∈ s a → enabled i = true) :
    (∏ a : Fin M, ∏ i ∈ s a, signedCrossingCoefficient r cut enabled i) =
      r ^ firstCutCount cut s * (-r) ^ secondCutCount cut s := by
  have h (a : Fin M) :
      (∏ i ∈ s a, signedCrossingCoefficient r cut enabled i) =
        r ^ ((s a).filter fun i ↦ cut i = true).card *
        (-r) ^ ((s a).filter fun i ↦ ¬ cut i = true).card := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s a) (fun i ↦ cut i = true)]
    congr 1
    · calc
        _ = ∏ i ∈ (s a).filter (fun i ↦ cut i = true), r := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          obtain ⟨hmem, hcut⟩ := Finset.mem_filter.mp hi
          simp [signedCrossingCoefficient, hs a i hmem, hcut]
        _ = _ := Finset.prod_const _
    · calc
        _ = ∏ i ∈ (s a).filter (fun i ↦ ¬ cut i = true), -r := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          obtain ⟨hmem, hcut⟩ := Finset.mem_filter.mp hi
          simp [signedCrossingCoefficient, hs a i hmem, hcut]
        _ = _ := Finset.prod_const _
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, firstCutCount, secondCutCount]

/-- The exact real scalar part of the preserved multi-flavor minor
tuple. The upper and lower crossing support can differ. -/
def aggregateCutScalar (M : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (t : Fin M → CutMinorIndex ι) : ℝ :=
  ∏ a : Fin M,
    (∏ i ∈ (t a).leftRows, signedCrossingCoefficient r cut leftEnabled i) *
      (∏ j ∈ (t a).rightRows, signedCrossingCoefficient r cut rightEnabled j)

/-- The sign of either hopping parameter is immaterial: every
aggregate-neutral tuple has a nonnegative real crossing weight. -/
theorem aggregateCutScalar_nonneg (M : ℕ) (r : ℝ) (cut leftEnabled rightEnabled : ι → Bool)
    (t : Fin M → CutMinorIndex ι) (ht : aggregateCharge M (firstCutFrequency cut) t = 0) :
    0 ≤ aggregateCutScalar M r cut leftEnabled rightEnabled t := by
  unfold aggregateCutScalar
  rw [Finset.prod_mul_distrib]
  by_cases hleft : ∀ a i, i ∈ (t a).leftRows → leftEnabled i = true
  · by_cases hright : ∀ a i, i ∈ (t a).rightRows → rightEnabled i = true
    · rw [prod_signedCut r cut leftEnabled _ hleft, prod_signedCut r cut rightEnabled _ hright,
        (aggregateCharge_firstCut M cut t).mp ht, aggregateCharge_secondCut M cut t ht]
      exact mul_self_nonneg _
    · push Not at hright
      obtain ⟨a, i, hi, hnot⟩ := hright
      have hz : (∏ j ∈ (t a).rightRows, signedCrossingCoefficient r cut rightEnabled j) = 0 :=
        Finset.prod_eq_zero hi (by simp [signedCrossingCoefficient, hnot])
      have hz' : (∏ b : Fin M, ∏ j ∈ (t b).rightRows,
          signedCrossingCoefficient r cut rightEnabled j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ a) hz
      rw [hz', mul_zero]
  · push Not at hleft
    obtain ⟨a, i, hi, hnot⟩ := hleft
    have hz : (∏ j ∈ (t a).leftRows, signedCrossingCoefficient r cut leftEnabled j) = 0 :=
      Finset.prod_eq_zero hi (by simp [signedCrossingCoefficient, hnot])
    have hz' : (∏ b : Fin M, ∏ j ∈ (t b).leftRows,
        signedCrossingCoefficient r cut leftEnabled j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) hz
    rw [hz', zero_mul]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening

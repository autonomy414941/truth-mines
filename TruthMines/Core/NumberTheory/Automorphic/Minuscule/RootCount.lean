/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
import Mathlib.Data.Finset.Prod

/-!
# The minuscule modulus compensation

The independent residue coordinates count the positive roots from a
uniformizer column to an ordinary column. Their number and the Borel
half-modulus combine to leave only the number of chosen columns.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

/-- Positive roots for the fixed upper Borel, indexed by their endpoints. -/
def positiveRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The free entries of the upper triangular minuscule representatives:
row index with a uniformizer, higher column index without one. -/
def minusculeFreePositions {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (positiveRootPairs n).filter fun p => p.1 ∈ I ∧ p.2 ∉ I

private def minusculeReversePositions {n : ℕ} (I : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (positiveRootPairs n).filter fun p => p.1 ∉ I ∧ p.2 ∈ I

private theorem minuscule_cross_card {n : ℕ} (I : Finset (Fin n)) :
    (minusculeFreePositions I).card + (minusculeReversePositions I).card =
      I.card * (n-I.card) := by
  classical
  let P : Finset (Fin n × Fin n) := I.product Iᶜ
  let h (p : Fin n × Fin n) : Prop := p.1 < p.2
  have hPart := Finset.card_filter_add_card_filter_not (s := P) h
  have hOne : P.filter h = minusculeFreePositions I := by
    ext p
    simp [P, h, minusculeFreePositions, positiveRootPairs, and_comm]
  have hTwo : (P.filter fun p => ¬h p).image Prod.swap = minusculeReversePositions I := by
    ext p
    rcases p with ⟨i,j⟩
    constructor
    · rintro hw
      obtain ⟨⟨a,b⟩,hab,heq⟩ := Finset.mem_image.mp hw
      change (b,a) = (i,j) at heq
      rcases Prod.mk.inj heq with ⟨rfl,rfl⟩
      have hx : a ∈ I ∧ b ∉ I ∧ ¬a < b := by
        simpa [P,h,and_assoc] using hab
      have hne : b ≠ a := fun e => hx.2.1 (by simpa [e] using hx.1)
      have hlt : b < a := lt_of_le_of_ne (le_of_not_gt hx.2.2) hne
      simp [minusculeReversePositions,positiveRootPairs,hlt,hx.1,hx.2.1]
    · intro hw
      have hx : i < j ∧ i ∉ I ∧ j ∈ I :=
        by simpa [minusculeReversePositions,positiveRootPairs] using hw
      refine Finset.mem_image.mpr ⟨(j,i), ?_,rfl⟩
      simpa [P,h] using And.intro (And.intro hx.2.2 hx.2.1) (not_lt_of_ge hx.1.le)
  have hTwo' := congrArg Finset.card hTwo
  rw [Finset.card_image_of_injective _ Prod.swap_injective] at hTwo'
  rw [hOne,hTwo'] at hPart
  simpa [P, Finset.card_product, Finset.card_compl] using hPart

private theorem prod_zpow_const {A : Type*} (s : Finset A) (c : ℂˣ) (f : A → ℤ) :
    (∏ x ∈ s, c ^ f x) = c ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [ha, ih, zpow_add]

private theorem minuscule_root_exponent {n : ℕ} (I : Finset (Fin n)) :
    (∑ p ∈ positiveRootPairs n, (((if p.2 ∈ I then 1 else 0) : ℤ) -
      (if p.1 ∈ I then 1 else 0))) =
      (minusculeReversePositions I).card - (minusculeFreePositions I).card := by
  have h (p : Fin n × Fin n) : ((if p.2 ∈ I then 1 else 0) : ℤ) -
      (if p.1 ∈ I then 1 else 0) =
      (if p.1 ∉ I ∧ p.2 ∈ I then 1 else 0) - (if p.1 ∈ I ∧ p.2 ∉ I then 1 else 0) := by
    by_cases h₁ : p.1 ∈ I <;> by_cases h₂ : p.2 ∈ I <;> simp [h₁,h₂]
  simp only [h, Finset.sum_sub_distrib]
  congr 1
  · rw [← Finset.sum_filter]
    simp [minusculeReversePositions]
  · rw [← Finset.sum_filter]
    simp [minusculeFreePositions]

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Multiply by the residue-coordinate multiplicity, written as an even
power of the fixed square root of the residue cardinality. The complete
cell contribution then has the same modulus for every pivot pattern. -/
theorem minuscule_normalizedCharacter_compensation (v : Arith.FinPlace K)
    (α : Fin n → ℂˣ) (I : Finset (Fin n))
    (b : upperBorel (F := (Arith.Place.fin v).Completion) n)
    (hb : ∀ i, v.ord (upperBorelDiagonal n b i) = if i ∈ I then 1 else 0) :
    (residueCardSqrt v) ^ (2*(minusculeFreePositions I).card) *
      normalizedUnramifiedCharacter v α b =
    (residueCardSqrt v) ^ (I.card*(n-I.card)) * ∏ i ∈ I, α i := by
  let q := residueCardSqrt v
  have hχ : unramifiedBorelCharacter v α b = ∏ i ∈ I, α i := by
    change (∏ i, α i ^ (v.ord (upperBorelDiagonal n b i))) = _
    simp only [hb]
    calc
      _ = ∏ i, if i ∈ I then α i else 1 := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ I <;> simp [hi]
      _ = ∏ i ∈ (Finset.univ : Finset (Fin n)).filter (fun j => j ∈ I), α i :=
        (Finset.prod_filter _ _).symm
      _ = _ := by simp
  have hδ : borelHalfModulus v n b =
      q ^ ((minusculeReversePositions I).card - (minusculeFreePositions I).card : ℤ) := by
    change (∏ p ∈ positiveRootPairs n, q ^
      (v.ord (upperBorelDiagonal n b p.2) - v.ord (upperBorelDiagonal n b p.1))) = _
    rw [prod_zpow_const]
    simp only [hb, minuscule_root_exponent]
  have hsum : ((2*(minusculeFreePositions I).card : ℕ) : ℤ) +
      ((minusculeReversePositions I).card - (minusculeFreePositions I).card : ℤ) =
      (I.card*(n-I.card) : ℕ) := by
    have h := congrArg (fun i : ℕ => (i : ℤ)) (minuscule_cross_card I)
    simp only [Nat.cast_add] at h ⊢
    push_cast
    omega
  change q ^ (2*(minusculeFreePositions I).card) *
    (unramifiedBorelCharacter v α b * borelHalfModulus v n b) =
    q ^ (I.card*(n-I.card)) * ∏ i ∈ I, α i
  rw [hχ, hδ]
  calc
    _ = (q ^ (2*(minusculeFreePositions I).card) *
        q ^ ((minusculeReversePositions I).card - (minusculeFreePositions I).card : ℤ)) *
        ∏ i ∈ I, α i := by ac_rfl
    _ = _ := by
      rw [← zpow_natCast, ← zpow_add, hsum, zpow_natCast]

end

end TruthMines.Core.NumberTheory.Automorphic

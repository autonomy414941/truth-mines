/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.RootMatrices
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas

/-!
# The change in the inducing modulus under a simple reflection

Swapping adjacent indices reverses exactly one positive root. Keeping this identity
as an actual sum over positive roots gives both the large-cell value and the Haar
Jacobian needed for covariance of the intertwining integral.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining

open Matrix
open TruthMines.Core.NumberTheory.Arith

noncomputable section

variable {n : ℕ} {i j : Fin n}

/-- Simple roots in the usual ordering of the basis of the standard representation. -/
abbrev IsSimpleRoot (i j : Fin n) : Prop := i.val + 1 = j.val

theorem IsSimpleRoot.lt (h : IsSimpleRoot i j) : i < j := by
  change i.val < j.val
  omega

private theorem left_lt_iff_adjacent (h : IsSimpleRoot i j) {b : Fin n} (hb : b ≠ j) :
    j < b ↔ i < b := by
  have h₁ : b.val ≠ j.val := fun he => hb (Fin.ext he)
  change i.val + 1 = j.val at h
  change j.val < b.val ↔ i.val < b.val
  omega

private theorem right_lt_iff_adjacent (h : IsSimpleRoot i j) {a : Fin n} (ha : a ≠ i) :
    a < j ↔ a < i := by
  have h₁ : a.val ≠ i.val := fun he => ha (Fin.ext he)
  change i.val + 1 = j.val at h
  change a.val < j.val ↔ a.val < i.val
  omega

theorem swap_lt_iff (h : IsSimpleRoot i j) (a b : Fin n) :
    Equiv.swap i j a < Equiv.swap i j b ↔
      (a < b ∧ (a,b) ≠ (i,j)) ∨ (a,b) = (j,i) := by
  have hij := h.lt
  by_cases hai : a = i
  · subst a
    by_cases hbi : b = i
    · subst b
      simp [Prod.mk.injEq, hij.ne]
    · by_cases hbj : b = j
      · subst b
        simp [Prod.mk.injEq, hij.ne, hij.not_gt]
      · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hbj,
          left_lt_iff_adjacent h hbj]
        simp [Prod.mk.injEq, hij.ne, hbj]
  · by_cases haj : a = j
    · subst a
      by_cases hbi : b = i
      · subst b
        simp [Prod.mk.injEq, hij]
      · by_cases hbj : b = j
        · subst b
          simp [Prod.mk.injEq, hij.ne']
        · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj,
            ← left_lt_iff_adjacent h hbj]
          simp [Prod.mk.injEq, hij.ne', hbi]
    · by_cases hbi : b = i
      · subst b
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hai haj,
          right_lt_iff_adjacent h hai]
        simp [Prod.mk.injEq, hai, haj]
      · by_cases hbj : b = j
        · subst b
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hai haj,
            ← right_lt_iff_adjacent h hai]
          simp [Prod.mk.injEq, hai, haj]
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_of_ne_of_ne hbi hbj]
          simp [Prod.mk.injEq, hai, haj]

private def positivePairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private theorem swapPair_mem_erase (h : IsSimpleRoot i j) (p : Fin n × Fin n) :
    (Equiv.swap i j p.1, Equiv.swap i j p.2) ∈ (positivePairs n).erase (i,j) ↔
      p ∈ (positivePairs n).erase (i,j) := by
  rcases p with ⟨a,b⟩
  have he : (Equiv.swap i j a, Equiv.swap i j b) = (i,j) ↔ (a,b) = (j,i) := by
    constructor
    · intro hh
      apply Prod.ext
      · apply (Equiv.swap i j).injective
        simpa only [Equiv.swap_apply_right] using congrArg Prod.fst hh
      · apply (Equiv.swap i j).injective
        simpa only [Equiv.swap_apply_left] using congrArg Prod.snd hh
    · intro hh
      rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
      simp
  simp only [positivePairs, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
    true_and, swap_lt_iff h]
  simp only [ne_eq, he]
  have hn : a < b → (a,b) ≠ (j,i) := by
    intro hab hEq
    rcases Prod.mk.inj hEq with ⟨rfl,rfl⟩
    exact h.lt.not_gt hab
  tauto

private def rootOrderSum (ℓ : Fin n → ℤ) : ℤ :=
  ∑ p ∈ positivePairs n, (ℓ p.2 - ℓ p.1)

private theorem rootOrderSum_swap (h : IsSimpleRoot i j) (ℓ : Fin n → ℤ) :
    rootOrderSum ℓ = rootOrderSum (ℓ ∘ Equiv.swap i j) + 2 * (ℓ j - ℓ i) := by
  let S := positivePairs n
  let s := Equiv.swap i j
  have hs : (i,j) ∈ S := by simpa [S, positivePairs] using h.lt
  have hsum : ∑ p ∈ S.erase (i,j), (ℓ (s p.2) - ℓ (s p.1)) =
      ∑ p ∈ S.erase (i,j), (ℓ p.2 - ℓ p.1) := by
    let e : (Fin n × Fin n) ≃ Fin n × Fin n := Equiv.prodCongr s s
    exact Finset.sum_equiv e (fun p => (swapPair_mem_erase h p).symm) (fun _ _ => rfl)
  have h₁ := Finset.sum_erase_add (s := S) (f := fun p => ℓ p.2 - ℓ p.1) hs
  have h₂ := Finset.sum_erase_add (s := S) (f := fun p => ℓ (s p.2) - ℓ (s p.1)) hs
  change (∑ p ∈ S.erase (i,j), (ℓ p.2 - ℓ p.1)) + (ℓ j - ℓ i) = rootOrderSum ℓ at h₁
  change (∑ p ∈ S.erase (i,j), (ℓ (s p.2) - ℓ (s p.1))) + (ℓ (s j) - ℓ (s i)) =
    rootOrderSum (ℓ ∘ s) at h₂
  rw [hsum] at h₂
  simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] at h₂
  omega

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)
local notation "Fv" => Place.Completion (Place.fin v)

private theorem borelHalfModulus_eq_zpow (b : upperBorel (F := Fv) n) :
    borelHalfModulus v n b = residueCardSqrt v ^ rootOrderSum
      (fun k => v.ord (upperBorelDiagonal n b k)) := by
  change (∏ p ∈ positivePairs n, residueCardSqrt v ^
    (v.ord (upperBorelDiagonal n b p.2) - v.ord (upperBorelDiagonal n b p.1))) = _
  rw [rootOrderSum]
  generalize positivePairs n = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp hT =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, hT, zpow_add]

theorem normalizedUnramifiedCharacter_eq_of_diagonal_eq (α : Fin n → ℂˣ)
    (b c : upperBorel (F := Fv) n) (he : upperBorelDiagonal n b = upperBorelDiagonal n c) :
    normalizedUnramifiedCharacter v α b = normalizedUnramifiedCharacter v α c := by
  have hχ : unramifiedBorelCharacter v α b = unramifiedBorelCharacter v α c := by
    change (∏ k, α k ^ v.ord (upperBorelDiagonal n b k)) =
      ∏ k, α k ^ v.ord (upperBorelDiagonal n c k)
    rw [he]
  have hδ : borelHalfModulus v n b = borelHalfModulus v n c := by
    rw [borelHalfModulus_eq_zpow, borelHalfModulus_eq_zpow, he]
  change unramifiedBorelCharacter v α b * borelHalfModulus v n b =
    unramifiedBorelCharacter v α c * borelHalfModulus v n c
  rw [hχ,hδ]

/-- Relative half modulus for a simple reflection, independent of the upper
entries of the Borel matrices. -/
theorem borelHalfModulus_eq_swap_mul (h : IsSimpleRoot i j)
    (b c : upperBorel (F := Fv) n)
    (hc : upperBorelDiagonal n c = upperBorelDiagonal n b ∘ Equiv.swap i j) :
    borelHalfModulus v n b = borelHalfModulus v n c * residueCardSqrt v ^
      (2 * (v.ord (upperBorelDiagonal n b j) - v.ord (upperBorelDiagonal n b i))) := by
  rw [borelHalfModulus_eq_zpow, borelHalfModulus_eq_zpow, hc, ← zpow_add]
  congr 1
  exact rootOrderSum_swap h _

theorem rankOneDiagonal_order (x : Fvˣ) (k : Fin n) :
    v.ord (rankOneDiagonal i j x k) =
      if k = i then -v.ord x else if k = j then v.ord x else 0 := by
  unfold rankOneDiagonal
  split
  · have he : v.ord (-x⁻¹) = v.ord x⁻¹ := by
      rw [v.ord_eq_iff, Units.val_neg, norm_neg, v.norm_eq]
    rw [he, v.ord_inv]
  · split <;> simp

theorem borelHalfModulus_rankOneDiagonal (h : IsSimpleRoot i j) (x : Fvˣ) :
    (borelHalfModulus v n (diagonalInBorel (rankOneDiagonal i j x)) : ℂ) =
      (v.asIdeal.absNorm : ℂ) ^ (v.ord x) := by
  let ℓ := fun k => v.ord (rankOneDiagonal i j x k)
  have hi : ℓ i = -v.ord x := by
    simp [ℓ, rankOneDiagonal_order]
  have hj : ℓ j = v.ord x := by
    simp [ℓ, rankOneDiagonal_order, h.lt.ne']
  have hs : ℓ ∘ Equiv.swap i j = -ℓ := by
    funext k
    simp only [Function.comp_apply, Pi.neg_apply]
    by_cases hk : k = i
    · subst k
      simp [hi, hj]
    · by_cases hk' : k = j
      · subst k
        simp [hi, hj]
      · rw [Equiv.swap_apply_of_ne_of_ne hk hk', show ℓ k = 0 by
          simp [ℓ, rankOneDiagonal_order, hk, hk']]
        simp
  have hn : rootOrderSum (-ℓ) = -rootOrderSum ℓ := by
    unfold rootOrderSum
    simp only [Pi.neg_apply, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hsum := rootOrderSum_swap h ℓ
  rw [hs, hn, hi, hj] at hsum
  have he : rootOrderSum ℓ = 2 * v.ord x := by omega
  rw [borelHalfModulus_eq_zpow]
  simp only [upperBorelDiagonal_diagonalInBorel, Units.val_zpow_eq_zpow_val]
  change (residueCardSqrt v : ℂ) ^ rootOrderSum ℓ = _
  rw [he, zpow_mul, zpow_ofNat, residueCardSqrt_sq]

theorem unramifiedBorelCharacter_rankOneDiagonal (h : i < j) (α : Fin n → ℂˣ) (x : Fvˣ) :
    unramifiedBorelCharacter v α (diagonalInBorel (rankOneDiagonal i j x)) =
      (α i / α j) ^ (-v.ord x) := by
  change (∏ k, α k ^ v.ord
    (upperBorelDiagonal n (diagonalInBorel (rankOneDiagonal i j x)) k)) = _
  simp only [upperBorelDiagonal_diagonalInBorel, rankOneDiagonal_order]
  have he : ∀ k, α k ^ (if k = i then -v.ord x else if k = j then v.ord x else 0) =
      (if k = i then α i ^ (-v.ord x) else 1) * (if k = j then α j ^ v.ord x else 1) := by
    intro k
    by_cases hk : k = i <;> by_cases hk' : k = j <;>
      simp_all [h.ne]
  simp only [he, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  rw [div_zpow, zpow_neg (α j), div_inv_eq_mul]

/-- The simple-root twist permutes the inducing parameters, not the field indices. -/
def weylTwist (w : Equiv.Perm (Fin n)) (α : Fin n → ℂˣ) : Fin n → ℂˣ :=
  α ∘ w.symm

theorem unramifiedBorelCharacter_eq_weylTwist (w : Equiv.Perm (Fin n))
    (α : Fin n → ℂˣ) (b c : upperBorel (F := Fv) n)
    (hc : upperBorelDiagonal n c = upperBorelDiagonal n b ∘ w) :
    unramifiedBorelCharacter v α c = unramifiedBorelCharacter v (weylTwist w α) b := by
  change (∏ k, α k ^ v.ord (upperBorelDiagonal n c k)) =
    ∏ k, α (w.symm k) ^ v.ord (upperBorelDiagonal n b k)
  rw [hc]
  exact Fintype.prod_equiv w
    (fun k => α k ^ v.ord (upperBorelDiagonal n b (w k)))
    (fun k => α (w.symm k) ^ v.ord (upperBorelDiagonal n b k))
    (by intro k; simp)

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining

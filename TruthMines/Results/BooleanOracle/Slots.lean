-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Queries

/-!
# Two existential slots encode one answer

False has two encodings. The choice is based on the probability of false
in the reference after independent resampling of all earlier hidden locations.
A dropped slot is hidden when its mark could otherwise be anticipated.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

/-- The slots are indexed by false for C and true for D. -/
def refSlot (b q : Bool) : Bool := if q then !b else true

def variantSlot (a : Bool) (u δ : ℝ) (q : Bool) : Bool :=
  if a then !q else decide (1 - δ ≤ u)

def hideSlot (a : Bool) (u δ : ℝ) (q : Bool) : Bool :=
  if q then !(variantSlot a u δ true) && decide (δ < u)
  else !(variantSlot a u δ false)

lemma variant_decodes (a : Bool) (u δ : ℝ) :
    (variantSlot a u δ false && !variantSlot a u δ true) = a := by
  cases a <;> simp [variantSlot]

lemma reference_decodes (a : Bool) :
    (refSlot a false && !refSlot a true) = a := by simp [refSlot]

lemma hidden_empty {a q : Bool} {u δ : ℝ} (h : hideSlot a u δ q = true) :
    variantSlot a u δ q = false := by
  cases q <;> simp [hideSlot] at h
  · exact h
  · exact h.1

variable {a b q : Bool} {u δ : ℝ}

lemma stable_slots (h : |u - yes (!a)| ≤ δ) (q : Bool) :
    variantSlot a u δ q = refSlot a q ∧ hideSlot a u δ q = false := by
  rcases abs_le.mp h with ⟨hl,hu⟩
  cases a
  · simp only [Bool.not_false, yes_true] at hl
    have he : 1 - δ ≤ u := by linarith
    cases q <;> simp [variantSlot, refSlot, hideSlot, he]
  · simp only [Bool.not_true, yes_false, sub_zero] at hu
    cases q <;> simp [variantSlot, refSlot, hideSlot, not_lt.mpr hu]

lemma slot_charge (a b q : Bool) (u : ℝ) (hd : 0 < δ) :
    yes (hideSlot a u δ q) ≤ miss b a + |u - yes (!b)| / δ ∧
    miss (refSlot b q) (variantSlot a u δ q) ≤ miss b a + |u - yes (!b)| / δ := by
  have hp : 0 ≤ |u - yes (!b)| / δ := by positivity
  have hcost : 0 ≤ miss b a + |u - yes (!b)| / δ := add_nonneg (miss_nonneg _ _) hp
  by_cases h : b = a ∧ |u - yes (!b)| ≤ δ
  · obtain ⟨rfl, hg⟩ := h
    rw [(stable_slots hg q).1, (stable_slots hg q).2, miss_same, yes_false]
    simpa only [miss_same] using And.intro hcost hcost
  · have h1 : 1 ≤ miss b a + |u - yes (!b)| / δ := by
      by_cases hne : b = a
      · have hh : δ ≤ |u - yes (!b)| := le_of_not_ge (fun ht ↦ h ⟨hne, ht⟩)
        exact le_add_of_nonneg_of_le (miss_nonneg _ _) ((one_le_div hd).mpr hh)
      · rw [miss, ite_eq_right hne]
        exact le_add_of_nonneg_right hp
    refine ⟨(yes_range _).2.trans h1, le_trans ?_ h1⟩
    unfold miss
    split <;> norm_num

lemma miss_and (a b t : Bool) : miss (a && t) (b && t) ≤ miss a b := by
  cases t <;> simp [miss_nonneg]

lemma miss_fault (b t : Bool) : miss false (b && t) ≤ yes t := by
  cases b <;> cases t <;> norm_num [miss]

section SlotRisk

variable {Y : Type*} [Fintype Y] [Nonempty Y]

/-- A slot is compared at one arbitrary address. If hidden, the location
is resampled. Otherwise both sides use the same location. -/
theorem slot_risk (a q c : Bool) (out fresh : Y → Bool)
    (hu : u = 𝔼 y, yes (!(out y))) (hd : 0 ≤ δ)
    (hf : (𝔼 y, yes (fresh y)) ≤ δ) :
    (𝔼 y, miss (variantSlot a u δ q && c)
      (refSlot (out y) q && if hideSlot a u δ q then fresh y else c)) ≤ δ := by
  by_cases h : hideSlot a u δ q = true
  · simp only [hidden_empty h, Bool.false_and, h, ite_true]
    exact (expect_le_expect fun y _ ↦ miss_fault _ _).trans hf
  · simp only [h]
    refine le_trans (expect_le_expect (g := fun y ↦ miss (variantSlot a u δ q)
      (refSlot (out y) q)) (fun y _ ↦ miss_and _ _ _)) ?_
    cases q
    · have hh : variantSlot a u δ false = true := by simpa [hideSlot] using h
      simp only [hh, refSlot, Bool.false_eq_true, ite_false, miss_same, Fintype.expect_const]
      exact hd
    · simp only [refSlot, ite_true]
      cases hv : variantSlot a u δ true with
      | false =>
        have hl : u ≤ δ := by simpa [hideSlot, hv] using h
        have he : ∀ b : Bool, miss false b = yes b := by intro b; cases b <;> simp [miss]
        simp only [he]
        exact hu ▸ hl
      | true =>
        have hl : 1 - δ ≤ u := by
          cases a
          · simpa [variantSlot] using hv
          · simp [variantSlot] at hv
        have he : ∀ b : Bool, miss true b = 1 - yes b := by
          intro b
          cases b <;> simp [miss]
        simp only [he, expect_sub_distrib, Fintype.expect_const]
        linarith

end SlotRisk

/-- When both slots use the same word, an address can change only if
the occupancy bit changes. -/
lemma address_charge (a b q c : Bool) (u : ℝ) (hd : 0 < δ) :
    miss (refSlot b q && c) (variantSlot a u δ q && c) ≤
      miss b a + |u - yes (!b)| / δ :=
  (miss_and _ _ _).trans (slot_charge _ _ _ _ hd).2

section Location

variable {A W : Type*} [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
  [Nonempty W]

def matchWord (u w : W) : Bool := decide (u = w)

lemma location_uniform (a : A) (w : W) :
    (𝔼 x : A → W, yes (matchWord (x a) w)) = 1 / Fintype.card W := by
  let f (v : W) (x : A → W) := yes (matchWord (x a) v)
  have he (v : W) : (𝔼 x, f w x) = 𝔼 x, f v x := by
    let e := Equiv.arrowCongr (Equiv.refl A) (Equiv.swap w v)
    apply Fintype.expect_equiv e
    intro x
    have hk : (e x) a = v ↔ x a = w := by
      change Equiv.swap w v (x a) = v ↔ _
      rw [← Equiv.eq_symm_apply]
      simp
    simp [f, matchWord, hk]
  have hsum (x : A → W) : (∑ v, f v x) = 1 := by
    simp [f, matchWord, yes]
  have ht : (Fintype.card W : ℝ) * (𝔼 x, f w x) = 1 := by
    calc
      _ = ∑ _v : W, (𝔼 x, f w x) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ v, 𝔼 x, f v x := sum_congr rfl (fun v _ ↦ he v)
      _ = _ := by rw [← expect_sum_comm]; simp only [hsum, Fintype.expect_const]
  rw [eq_div_iff (by positivity : (Fintype.card W : ℝ) ≠ 0), mul_comm]
  exact ht

end Location

end
end TruthMines.Results.BooleanOracle

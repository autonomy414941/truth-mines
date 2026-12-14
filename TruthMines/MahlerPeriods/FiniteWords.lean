module

public import TruthMines.MahlerPeriods.LinearComplexity
import Mathlib.Tactic.FieldSimp

/-!
# Finite comparison words

Padding a length-N word by a constant introduces at most n further
factors of length n. Realize the padded word by a terminating
expansion, so arbitrary finite competitors can be used.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods.Digits

open Finset

variable {b K N : ℕ} {d : ℕ → ℤ}

/-- Only positions below N are read. -/
def PrefixBound (d : ℕ → ℤ) (N K : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → #((range (N + 1 - n)).image (block d n)) ≤ K * n

private theorem prepend (hb : 1 < b) (e : ℤ) (he : 0 ≤ e ∧ e < (b : ℤ))
    (y : ℝ) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    ∃ z ∈ Set.Ico (0 : ℝ) 1, digit b z 0 = e ∧ ∀ i, digit b z (i + 1) = digit b y i := by
  let z := ((e : ℝ) + y) / b
  have hp : (0 : ℝ) < b := by positivity
  have hz : z ∈ Set.Ico (0 : ℝ) 1 := by
    refine ⟨div_nonneg (add_nonneg (by exact_mod_cast he.1) hy.1) hp.le,
      (div_lt_iff₀ hp).mpr ?_⟩
    rw [one_mul]
    exact (add_lt_add_right hy.2 _).trans_le (by exact_mod_cast he.2)
  have heq (i : ℕ) : pref b z (i + 1) = (b : ℤ) ^ i * e + pref b y i := by
    have hh : (b : ℝ) ^ (i + 1) * z = (((b : ℤ) ^ i * e : ℤ) : ℝ) + (b : ℝ) ^ i * y := by
      unfold z
      push_cast
      rw [pow_succ]
      field_simp
    rw [pref, hh, Int.floor_intCast_add]
    rfl
  refine ⟨z, hz, ?_, fun i => ?_⟩
  · rw [digit, code, heq 0]
    simp [pref, Int.floor_eq_zero_iff.mpr hz, Int.floor_eq_zero_iff.mpr hy]
  · rw [digit, code, heq, heq, digit, code, pow_succ]
    ring

private theorem terminating (hb : 1 < b) (hd : ∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) :
    ∃ y ∈ Set.Ico (0 : ℝ) 1, ∀ i, digit b y i = if i < N then d i else 0 := by
  induction N generalizing d with
  | zero => exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun i => by simp [digit, code, pref]⟩
  | succ N ih =>
    obtain ⟨y, hy, he⟩ := ih (d := fun i => d (i + 1)) (fun i hi => hd _ (by omega))
    obtain ⟨z, hz, hz₀, hz'⟩ := prepend hb (d 0) (hd _ (by omega)) y hy
    refine ⟨z, hz, ?_⟩
    rintro (_ | i)
    · simpa only [Nat.zero_lt_succ, ite_true] using hz₀
    · simp only [hz', he, Nat.succ_lt_succ_iff]

/-- Padding adds at most one block for each possible overlap with the endpoint. -/
theorem PrefixBound.padded (h : PrefixBound d N K) {e : ℕ → ℤ} {a : ℤ}
    (he : ∀ i, e i = if i < N then d i else a) :
    ∀ n : ℕ, 0 < n → words e n ≤ (K + 1) * n := by
  intro n hn
  let A := (range (N + 1 - n)).image (block d n)
  let B := (Ico (N + 1 - n) (N + 1)).image (block e n)
  have hs : Set.range (block e n) ⊆ ((A ∪ B : Finset _) : Set _) := by
    rintro _ ⟨i, rfl⟩
    apply mem_union.mpr
    by_cases hi : i + n ≤ N
    · left
      refine mem_image.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
      funext r
      exact ((he _).trans (ite_eq_left (show i + r.val < N by omega))).symm
    · right
      refine mem_image.mpr ⟨min i N, mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      by_cases hi' : i ≤ N
      · rw [min_eq_left hi']
      funext r
      unfold block
      rw [he, he, ite_eq_right (by omega), ite_eq_right (by omega)]
  apply (Set.ncard_le_ncard hs (finite_toSet _)).trans
  rw [Set.ncard_coe_finset, add_mul, one_mul]
  have hB : #B ≤ n := card_image_le.trans (by rw [Nat.card_Ico]; omega)
  exact (card_union_le A B).trans (Nat.add_le_add (h n hn) hB)

theorem PrefixBound.extend (h : PrefixBound d N K) (hb : 1 < b)
    (hd : ∀ i < N, 0 ≤ d i ∧ d i < (b : ℤ)) :
    ∃ y : ℝ, LinearBound b y (K + 1) ∧ ∀ i < N, digit b y i = d i := by
  obtain ⟨y, -, he⟩ := terminating hb hd
  refine ⟨y, ?_, fun i hi => by rw [he, ite_eq_left hi]⟩
  exact h.padded he

end TruthMines.MahlerPeriods.Digits

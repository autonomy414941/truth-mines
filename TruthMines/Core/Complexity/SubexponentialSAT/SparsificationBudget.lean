module

public import TruthMines.Core.Complexity.SubexponentialSAT.SparsificationHistory
public import TruthMines.Core.Complexity.SubexponentialSAT.RateBounds

/-! Quantitative sparsification without assuming a bounded occurrence
input formula. The polynomial-in-threshold budget and the much smaller
number of rare branches are established uniformly in the width. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT.Sparsification

open scoped BigOperators Classical
open Finset

/-- A generous integral budget, growing polynomially in a at each
fixed width. -/
def introBudget (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => (1 + 4 * a) * introBudget a l * introBudget a l

def thresholdFor (a l : ℕ) : ℕ := a * introBudget a l

lemma introBudget_pos (a l : ℕ) : 0 < introBudget a l := by
  induction l with
  | zero => simp [introBudget]
  | succ l ih => simp only [introBudget]; positivity

lemma thresholdFor_pos {a : ℕ} (ha : 0 < a) (l : ℕ) : 0 < thresholdFor a l :=
  Nat.mul_pos ha (introBudget_pos _ _)

theorem introBudget_eq_pow (a l : ℕ) :
    introBudget a l = (1 + 4 * a) ^ (2 ^ l - 1) := by
  induction l with
  | zero => simp [introBudget]
  | succ l ih =>
      rw [introBudget, ih, pow_succ (2 : ℕ)]
      have h : 0 < 2 ^ l := by positivity
      rw [show 2 ^ l * 2 - 1 = 1 + (2 ^ l - 1) + (2 ^ l - 1) by omega,
        pow_add, pow_add, pow_one]

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F A : ClauseFamily X} {a k depth rare : ℕ}

omit [Fintype X] in
theorem ofSize_card_le_active_add_removed (F A : ClauseFamily X) (l : ℕ) :
    (ofSize A l).card ≤ (ofSize (A ∩ F) l).card + (ofSize (A \ F) l).card := by
  have he : ofSize A l = ofSize (A ∩ F) l ∪ ofSize (A \ F) l := by
    ext b
    simp only [ofSize, mem_filter, mem_union, mem_inter, mem_sdiff]
    by_cases h : b ∈ F <;> simp [h]
  rw [he]
  exact card_union_le _ _

theorem HistoryInvariant.active_budget (h : HistoryInvariant (thresholdFor a) k F A depth rare)
    {l : ℕ} (hl : 0 < l) :
    (ofSize (A ∩ F) l).card ≤ 2 * thresholdFor a (l - 1) * Fintype.card X := by
  classical
  by_cases hn : (ofSize A l).Nonempty
  · calc
      _ ≤ ∑ x : X, load (A ∩ F) l x := ofSize_card_le_sum_load _ _ hl
      _ ≤ ∑ _ : X, 2 * thresholdFor a (l - 1) := sum_le_sum fun x _ =>
        (load_mono inter_subset_right l x).trans (h.boundLoad l hn x)
      _ = _ := by simp [Nat.mul_comm]
  · have he : ofSize (A ∩ F) l = ∅ := by
      apply subset_empty.mp
      rw [← not_nonempty_iff_eq_empty.mp hn]
      exact filter_subset_filter _ inter_subset_left
    simp [he]

theorem HistoryInvariant.introductions_le
    (h : HistoryInvariant (thresholdFor a) k F A depth rare) (l : ℕ) :
    (smaller A (l + 1)).card ≤ introBudget a l * Fintype.card X := by
  induction l with
  | zero =>
      have he : smaller A 1 = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro b hb hh
        have hh' := (h.addedWidth b hb).1
        omega
      simp [he]
  | succ l ih =>
      have he : smaller A (l + 1 + 1) = smaller A (l + 1) ∪ ofSize A (l + 1) := by
        ext b
        simp only [smaller, ofSize, mem_filter, mem_union]
        constructor
        · rintro ⟨hb, hlt⟩
          by_cases ht : b.card = l + 1
          · exact Or.inr ⟨hb, ht⟩
          · exact Or.inl ⟨hb, by omega⟩
        · rintro (⟨hb, hs⟩ | ⟨hb, hs⟩) <;> exact ⟨hb, by omega⟩
      rw [he]
      let n := Fintype.card X
      let b := introBudget a l
      have hb : 1 ≤ b := introBudget_pos _ _
      have hA := h.active_budget (l := l + 1) (by omega)
      have hR := h.boundRemoved (l + 1)
      simp only [Nat.add_sub_cancel, thresholdFor] at hA hR
      change (smaller A (l + 1)).card ≤ b * n at ih
      calc
        _ ≤ (smaller A (l + 1)).card + (ofSize A (l + 1)).card := card_union_le _ _
        _ ≤ b * n + (ofSize (A ∩ F) (l + 1)).card +
            (ofSize (A \ F) (l + 1)).card := by
          have hd := ofSize_card_le_active_add_removed F A (l + 1)
          omega
        _ ≤ b * n + 2 * (a * b) * n + 2 * (a * b) * (b * n) := by
          apply Nat.add_le_add (Nat.add_le_add (le_refl _) hA)
          exact hR.trans (Nat.mul_le_mul_left _ ih)
        _ ≤ introBudget a (l + 1) * n := by
          change b * n + 2 * (a * b) * n + 2 * (a * b) * (b * n) ≤
            (1 + 4 * a) * b * b * n
          have hbn : b * n ≤ b * b * n := Nat.mul_le_mul_right _
            (by simpa using Nat.mul_le_mul_right b hb)
          have han : 2 * (a * b) * n ≤ 2 * a * b * b * n := by
            calc
              _ = (2 * a) * (b * n) := by ring
              _ ≤ (2 * a) * (b * b * n) := Nat.mul_le_mul_left _ hbn
              _ = _ := by ring
          calc
            _ ≤ b * b * n + 2 * a * b * b * n + 2 * (a * b) * (b * n) :=
              Nat.add_le_add_right (Nat.add_le_add hbn han) _
            _ = _ := by ring

theorem HistoryInvariant.depth_budget (h : HistoryInvariant (thresholdFor a) k F A depth rare) :
    depth ≤ introBudget a k * Fintype.card X := by
  have he : smaller A (k + 1) = A := filter_eq_self.mpr (fun b hb => by
    have hh := (h.addedWidth b hb).2
    omega)
  have hh := h.introductions_le k
  rw [he] at hh
  exact h.depth_le.trans hh

theorem HistoryInvariant.rare_budget (h : HistoryInvariant (thresholdFor a) k F A depth rare)
    (ha : 0 < a) :
    (rare : ℚ) ≤ (k : ℚ) * Fintype.card X / a := by
  classical
  have htotal (l : ℕ) : (ofSize A l).card ≤ introBudget a l * Fintype.card X :=
    (card_le_card (s := ofSize A l) (t := smaller A (l + 1))
      (fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1, by
        have h := (mem_filter.mp hp).2
        omega⟩)).trans (h.introductions_le l)
  calc
    _ ≤ ∑ b ∈ A, 1 / (thresholdFor a b.card : ℚ) := h.rareCost
    _ = ∑ l ∈ Icc 1 k, ∑ b ∈ ofSize A l, 1 / (thresholdFor a b.card : ℚ) := by
      unfold ofSize
      exact (sum_fiberwise_of_maps_to (g := Finset.card) (t := Icc 1 k)
        (fun b hb => mem_Icc.mpr (h.addedWidth b hb))
        (fun b => 1 / (thresholdFor a b.card : ℚ))).symm
    _ ≤ ∑ _ ∈ Icc 1 k, (Fintype.card X : ℚ) / a := by
      apply sum_le_sum
      intro l hl
      have he : (∑ b ∈ ofSize A l, 1 / (thresholdFor a b.card : ℚ)) =
          ((ofSize A l).card : ℚ) / thresholdFor a l := by
        calc
          _ = ∑ _ ∈ ofSize A l, 1 / (thresholdFor a l : ℚ) := by
            apply sum_congr rfl
            intro b hb
            rw [(mem_filter.mp hb).2]
          _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
      rw [he, thresholdFor]
      push_cast
      have hb : 0 < (introBudget a l : ℚ) := by exact_mod_cast introBudget_pos a l
      have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
      apply (div_le_iff₀ (mul_pos ha' hb)).mpr
      have hh : ((ofSize A l).card : ℚ) ≤ (introBudget a l : ℚ) * Fintype.card X := by
        exact_mod_cast htotal l
      calc
        _ ≤ _ := hh
        _ = _ := by field_simp
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul, div_eq_mul_inv, mul_assoc]

end TruthMines.Core.Complexity.SubexponentialSAT.Sparsification


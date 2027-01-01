module

public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import Mathlib.Data.Nat.Bitwise

/-!
# Sparse certificates for coordinate vectors of the eight-point arc matrix

A term specifies a singleton `U`, a subset `S` encoded by its eight bits, and
the scalar coefficient of that column. Zero entries of the point matrix are
skipped in the cofactor expansion of each determinant.
-/

@[expose] public section

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

/-- The set of labels whose bits are set. -/
def labelSet (mask : ℕ) : Finset (Fin 8) := univ.filter (fun i => mask.testBit i.val)

theorem mem_label (m : ℕ) (i : Fin 8) : i ∈ labelSet m ↔ m.testBit i.val := by
  simp [labelSet]

/-- Number of set bits among the lowest eight positions. -/
def popcount8 (n : ℕ) : ℕ :=
  (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 1 else 0) +
  (if n.testBit 2 then 1 else 0) + (if n.testBit 3 then 1 else 0) +
  (if n.testBit 4 then 1 else 0) + (if n.testBit 5 then 1 else 0) +
  (if n.testBit 6 then 1 else 0) + (if n.testBit 7 then 1 else 0)

theorem card_labelSet (n : ℕ) : (labelSet n).card = popcount8 n := by
  rw [labelSet, Finset.card_filter, Fin.sum_univ_eight]
  rfl

/-- All 70 four-bit masks in `Fin 256`, built by 16×16 nibbles to stay shallow. -/
def masks4 : List (Fin 256) :=
  (List.finRange 16).flatMap fun hi =>
    (List.finRange 16).filterMap fun lo =>
      if popcount8 (16 * hi.val + lo.val) == 4 then some ⟨16 * hi.val + lo.val, by omega⟩ else none

theorem mem_masks4_iff (R : Fin 256) : R ∈ masks4 ↔ (labelSet R.val).card = 4 := by
  rw [card_labelSet]
  simp only [masks4, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨hi, lo, h⟩
    split at h
    next hp =>
      cases h
      simpa using hp
    next => cases h
  · intro hp
    refine ⟨⟨R.val / 16, by omega⟩, ⟨R.val % 16, by omega⟩, ?_⟩
    have heq : 16 * (R.val / 16) + R.val % 16 = R.val := by omega
    simp only [heq, hp, beq_self_eq_true, ↓reduceIte]

theorem nodup_masks4 : masks4.Nodup := by
  unfold masks4
  rw [List.nodup_flatMap]
  refine ⟨fun hi _ => ?_, ?_⟩
  · refine (List.nodup_finRange 16).filterMap fun lo₁ lo₂ y h₁ h₂ => ?_
    rw [Option.mem_def] at h₁ h₂
    split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁ h₂
    have := congrArg Fin.val (h₁.trans h₂.symm)
    exact Fin.ext (by dsimp at this; omega)
  · refine (List.nodup_finRange 16).pairwise_of_forall_ne fun hi₁ _ hi₂ _ hne => ?_
    intro x h₁ h₂
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at h₁ h₂
    obtain ⟨lo₁, h₁⟩ := h₁
    obtain ⟨lo₂, h₂⟩ := h₂
    split at h₁ <;> split at h₂ <;> simp only [Option.some.injEq, reduceCtorEq] at h₁ h₂
    have := congrArg Fin.val (h₁.trans h₂.symm)
    exact hne (Fin.ext (by dsimp at this; omega))

private theorem testBit_add_of_and_eq_zero {x y : ℕ} (h : x &&& y = 0) (k : ℕ) :
    (x + y).testBit k = (x.testBit k || y.testBit k) := by
  induction k generalizing x y with
  | zero =>
    have h0 := congrArg (fun n => n.testBit 0) h
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    simp only [Nat.testBit_zero] at h0 ⊢
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [hx, hy, Nat.add_mod] at h0 ⊢
  | succ k ih =>
    have h0 := congrArg (fun n => n.testBit 0) h
    rw [Nat.testBit_and, Nat.zero_testBit] at h0
    simp only [Nat.testBit_zero] at h0
    have hdiv : (x + y) / 2 = x / 2 + y / 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
      simp [hx, hy] at h0 <;> omega
    have h' : (x / 2) &&& (y / 2) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro m
      have hm := congrArg (fun n => n.testBit (m + 1)) h
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ] at hm
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hm
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    exact ih h'

theorem testBit_sum_pow (C : Finset (Fin 8)) (k : ℕ) :
    (∑ i ∈ C, 2 ^ i.val).testBit k = decide (∃ h : k < 8, (⟨k, h⟩ : Fin 8) ∈ C) := by
  induction C using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : (2 ^ a.val) &&& (∑ i ∈ s, 2 ^ i.val) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro m
      rw [Nat.testBit_and, Nat.testBit_two_pow, ih, Nat.zero_testBit]
      by_cases hm : a.val = m
      · subst hm; simp [a.isLt, ha]
      · simp [hm]
    rw [testBit_add_of_and_eq_zero hdisj, Nat.testBit_two_pow, ih]
    by_cases hk : k < 8
    · by_cases hka : a.val = k
      · have : (⟨k, hk⟩ : Fin 8) = a := Fin.ext hka.symm
        simp [hk, hka, this]
      · have : (⟨k, hk⟩ : Fin 8) ≠ a := fun h => hka (congrArg Fin.val h).symm
        simp [hk, hka, this]
    · have hne : a.val ≠ k := fun h => hk (h ▸ a.isLt)
      simp [hk, hne]

theorem mask_covers : ∀ C : Finset (Fin 8), ∃ m : Fin 256, labelSet m.val = C := by
  intro C
  have hlt : ∑ i ∈ C, 2 ^ i.val < 256 := by
    calc ∑ i ∈ C, 2 ^ i.val ≤ ∑ i : Fin 8, 2 ^ i.val :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ < 256 := by decide
  refine ⟨⟨∑ i ∈ C, 2 ^ i.val, hlt⟩, ?_⟩
  ext i
  rw [mem_label, testBit_sum_pow]
  simp [i.isLt]

theorem mask_subset (S R : Fin 256) :
    labelSet S.val ⊆ labelSet R.val ↔ S.val &&& R.val = S.val := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 8
    · have hh := fun hs => (mem_label _ ⟨k,hk⟩).mp (h ((mem_label _ ⟨k,hk⟩).mpr hs))
      cases hs : S.val.testBit k <;> simp [hs, hh] at *
    · have hlt : S.val < 2 ^ k :=
        S.isLt.trans_le (show 2 ^ 8 ≤ 2 ^ k from Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_eq_false_of_lt hlt]
  · intro h i hi
    have hh := congrArg (fun n : ℕ => n.testBit i.val) h
    rw [mem_label] at hi ⊢
    simpa [Nat.testBit_and, hi] using hh

variable {F : Type*} [Field F] [DecidableEq F]

def cofactorDet : (n : ℕ) → Matrix (Fin n) (Fin n) F → F
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n + 1), if A 0 j = 0 then 0 else
      (-1 : F) ^ j.val * A 0 j * cofactorDet n (A.submatrix Fin.succ j.succAbove)

theorem cofactorDet_eq : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F), cofactorDet n A = A.det
  | 0, A => by rw [det_fin_zero]; rfl
  | n + 1, A => by
    rw [cofactorDet, det_succ_row_zero]
    refine sum_congr rfl (fun j _ => ?_)
    split_ifs with h
    · simp [h]
    · rw [cofactorDet_eq n]

/-- A singleton label, a three-set mask, and a column multiplier. -/
abbrev WitnessTerm (F : Type*) := Fin 8 × Fin 256 × F

def admissibleTerm (z : WitnessTerm F) : Bool :=
  decide ((labelSet z.2.1.val).card = 3 ∧ z.1 ∉ labelSet z.2.1.val)

/-- Enumerate a four-set by reading its labels in increasing order. -/
def labelAt (R : Fin 256) (i : Fin 4) : Fin 8 :=
  ((List.finRange 8).filter (fun j => R.val.testBit j.val))[i.val]?.getD 0

private theorem labelAt_spec : ∀ R : Fin 256, (labelSet R.val).card = 4 →
    (∀ i, labelAt R i ∈ labelSet R.val) ∧
    (∀ i j, i < j → labelAt R i < labelAt R j) := by
  intro R hR
  let l := (List.finRange 8).filter (fun j => R.val.testBit j.val)
  have hnd : l.Nodup := (List.nodup_finRange 8).filter _
  have hpw : l.Pairwise (· < ·) := (List.pairwise_lt_finRange 8).filter _
  have hmem : ∀ x : Fin 8, x ∈ l ↔ x ∈ labelSet R.val := fun x => by
    simp [l, labelSet]
  have hlen : l.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd]
    have hset : l.toFinset = labelSet R.val := by ext x; simp [hmem]
    rw [hset, hR]
  have hget (i : Fin 4) : labelAt R i = l[i.val]'(by omega) := by
    simp [labelAt, l, List.getElem?_eq_getElem (by omega : i.val < l.length)]
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [hget i, ← hmem]
    exact List.getElem_mem _
  · rw [hget i, hget j]
    exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hij

theorem labelAt_eq (R : Fin 256) (hR : (labelSet R.val).card = 4) :
    labelAt R = (labelSet R.val).orderEmbOfFin hR :=
  orderEmbOfFin_unique hR (labelAt_spec R hR).1 (fun _ _ h => (labelAt_spec R hR).2 _ _ h)

def columnContribution (v : Matrix (Fin 8) (Fin 5) F) (R : Fin 256)
    (_hR : (labelSet R.val).card = 4) (z : WitnessTerm F) : F :=
  if (z.2.1.val &&& R.val = z.2.1.val) ∧ ¬ R.val.testBit z.1.val then
    cofactorDet 5 (v.submatrix (Fin.cons z.1 (labelAt R)) id) * z.2.2
  else 0

def certificateRow (v : Matrix (Fin 8) (Fin 5) F) (R : Fin 256)
    (hR : (labelSet R.val).card = 4) (zs : List (WitnessTerm F)) : F :=
  (zs.map (columnContribution v R hR)).sum

/-- Check a sparse column combination at every four-set. -/
def certifiesUnit (v : Matrix (Fin 8) (Fin 5) F) (target : Fin 256)
    (zs : List (WitnessTerm F)) : Bool :=
  zs.all admissibleTerm && decide (∀ R : Fin 256,
    if hR : (labelSet R.val).card = 4 then
      certificateRow v R hR zs = (if labelSet R.val = labelSet target.val then 1 else 0)
    else True)

theorem columnContribution_eq (v : Matrix (Fin 8) (Fin 5) F) (R : Fin 256)
    (hR : (labelSet R.val).card = 4) (z : WitnessTerm F) (hz : admissibleTerm z = true) :
    let d : Col 8 4 1 := ⟨({z.1}, labelSet z.2.1.val), by
      have h : (labelSet z.2.1.val).card = 3 ∧ z.1 ∉ labelSet z.2.1.val := of_decide_eq_true hz
      exact ⟨by simp, congrArg (· + 1) h.1, by simpa using h.2⟩⟩
    (chowdhury v 1).mulVec (Pi.single d z.2.2) ⟨_, hR⟩ = columnContribution v R hR z := by
  intro d
  rw [mulVec_single]
  change (chowdhury v 1 ⟨_,hR⟩ d) * z.2.2 = _
  simp only [chowdhury, d, Finset.disjoint_singleton_right, ← mem_label,
    ← mask_subset, columnContribution, labelAt_eq R hR, cofactorDet_eq, prod_singleton]
  split_ifs <;> simp_all [minor]

private theorem certificateRow_range (v : Matrix (Fin 8) (Fin 5) F) (zs : List (WitnessTerm F))
    (h : zs.all admissibleTerm = true) :
    ∃ x : Col 8 4 1 → F, ∀ (R : Fin 256) (hR : (labelSet R.val).card = 4),
      (chowdhury v 1).mulVec x ⟨_, hR⟩ = certificateRow v R hR zs := by
  induction zs with
  | nil => exact ⟨0, by simp [certificateRow]⟩
  | cons z zs ih =>
    obtain ⟨hz, hzs⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x, hx⟩ := ih hzs
    have hz' : (labelSet z.2.1.val).card = 3 ∧ z.1 ∉ labelSet z.2.1.val := of_decide_eq_true hz
    let d : Col 8 4 1 := ⟨({z.1}, labelSet z.2.1.val),
      by exact ⟨by simp, congrArg (· + 1) hz'.1, by simpa using hz'.2⟩⟩
    refine ⟨Pi.single d z.2.2 + x, fun R hR => ?_⟩
    rw [mulVec_add, Pi.add_apply, hx R hR]
    exact congrArg (· + certificateRow v R hR zs) (columnContribution_eq v R hR z hz)

/-- A passing certificate places the actual coordinate unit in the column space. -/
theorem certifiesUnit_sound (v : Matrix (Fin 8) (Fin 5) F) (target : Fin 256)
    (ht : (labelSet target.val).card = 4) (zs : List (WitnessTerm F))
    (h : certifiesUnit v target zs = true) :
    Pi.single (⟨_, ht⟩ : Row 8 4) 1 ∈ Set.range (chowdhury v 1).mulVec := by
  obtain ⟨hvalid, hcheck⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨x, hx⟩ := certificateRow_range v zs hvalid
  refine ⟨x, funext (fun C => ?_)⟩
  obtain ⟨R, hR⟩ := mask_covers C.val
  have hcard : (labelSet R.val).card = 4 := hR ▸ C.property
  have hrow := of_decide_eq_true hcheck R
  simp only [hcard, dite_true] at hrow
  have hC : (⟨_, hcard⟩ : Row 8 4) = C := Subtype.ext hR
  rw [← hC, hx R hcard, hrow]
  by_cases heq : labelSet R.val = labelSet target.val
  · have he : (⟨_, hcard⟩ : Row 8 4) = ⟨_, ht⟩ := Subtype.ext heq
    simp [heq]
  · have he : (⟨_, hcard⟩ : Row 8 4) ≠ ⟨_, ht⟩ := fun e => heq (congrArg Subtype.val e)
    simp [heq]

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation

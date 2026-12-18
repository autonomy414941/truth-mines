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

open Finset Matrix TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

/-- The set of labels whose bits are set. -/
def labelSet (mask : ℕ) : Finset (Fin 8) := univ.filter (fun i => mask.testBit i.val)

theorem mem_label (m : ℕ) (i : Fin 8) : i ∈ labelSet m ↔ m.testBit i.val := by
  simp [labelSet]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem mask_covers : ∀ C : Finset (Fin 8), ∃ m : Fin 256, labelSet m.val = C := by
  decide +kernel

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

set_option maxRecDepth 20000 in
private theorem labelAt_spec : ∀ R : Fin 256, (labelSet R.val).card = 4 →
    (∀ i, labelAt R i ∈ labelSet R.val) ∧
    (∀ i j, i < j → labelAt R i < labelAt R j) := by decide +kernel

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

end TruthMines.ChowdhuryArcMatrixRankSeparation

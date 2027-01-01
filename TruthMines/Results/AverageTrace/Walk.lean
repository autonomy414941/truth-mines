module

public import TruthMines.Results.AverageTrace.Counts

/-!
# A bounded comparison between a source chunk and a read window
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {α : Type} {i w : ℕ}

def slice (i w : ℕ) (u : List α) := (u.drop i).take w

lemma slice_first {u v : List α} (h : i+w ≤ u.length) :
    slice i w (u ++ v) = slice i w u := by
  simp only [slice,List.take_drop,List.take_append_of_le_length h]

lemma slice_second {u v : List α} (h : u.length ≤ i) :
    slice i w (u ++ v) = slice (i-u.length) w v := by
  simp only [slice,List.drop_append,List.drop_eq_nil_of_le h,List.nil_append]

def signBit (a : Fin 2) : ℝ := if a = 0 then 1 else -1

def walk := total signBit

lemma walk_cons (a : Fin 2) (x : Bits) : walk (a::x) = signBit a + walk x := by
  simp [walk,total]

lemma fair_cos (t z : ℝ) :
    (letter (q := 2) (by decide)).E (fun b => cos (t * (signBit b + z))) =
      cos t * cos (t*z) := by
  simp only [letter,fair,law,Fin.sum_univ_two,Fintype.card_fin]
  simp [signBit,mul_add,cos_add]
  ring

lemma walk_cos (t z : ℝ) (n : ℕ) :
    (source n).E (fun x => cos (t * (walk x + z))) =
      cos t ^ n * cos (t*z) := by
  induction n generalizing z with
  | zero => simp [source,walk,total]
  | succ n ih =>
    rw [source,sample_succ,← source]
    have he (b : Fin 2) (x : Bits) : walk (b :: x) + z = walk x + (signBit b + z) := by
      rw [walk_cons]; ring
    simp only [he,ih,Experiment.mul,fair_cos]
    ring

/-- Conditional on the mask, the selected signs cancel exactly. -/
lemma matching_cos (t z : ℝ) (u : List Bool) (i w : ℕ) (h : i+w ≤ u.count true) :
    (source u.length).E (fun x =>
      cos (t * (walk x - walk (slice i w (selectBits u x)) + z))) =
        cos t ^ (u.length-w) * cos (t*z) := by
  induction u generalizing i w z with
  | nil =>
    simp at h
    simp [source,walk,total,h.2,slice]
  | cons b u ih =>
    by_cases hw : w = 0
    · simp [hw,slice,show walk [] = 0 by simp [walk,total],walk_cos]
    rw [List.length_cons,source,sample_succ,← source]
    cases b with
    | false =>
      simp at h
      have hb := h.trans List.count_le_length
      have he (a : Fin 2) (x : Bits) :
          walk (a::x) - walk (slice i w (selectBits (false::u) (a::x))) + z =
          walk x - walk (slice i w (selectBits u x)) + (signBit a + z) := by
        simp [walk_cons,selectBits]; ring
      simp only [he,fun z => ih z i w h,Experiment.mul,fair_cos]
      rw [show u.length+1-w = u.length-w+1 by omega,pow_succ]; ring
    | true =>
      simp only [List.count_cons_self] at h
      cases i with
      | zero =>
        obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw
        have he (a : Fin 2) (x : Bits) :
            walk (a::x) - walk (slice 0 (w+1) (selectBits (true::u) (a::x))) + z =
            walk x - walk (slice 0 w (selectBits u x)) + z := by
          simp [walk_cons,selectBits,slice]
        simp only [he,ih z 0 w (by omega),Experiment.point_const,
          Nat.succ_sub_succ_eq_sub]
      | succ i =>
        have hi : i+w ≤ u.count true := by omega
        have hb := hi.trans List.count_le_length
        have he (a : Fin 2) (x : Bits) :
            walk (a::x) - walk (slice (i+1) w (selectBits (true::u) (a::x))) + z =
            walk x - walk (slice i w (selectBits u x)) + (signBit a + z) := by
          simp [walk_cons,selectBits,slice]; ring
        simp only [he,fun z => ih z i w hi,Experiment.mul,fair_cos]
        rw [show u.length+1-w = u.length-w+1 by omega,pow_succ]; ring

end

end TruthMines.Results.AverageTrace

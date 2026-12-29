/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Count

/-!
# The two binary constructions

The optimization in Blackburn, Nasr Esfahani, Kreher and Stinson,
Constructions 14 and 15, is over products of counts of length-k
prefixes and suffixes. The intervening n-2k letters are free.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ZeroBlock

open Finset ClassicalLengths SecondOrder
noncomputable section

open List
variable {k z n i j m r h a b : ℕ} {u v w : Word}

/-- Big-endian value, allowing leading zeroes. -/
def val : Word → ℕ
  | [] => 0
  | b :: w => b.val*2^w.length + val w

lemma val_bound (w : Word) : val w < 2^w.length := by
  induction w with
  | nil => simp [val]
  | cons a w ih =>
    rw [val, length_cons, pow_succ]
    fin_cases a <;> norm_num <;> omega

lemma val_surj (hm : m < 2^k) : ∃ w : Word, w.length = k ∧ val w = m := by
  induction k generalizing m with
  | zero => exact ⟨[],rfl,by rw [pow_zero] at hm; simp [val,show m=0 by omega]⟩
  | succ k ih =>
    rw [pow_succ] at hm
    rcases lt_or_ge m (2^k) with h|h
    · obtain ⟨w,hw,he⟩ := ih h
      exact ⟨0::w,by simp [hw],by simp [val,he]⟩
    obtain ⟨w,hw,he⟩ := ih (m := m-2^k) (by omega)
    exact ⟨1::w,by simp [hw],by simp [val,he,hw,Nat.add_sub_of_le h]⟩

lemma val_append (u v : Word) : val (u ++ v) = val u*2^v.length + val v := by
  induction u with
  | nil => simp [val]
  | cons i u ih =>
    rw [cons_append,val,val,length_append,pow_add,ih]
    ring

@[simp] lemma val_zeros (j : ℕ) : val (replicate j 0) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp [replicate_succ,val,ih]

/-- Suffixes surviving the choice of the first m length-k prefixes.
Allow an auxiliary shorter length j for induction. -/
def allowed (k m j : ℕ) : Finset Word := by
  classical
  exact (allWords 2 j).filter fun w =>
    ∀ p : Word, p.length = k → val p < m → ∀ u : Word, u ≠ [] → u <+: p → u <:+ w → False

lemma mem_allowed : w ∈ allowed k m j ↔ w.length = j ∧
    ∀ p : Word, p.length = k → val p < m → ∀ u : Word, u ≠ [] → u <+: p → u <:+ w → False := by
  simp only [allowed,Finset.mem_filter,mem_allWords_iff]

/-- The best product in Construction 14, with the free middle letters restored. -/
def minimumSize (k n : ℕ) :=
  (Icc 1 (2^(k-1))).sup (fun m => m * (allowed k m k).card) * 2^(n-2*k)

/-- The best product in Construction 15, with the free middle letters restored. -/
def blockSize (k n : ℕ) :=
  (Icc 1 (k-1)).sup (fun z => 2^(k-z) * (tails z k).card) * 2^(n-2*k)

end

end TruthMines.NonOverlappingCodes.ZeroBlock

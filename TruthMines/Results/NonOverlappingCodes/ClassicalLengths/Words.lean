/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.ClassicalLengths.Powers

/-!
# The binary Gilbert–Levenshtein code

After the initial k zeros and a one, the remaining tail ends
in a one and contains no k consecutive zeros. We also allow the
empty tail in the auxiliary counting problem.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.ClassicalLengths

open Finset SecondOrder
noncomputable section

open List

abbrev Word := List (Fin 2)

/-- A run of i zeros followed by a one and the suffix w. -/
def prepend (i : ℕ) (w : Word) : Word := replicate i 0 ++ 1 :: w

def tails (k m : ℕ) : Finset Word := by
  classical
  exact (allWords 2 m).filter fun w =>
    (w = [] ∨ w.getLast? = some 1) ∧ ¬replicate k 0 <:+: w

/-- All words starting with k zeros and a one for which the rest
ends in a one and avoids k consecutive zeros (when n ≥ k+2). -/
def gilbert (k n : ℕ) : Finset Word :=
  (tails k (n-k-1)).image (prepend k)

variable {k n i j r m : ℕ} {d t : ℝ}

lemma mem_tails {w : Word} : w ∈ tails k m ↔
    w.length = m ∧ (w = [] ∨ w.getLast? = some 1) ∧ ¬replicate k 0 <:+: w := by
  simp only [tails, Finset.mem_filter, mem_allWords_iff]

@[simp] lemma length_prepend (i : ℕ) (w : Word) : (prepend i w).length = i+1+w.length := by
  simp [prepend]; omega

lemma prepend_inj {v w : Word} (he : prepend i v = prepend j w) : i = j ∧ v = w := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa [prepend] using he
    | succ j => simp [prepend,replicate_succ] at he
  | succ i ih =>
    cases j with
    | zero => simp [prepend,replicate_succ] at he
    | succ j =>
      simp only [prepend, replicate_succ, cons_append, cons.injEq, true_and] at he
      obtain ⟨rfl,rfl⟩ := ih he
      exact ⟨rfl,rfl⟩

private lemma short_run (w : Word) (hi : i < k) : ¬ replicate k 0 <+: prepend i w := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [prepend,replicate_succ]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [prepend, replicate_succ, cons_append, cons_prefix_cons, true_and]
      exact ih (by omega)

lemma prepend_avoids {w : Word} (hi : i < k) (hw : ¬ replicate k 0 <:+: w) :
    ¬ replicate k 0 <:+: prepend i w := by
  induction i with
  | zero =>
    change ¬ replicate k 0 <:+: ((1 : Fin 2) :: w)
    exact fun h => (infix_cons_iff.mp h).elim (short_run w hi) hw
  | succ i ih =>
    have hstep : prepend (i+1) w = 0 :: prepend i w := by simp [prepend,replicate_succ]
    rw [hstep, infix_cons_iff]
    exact fun h => h.elim (hstep ▸ short_run w hi) (ih (by omega))

lemma prepend_ends {w : Word} (hw : w=[] ∨ w.getLast? = some 1) (i : ℕ) :
    (prepend i w).getLast? = some 1 := by
  rcases hw with rfl | hw
  · simp [prepend]
  obtain ⟨v,rfl⟩ := getLast?_eq_some_iff.mp hw
  exact getLast?_eq_some_iff.mpr ⟨prepend i v, by simp [prepend]⟩

theorem gilbert_nonoverlap (hk : 1 ≤ k) (hn : k+2 ≤ n) :
    IsNonOverlappingCode 2 n (gilbert k n) := by
  have hlen (u : Word) (hu : u ∈ gilbert k n) : u.length = n := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hu
    rw [length_prepend, (mem_tails.mp hw).1]
    omega
  refine ⟨hlen,?_⟩
  rintro u hu v hv ⟨p,hne,hlt,hp,hs⟩
  rw [hlen u hu, ← hlen v hv] at hlt
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hy' := mem_tails.mp hy
  obtain ⟨s,hs⟩ := hs
  have he : p.getLast? = some 1 := by
    have hh := prepend_ends hy'.2.1 k
    rw [← hs, getLast?_append] at hh
    cases hv : p.getLast? with
    | none => exact (hne (getLast?_eq_none_iff.mp hv)).elim
    | some a => simpa [hv] using hh
  have hh : replicate k 0 <+: prepend k x := prefix_append _ _
  rcases prefix_or_prefix_of_prefix hp hh with h | h
  · obtain ⟨u,hu⟩ := getLast?_eq_some_iff.mp he
    have := h.mem (show (1:Fin 2) ∈ p by simp [hu])
    simp at this
  cases s with
  | nil => simp at hs; rw [hs] at hlt; omega
  | cons a s =>
    obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1, by omega⟩
    have hw : prepend (i+1) y = 0 :: prepend i y := by simp [prepend,replicate_succ]
    rw [hw, cons_append, cons.injEq] at hs
    have hsub : p <:+ prepend i y := ⟨s,hs.2⟩
    exact prepend_avoids (by omega) hy'.2.2 (h.isInfix.trans hsub.isInfix)

end

end TruthMines.NonOverlappingCodes.ClassicalLengths

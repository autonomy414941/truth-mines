module

public import TruthMines.Results.Switching.Palette
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Select one large color class of words. The positions of any letter
in two words are either identical or well separated. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Filter
namespace TruthMines.Results.Switching

variable {n : ℕ}

def places (w : Word n) (a : Letter) := univ.filter (fun i => w i = a)

@[simp] theorem in_places (w : Word n) (i : Fin n) (a : Letter) :
    i ∈ places w a ↔ w i = a := by simp [places]

private theorem room (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card (Letter → Color n k) * 36^n < Fintype.card (Word n) := by
  let d := (2*k+2)*38
  have t := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 36 / 38) (by norm_num)
  have l := t.comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn,hi⟩ := ((eventually_gt_atTop 0).and
    (l.eventually (gt_mem_nhds (show (0:ℝ) < 36/38 by norm_num)))).exists
  change ((n+1 : ℕ):ℝ)^d * (36/38)^(n+1) < 36/38 at hi
  rw [pow_succ, ← mul_assoc] at hi
  have h := lt_of_mul_lt_mul_right (by simpa using hi :
    ((n+1 : ℕ):ℝ)^d * (36/38)^n * (36/38) < 1 * (36/38)) (by norm_num)
  have b : (n+1)^d * 36^n < 38^n := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at h
    exact_mod_cast h
  refine ⟨n,hn,lt_of_le_of_lt (b := (n+1)^d * 36^n) (Nat.mul_le_mul_right _ ?_) ?_⟩
  · have c : (n+1)^(2*k) + 1 ≤ (n+1)^(2*k+1) := by
      rw [pow_succ, Nat.mul_succ]
      have h := Nat.mul_pos (Nat.pow_pos (by omega : 0 < n+1) (n:=2*k)) hn
      omega
    have e : Fintype.card (Color n k) ≤ (n+1)^(2*k+2) := by
      rw [show (n+1)^(2*k+2) = (n+1) * (n+1)^(2*k+1) by rw [pow_succ' _ (2*k+1)]]
      simpa [Color] using Nat.mul_le_mul_left (n+1) c
    simpa [Letter, d, pow_mul] using Nat.pow_le_pow_left e 38
  simpa [Word,Letter] using b

theorem large_words (k : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ C : Finset (Word n), 36^n < #C ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ a, places x a ≠ places y a → k ≤ #(places x a \ places y a) := by
  obtain ⟨n,hn,lt⟩ := room k
  obtain ⟨c,hc⟩ := colors n k
  let f (x : Word n) (a : Letter) := c (places x a)
  obtain ⟨s,hs⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f lt
  refine ⟨n,hn,_,hs,fun x hx y hy a => hc _ _ ?_⟩
  exact congrFun (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) a

end TruthMines.Results.Switching

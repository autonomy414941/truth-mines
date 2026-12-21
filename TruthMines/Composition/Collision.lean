module

public import TruthMines.Composition.Channel

/-!
# The prefix parameter as a multinomial collision probability
-/

@[expose] public section

noncomputable section

namespace TruthMines.Composition

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

variable {q s n : ℕ}

def ties (q s : ℕ) := (univ : Finset (Tuple s (Fin q))).filter balanced

/-- Reciprocal of the probability of equal histograms in two independent
batches of s uniform symbols. -/
def inverseChance (q s : ℕ) := (q:ℝ)^(2*s) / (ties q s).card

theorem ties_pos (hq : 2 ≤ q) (s : ℕ) : 0 < ((ties q s).card : ℝ) := by
  let c : Fin q := ⟨0,by omega⟩
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨fun _ ↦ c,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

theorem prefix_gt (hq : 2 ≤ q) (hs : 2 ≤ s) : 1 < inverseChance q s := by
  let c : Fin q := ⟨0,by omega⟩
  let d : Fin q := ⟨1,by omega⟩
  have hd : d ≠ c := by simp [d,c]
  let w : Tuple s (Fin q) := fun j ↦ if j.1 then c else d
  have hn : w ∉ ties q s := by
    intro h
    have hh := congrFun (mem_filter.mp h).2 c
    simp [half,tally,w,hd,show s ≠ 0 by omega] at hh
  have hl : ties q s ⊂ univ := ⟨subset_univ _,fun h ↦ hn (h (mem_univ _))⟩
  have ht := card_lt_card hl
  simp only [card_univ,Tuple,Fintype.card_fun, Fintype.card_fin,card_slots] at ht
  exact (one_lt_div (ties_pos hq s)).mpr (by exact_mod_cast ht)

def byRow (q s n : ℕ) : Tuple s (Column q n) ≃ (Fin n → Tuple s (Fin q)) where
  toFun w i j := w j i
  invFun v j i := v i j
  left_inv _ := rfl
  right_inv _ := rfl

theorem uniform_energy (q s n : ℕ) :
    energy s (expand (id : Column q n → Column q n)) = ((ties q s).card : ℝ)^n := by
  let w (v : Tuple s (Fin q)) : ℝ := if balanced v then 1 else 0
  have hh : ∑ v, w v = ((ties q s).card : ℝ) := by
    simp [w,ties]
  have he : (∏ _i : Fin n, ∑ v, w v) = ((ties q s).card : ℝ)^n := by simp [hh]
  rw [← he]
  rw [Fintype.prod_sum (fun _ : Fin n ↦ w), ← Equiv.sum_comp (byRow q s n)]
  unfold energy hits
  rw [← sum_boole]
  apply sum_congr rfl
  intro u _
  by_cases hu : Match (expand (id : Column q n → Column q n)) u
  · rw [ite_eq_left hu]
    exact (prod_eq_one (fun i _ ↦ ite_eq_left ((match_iff _ _).mp hu i))).symm
  · rw [ite_eq_right hu]
    rw [match_iff] at hu
    push Not at hu
    obtain ⟨i,hi⟩ := hu
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

end TruthMines.Composition

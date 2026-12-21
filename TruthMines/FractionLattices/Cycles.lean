import TruthMines.FractionLattices.Rounding
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TruthMines.Core.Combinatorics.StrongProductCapacity
import Mathlib.Tactic.Ring

noncomputable section

open Finset SimpleGraph
open TruthMines.Core.Combinatorics
open scoped Classical
namespace TruthMines.FractionLattices

variable {n t b : ℕ}

def fractionGraph (n b : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ Near b x y
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

theorem graph_code (ht : 0 < t) (hb : 0 < b) (a d : ℕ)
    (G : SimpleGraph (Fin (width t b a))) (hG : ∀ {x y}, G.Adj x y → Near b x y) :
    ∃ S : Finset (Fin d → Fin (width t b a)), S.card = count t b a d ∧
      (strongPower G d).IsIndepSet (S : Set _) := by
  obtain ⟨S, hS, hsep⟩ := fraction_code ht hb a d
  refine ⟨S, hS, ?_⟩
  rw [isIndepSet_iff]
  intro x hx y hy hne h
  apply hne
  apply hsep x hx y hy
  intro i
  rcases h.2 i with he | ha
  · rw [he]
    exact Near.refl hb _
  · exact hG ha

/-- A lower bound in every strong power of a fraction graph. -/
theorem fraction_bound (ht : 0 < t) (hb : 0 < b) (a d : ℕ) :
    count t b a d ≤ (strongPower (fractionGraph (width t b a) b) d).indepNum := by
  obtain ⟨S, he, hi⟩ := graph_code ht hb a d (fractionGraph _ b) (fun h => h.2)
  exact he.ge.trans hi.card_le_indepNum

private theorem next_near {x y : Fin n} (h : (x-y).val = 1) : Near 2 x y := by
  have he : (1 : ℤ) ≡ (x.val : ℤ) - y.val [ZMOD n] := by
    have hh : ((x-y).val : ℤ) ≡ (x.val : ℤ) - y.val [ZMOD n] := by
      rw [Fin.val_sub, Int.natCast_emod]
      refine (Int.mod_modEq _ _).trans ?_
      rw [Int.natCast_add, Int.natCast_sub y.isLt.le]
      have h' := (Int.modulus_modEq_zero (n := (n : ℤ))).add_right ((x.val : ℤ) - y.val)
      rw [zero_add] at h'
      convert h' using 1
      ring
    simpa [h] using hh
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp he
  exact ⟨k, by rw [← hk, sub_sub_cancel]; norm_num⟩

theorem cycle_code (ht : 0 < t) (d : ℕ) :
    ∃ S : Finset (Fin d → Fin (2*t+1)), S.card = count t 2 1 d ∧
      (strongPower (cycleGraph (2*t+1)) d).IsIndepSet (S : Set _) := by
  apply graph_code ht (by decide : 0 < 2) 1 d
  intro x y h
  rcases cycleGraph_adj'.mp h with h | h
  · exact next_near h
  · exact (next_near h).symm

theorem cycle_capacity {d u v : ℕ} (ht : 0 < t) (hd : 0 < d) (hv : 0 < v)
    (h : u ^ d < v ^ d * count t 2 1 d) :
    (u : ℝ) / v < shannonCapacity (cycleGraph (2*t+1)) := by
  obtain ⟨S, he, hi⟩ := cycle_code ht d
  exact shannonCapacity_gt_of_indepSet _ hd hi he.ge hv h

theorem cycle41 :
    (203751695 : ℝ) / 10000000 < shannonCapacity (cycleGraph 41) :=
  cycle_capacity (t := 20) (d := 5) (u := 203751695) (v := 10000000)
    (by decide) (by decide) (by decide) (by decide +kernel)

theorem cycle73 :
    (364058182 : ℝ) / 10000000 < shannonCapacity (cycleGraph 73) :=
  cycle_capacity (t := 36) (d := 6) (u := 364058182) (v := 10000000)
    (by decide) (by decide) (by decide) (by decide +kernel)

end TruthMines.FractionLattices

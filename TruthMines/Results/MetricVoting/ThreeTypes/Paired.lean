module

public import TruthMines.Results.MetricVoting.ThreeTypes.Tests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extending the anchored bound to every possible zero of the bias -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {C : Type} [Fintype C] {a : Vec} {p : Lottery C} {L : ℝ} {v w d : I}

theorem expect_mono {f g : C → ℝ} (p : Lottery C) (h : ∀ i, f i ≤ g i) :
    expect p f ≤ expect p g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

namespace Ballots.Pass

variable {E : Ballots C}

theorem one (pass : E.Pass a L p) (ha : ∀ i, 0 ≤ a i) (hl : 0 ≤ L) (i : C) :
    expect p (E.single a i) ≤ L := by
  by_cases h : ∀ k, E.X k ≠ i
  · exact pass.tail ⟨i,h⟩
  push Not at h
  obtain ⟨k,rfl⟩ := h
  exact (pass.leaders k).trans (mul_le_of_le_one_right hl (sub_le_self _ (ha k)))

private theorem second_le (ha : ∀ i, 0 ≤ a i) (i : C) (h : w ≠ d) :
    expect p (E.second a d i) ≤ expect p (E.single a (E.X w)) := by
  refine expect_mono p fun j => sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (mark_mono ?_) (ha r)
  intro hr
  exact hr.2 w h _ (E.top w i)

private theorem pair_le (ha : ∀ i, 0 ≤ a i) {i : C} (h : outPair (E.slot i) d) :
    expect p (E.second a d i) ≤ expect p (E.pair a d) := by
  refine expect_mono p fun j => sum_le_sum fun r _ =>
    mul_le_mul_of_nonneg_left (mark_mono ?_) (ha r)
  intro hr
  refine ⟨hr.1,fun t ht => ⟨ht,fun k hk => ?_⟩⟩
  have he := (h t ht).2 k hk
  simp only [slot,decide_eq_true_eq] at he ⊢
  exact he.trans (E.reached_after hr ht)

theorem joint (pass : E.Pass a L p) (tr : Three v w d)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hl : 0 ≤ L)
    (i : C) (ne : E.X d ≠ i) :
    expect p (E.single a i) + expect p (E.second a d i) ≤ L*(1+a d) := by
  have eq : L*(1-a v)+L*(1-a w) = L*(1+a d) := by
    rw [tr.sum] at hs
    linarith only [congrArg (fun z : ℝ => z*L) hs]
  by_cases hv : E.X v = i
  · subst i
    exact (add_le_add (pass.leaders v)
      ((second_le ha _ tr.jk).trans (pass.leaders w))).trans_eq eq
  by_cases hw : E.X w = i
  · subst i
    rw [add_comm]
    exact (add_le_add ((second_le ha _ tr.ik).trans (pass.leaders v))
      (pass.leaders w)).trans_eq eq
  have tail : ∀ k, E.X k ≠ i := by
    intro k
    rcases tr.cases k with rfl|rfl|rfl <;> assumption
  by_cases h : outPair (E.slot i) d
  · exact (add_le_add (pass.one ha hl i) ((pair_le ha h).trans (pass.pairs d))).trans_eq (by ring)
  exact pass.anchors d ⟨i,tail⟩ h

end Ballots.Pass

end TruthMines.MetricVoting.ThreeTypes

module

public import TruthMines.Results.OddGirthOrder.Packing
import Mathlib.Tactic.Linarith

/-!
# An improvement of the leading constant in the odd-girth order bound

Ngoc and Tuza asked for the smallest asymptotic constant relating the
odd girth of a 4-chromatic graph to the square root of its order. We show
that the constant 2 can be decreased by a fixed amount.

The graph and its cycles, lengths, and proper colorings are Mathlib's.
The statement allows arbitrary finite simple graphs, including
disconnected graphs, without any condition on even cycles.
-/

@[expose] public noncomputable section

open SimpleGraph

namespace TruthMines.Results.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k m : ℕ}

private theorem colorable_of_small (hm : 100 ≤ m)
    (hg : LongOddWalks G (1000*m)) (hn : Fintype.card V ≤ 1005100*m^2) :
    G.Colorable 3 := by
  classical
  apply colorable_iff_forall_connectedComponent.mpr
  intro C
  have hc : Fintype.card C ≤ Fintype.card V :=
    Fintype.card_le_of_injective (fun v : C ↦ v.val) Subtype.val_injective
  obtain ⟨S, b, hs⟩ := exists_minimum C.toSimpleGraph
  apply Small.colorable (S := S) (b := b) (m := m)
  refine ⟨hm, C.connected_toSimpleGraph, ?_, hs, hc.trans hn⟩
  intro x p ho
  have h := hg _ (p.map C.toSimpleGraph_hom) (by rwa [Walk.length_map])
  rwa [Walk.length_map] at h

/-- If all odd cycles have length at least 2k+1 and the graph is not
3-colorable, its order is strictly greater than 1005100 times the square
of the integer part of (k−1)/1000. -/
theorem order_gt_proof (hk : 100001 ≤ k)
    (hg : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2*k+1 ≤ p.length)
    (hχ : ¬ G.Colorable 3) :
    1005100 * ((k-1)/1000)^2 < Fintype.card V := by
  by_contra! h
  apply hχ
  apply colorable_of_small (m := (k-1)/1000) (by omega) _ h
  apply longOddWalks_of_cycles
  intro x p hp ho
  have := hg x p hp ho
  omega

/-- A fixed improvement over a leading coefficient of one in the
quadratic order bound for 4-chromatic graphs of odd girth at least 2k+1. -/
theorem order_bound_proof (hk : 21000000 ≤ k)
    (hg : ∀ (x : V) (p : G.Walk x x), p.IsCycle → Odd p.length → 2*k+1 ≤ p.length)
    (hχ : 4 ≤ G.chromaticNumber) :
    201 * k^2 ≤ 200 * Fintype.card V := by
  have h : ¬G.Colorable 3 := by
    intro hc
    have := hχ.trans (chromaticNumber_le_iff_colorable.mpr hc)
    exact (by decide : ¬ (4 : ℕ∞) ≤ ↑(3 : ℕ)) this
  let n := (k-1)/1000
  have hn : 1005100*n^2 < Fintype.card V := order_gt_proof (by omega) hg h
  have h₁ : k ≤ 1000*n + 1000 := by unfold n; omega
  have h₂ : 20999 ≤ n := by unfold n; omega
  have h₃ := Nat.mul_self_le_mul_self h₁
  nlinarith only [hn, h₂, h₃]

end TruthMines.Results.OddGirthOrder

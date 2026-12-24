module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting rooted connected witnesses by tours

A connected component with at least `k+1` vertices has, starting at any of
its vertices, a closed tour of length exactly `2k` visiting exactly `k+1`
vertices. At each step we insert a two-edge excursion into an existing tour.
There is no enumeration of labeled spanning trees and no factorial loss.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
private theorem closed_reachable {S : Finset V}
    (hS : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {u v : V}
    (w : G.Walk u v) (h : u ∈ S) : v ∈ S := by
  induction w with
  | nil => exact h
  | cons e _ ih => exact ih (hS _ h _ e)

omit [Fintype V] in
private theorem tour_extend {r a b : V} (w : G.Walk r r)
    (ha : a ∈ w.support) (hab : G.Adj a b) (hb : b ∉ w.support) :
    ∃ z : G.Walk r r, z.length = w.length + 2 ∧
      z.support.toFinset.card = w.support.toFinset.card + 1 := by
  let l := w.takeUntil a ha
  let t := w.dropUntil a ha
  have hlt : l.append t = w := w.take_spec ha
  let z := l.append (hab.toWalk.append (hab.symm.toWalk.append t))
  refine ⟨z, ?_, ?_⟩
  · have hl := congrArg Walk.length hlt
    simp only [Walk.length_append] at hl
    simp only [z, Walk.length_append, Adj.length_toWalk]
    omega
  · have hs : z.support.toFinset = insert b w.support.toFinset := by
      ext x
      have mem (y : V) : y ∈ w.support ↔ y ∈ l.support ∨ y ∈ t.support := by
        rw [← hlt, Walk.mem_support_append_iff]
      simp only [z, List.mem_toFinset, Finset.mem_insert, Walk.mem_support_append_iff,
        Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false, mem]
      have al := l.end_mem_support
      have xa : x = a → x ∈ l.support := by rintro rfl; exact al
      tauto
    rw [hs, Finset.card_insert_of_notMem (by simpa using hb)]

/-- From any sufficiently large reachable component at `r`, choose exactly
`k+1` vertices visited by a single precisely bounded closed walk. -/
theorem exists_rooted_tour (r : V) (k : ℕ) [DecidablePred (G.Reachable r)]
    (h : k + 1 ≤ (Finset.univ.filter (G.Reachable r)).card) :
    ∃ w : G.Walk r r, w.length = 2*k ∧ w.support.toFinset.card = k+1 := by
  classical
  induction k with
  | zero => exact ⟨.nil, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, hc⟩ := ih (by omega)
    let S := w.support.toFinset
    have hex : ∃ a ∈ S, ∃ b, G.Adj a b ∧ b ∉ S := by
      by_contra! hclosed
      have sub : Finset.univ.filter (G.Reachable r) ⊆ S := by
        intro y hy
        obtain ⟨p⟩ := (Finset.mem_filter.mp hy).2
        exact closed_reachable G hclosed p (by simp [S])
      have hh := Finset.card_le_card sub
      change _ ≤ w.support.toFinset.card at hh
      omega
    obtain ⟨a,ha,b,hab,hb⟩ := hex
    obtain ⟨z,hz,hcard⟩ := tour_extend G w (by simpa [S] using ha) hab (by simpa [S] using hb)
    exact ⟨z, by omega, by omega⟩

omit [Fintype V] in
/-- The number of walks of length `n` between specified endpoints is at most
the uniform degree bound raised to `n`. -/
theorem walk_count_le [G.LocallyFinite] (D : ℕ) (hD : ∀ u, G.degree u ≤ D)
    (n : ℕ) (u v : V) : (G.finsetWalkLength n u v).card ≤ D^n := by
  induction n generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst v; simp [SimpleGraph.finsetWalkLength]
    · simp [SimpleGraph.finsetWalkLength, h]
  | succ n ih =>
    classical
    rw [SimpleGraph.finsetWalkLength]
    calc
      _ ≤ ∑ w : G.neighborSet u, (G.finsetWalkLength n w v).card :=
        (Finset.card_biUnion_le).trans_eq (by simp)
      _ ≤ ∑ _w : G.neighborSet u, D^n := Finset.sum_le_sum fun w _ => ih w v
      _ = G.degree u * D^n := by simp [G.card_neighborSet_eq_degree u]
      _ ≤ D^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (hD u)

end TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex

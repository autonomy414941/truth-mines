module

public import TruthMines.ShortLaw.Descent
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Superlinear length of laws for the symmetric group

For each C the shortest nonidentity two-variable law in S_N has
length greater than C N for all sufficiently large N. This resolves
the superlinearity question in Beker, Milićević and Mrazović,
arXiv:2607.08557, §1. The recursive threshold is very large.
The quasipolynomial upper bound of Kozma and Thom, arXiv:1403.2324,
leaves the precise rate open.

## Proof guide

Write n for word length and N for the degree of the permutation action.
It suffices to realize a nonclosed walk on at most N vertices. A reduced
word always works on n+1 vertices. The issue is to make the cost an
arbitrarily small fraction of n.

* Paths constructs permutations from a labeling of the vertices of the
  walk. Equal labels must have consistent successors and predecessors
  for each generator.
* Runs through Reserve put long P-periodic stretches on short cycles.
  Maximal stretches overlap in fewer than P letters. Near a possible
  junction we keep track of the actual letters of both continuations
  until they diverge. All unaffected vertices are still available.
* Supply through Packing charge overlapping subwords of a reference
  path only for the path itself. Distinct entry and exit vertices on
  that path suffice when both flanking letters differ. Optimize the
  number of unrepresented vertices plus K times the reference cost.
  A profitable collection of replacements would contradict optimality.
* Density through Capture test this optimum at separated length ranges.
  A nearby copy of a short window either matches very far on one side,
  giving a longer periodic stretch, or yields a maximal match with
  both flanks different. Frequent copies of the larger window allow
  arbitrary placement away from earlier requests. An endpoint blocking
  one of these matches can be charged only a bounded total across all
  ranges. See shadow_bound, capture and one_scale.
* Obstruction through Descent suppose a short law exists. Unless the
  periodic mass grows, a test with few blocked positions leaves very
  few vertices unrepresented, yielding a small nonclosed walk. Iterate
  the required increase in mass until it would exceed the word length.
  Thresholds are chosen backwards from the last density level.
* This module translates the conclusion to the standard free group.
  The walk convention reads left to right. Inverting the images of both
  generators identifies the initial state with the product of the
  letters applied to the terminal state.
-/

@[expose] public section

open Finset

noncomputable section

namespace TruthMines.ShortLaw

private def readWord : List Sym → Tape
  | [] => fun _ => (false,true)
  | a::L => fun i => Nat.casesOn i a (fun j => readWord L j)

private theorem read_reduced (L : List Sym) (h : FreeGroup.IsReduced L) :
    Reduced (readWord L) L.length := by
  induction L with
  | nil => simp [Reduced]
  | cons a L ih =>
    have ht : FreeGroup.IsReduced L := by
      cases L with
      | nil => exact List.IsChain.nil
      | cons b L => exact (List.isChain_cons_cons.mp h).2
    intro i hi
    cases i with
    | succ j =>
      simp only [List.length_cons] at hi
      exact ih ht j (by omega)
    | zero =>
      cases L with
      | nil => simp at hi
      | cons b L =>
        change b ≠ bar a
        intro he
        subst b
        have hg := (List.isChain_cons_cons.mp h).1 rfl
        simp [bar] at hg

private theorem reading {N : ℕ} (σ : Bool → Equiv.Perm (Fin N)) (L : List Sym)
    (x : ℕ → Fin N)
    (h : ∀ i, i < L.length → x (i+1) =
      if (readWord L i).2 then σ (readWord L i).1 (x i)
      else (σ (readWord L i).1).symm (x i)) :
    x 0 = FreeGroup.lift (fun b => (σ b)⁻¹) (FreeGroup.mk L) (x L.length) := by
  induction L generalizing x with
  | nil => simp
  | cons a L ih =>
    have ht := ih (fun i => x (i+1)) (fun i hi => h (i+1) (by simp [hi]))
    change x 1 = _ at ht
    have hg := h 0 (by simp)
    rw [FreeGroup.lift_mk] at ht
    rw [FreeGroup.lift_mk,List.map_cons,List.prod_cons,List.length_cons,Equiv.Perm.mul_apply,
      ← ht]
    cases a with
    | mk b s =>
      cases s
      · change x 1 = (σ b).symm (x 0) at hg
        simp [hg]
      change x 1 = σ b (x 0) at hg
      simp [hg]

/-- Every nonidentity law has superlinear reduced length. The two
generators are indexed by Bool. The hypothesis ranges over all pairs
of permutations, with no restriction on the generated subgroup. -/
theorem symmetric_group_laws (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ w : FreeGroup Bool, w ≠ 1 →
      (∀ σ : Bool → Equiv.Perm (Fin N), FreeGroup.lift σ w = 1) →
      C*N < w.toWord.length := by
  refine ⟨cutoffLaw C,?_⟩
  intro N hN w hw h
  have hn : w.toWord ≠ [] := fun he => hw (FreeGroup.toWord_eq_nil_iff.mp he)
  apply superlinear (read_reduced _ FreeGroup.isReduced_toWord) (List.length_pos_iff.mpr hn)
    _ hN
  intro σ x hx
  have he := reading σ w.toWord x hx
  rw [FreeGroup.mk_toWord, h] at he
  exact he

end TruthMines.ShortLaw

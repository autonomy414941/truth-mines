module

public import Mathlib.Basic.Real.Basic
public import TruthMines.Core.Automata.Compression

/-!
# Statements for avoid-or-compress in terms of missing states
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.DenseCompression


/-- Pure compression once the state count is a sufficiently large
multiple of the defect. Reachability of S is unnecessary. -/
def Claim.compress_dense.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ C : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsStronglyConnected → A.IsSynchronizing → ∀ (S : Finset Q) (m : ℕ),
      1 < S.card → S.card + m = Fintype.card Q → C ≤ m → C*m ≤ Fintype.card Q →
      ∃ w : List α, #(A.image S w) < S.card ∧ (w.length : ℝ) ≤ (1/3 + ε) * (m : ℝ)^2

/-- **Avoid-or-compress bound uniform in defect.** For every positive ε
and all sufficiently large m, in every strongly connected synchronizing
automaton with n states, if S has size n−m and B is a nonempty proper
subset of S, a word of length at most both n−|B| and (1/3+ε)m² omits
a point of B from the image of S or strictly compresses S. -/
def Claim.avoid_or_compress.{u, v} : Prop :=
  ∀ (ε : ℝ), 0 < ε →
    ∃ M : ℕ, ∀ {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q] (A : Automaton Q α),
      A.IsStronglyConnected → A.IsSynchronizing → ∀ (S B : Finset Q) (m : ℕ),
      S.card + m = Fintype.card Q → M ≤ m → B.Nonempty → B ⊂ S →
      ∃ w : List α, w.length ≤ Fintype.card Q - B.card ∧
        (w.length : ℝ) ≤ (1/3 + ε) * (m : ℝ)^2 ∧
        (¬ B ⊆ A.image S w ∨ #(A.image S w) < S.card)

end TruthMines.Results.DenseCompression

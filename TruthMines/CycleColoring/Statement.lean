module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Symmetric one-dependent proper colorings of cycles

Cylinder equations for Holroyd, Hutchcroft and Levy, *Finitely dependent
cycle coloring* (Electron. Commun. Probab. 23 (2018)), §6(i).

The length of a word is the size of its cycle. The construction also works
for size two, where the edge is read in both directions. Each entry of
`blocks` specifies a consecutive interval of observed colors, preceded by
one unspecified site. Empty intervals allow runs of unspecified sites.
After a cyclic rotation this describes every proper subset of a cycle.
-/

namespace TruthMines.CycleColoring

@[expose] public noncomputable section

variable {α : Type} [Fintype α]

/-- Cylinder weight after summing over the missing sites in cyclic order.
The prefix is used only to accumulate the completed part of the word. -/
def marginal (p : List α → ℝ) : List α → List (List α) → ℝ
  | u, [] => p u
  | u, w :: ws => ∑ i : α, marginal p (u ++ i :: w) ws

/-- A single rotation- and color-invariant family for all sizes. The last
equation is one-dependence in joint cylinder form. In particular, if two
sets of sites have graph distance greater than one, each interval in their
union belongs to just one of the sets, so the joint probability is the
product of the two marginal probabilities. The all-empty instance gives
total mass one on each cycle. -/
structure CycleLaws (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  rotate (i w) : p (i :: w) = p (w ++ [i])
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (List α))
      (h : 2 ≤ blocks.length + blocks.flatten.length) :
    marginal p [] blocks = (blocks.map c).prod

end
end TruthMines.CycleColoring

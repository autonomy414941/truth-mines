module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Symmetric one-dependent proper colorings of cycles

Cylinder equations for Holroyd, Hutchcroft and Levy, *Finitely dependent
cycle coloring* (Electron. Commun. Probab. 23 (2018), Paper No. 64,
`arXiv:1707.09374`), §6(i).

The length of a word is the size of its cycle. While §6(i) is posed for cycle
lengths `n ≥ 3`, the construction also works for `n = 2`, where the edge is
read in both directions (words of length `≤ 1` are unconstrained by
`independent` apart from nonnegativity and symmetry). Each entry of `blocks`
specifies a consecutive interval of observed colors, preceded by one
unspecified site. Empty intervals allow runs of unspecified sites. After a
cyclic rotation this describes every proper subset of a cycle.
-/

@[expose] public section

namespace TruthMines.Results.CycleColoring

variable {α : Type} [Fintype α]

/-- Cylinder weight after summing over the missing sites in cyclic order.
The prefix is used only to accumulate the completed part of the word. -/
noncomputable def marginal (p : List α → ℝ) : List α → List (List α) → ℝ
  | u, [] => p u
  | u, w :: ws => ∑ i : α, marginal p (u ++ i :: w) ws

/-- A single dihedral- and color-invariant family for all cycle sizes `n ≥ 2`.
The last equation is one-dependence in joint cylinder form. In particular, if
two sets of sites have graph distance greater than one, each interval in their
union belongs to just one of the sets, so the joint probability is the product
of the two marginal probabilities. The all-empty instance gives total mass one
on each cycle of size at least two. -/
structure CycleLaws (p c : List α → ℝ) : Prop where
  empty : c [] = 1
  nonneg (w) : 0 ≤ p w
  rotate (i w) : p (i :: w) = p (w ++ [i])
  reverse (w) : p w.reverse = p w
  proper (i w) : p (i :: i :: w) = 0
  symmetric (e : Equiv.Perm α) (w) : p (w.map e) = p w
  independent (blocks : List (List α))
      (h : 2 ≤ blocks.length + blocks.flatten.length) :
    marginal p [] blocks = (blocks.map c).prod

/-- For every `q ≥ 5` there are dihedral- and color-symmetric one-dependent
proper `q`-colorings of all cycles, with common interval marginals. -/
def Claim.one_dependent_cycles : Prop :=
  ∀ (q : ℕ), 5 ≤ q → ∃ p c : List (Fin q) → ℝ, CycleLaws p c

end TruthMines.Results.CycleColoring

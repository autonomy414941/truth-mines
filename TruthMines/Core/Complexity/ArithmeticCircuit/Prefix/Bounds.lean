module

public import TruthMines.Core.Complexity.ArithmeticCircuit.Prefix.Semantics

/-!
# Two prefix-network modes: work budgets and the one-tick reserve

Only modes zero and one of the Ladner--Fischer family are necessary for
their minimum-depth forward prefix circuit. A tight node scans two halves;
the left half may use one extra layer, but its final output may not. A
relaxed node scans consecutive pairs; an odd final singleton is carried
unchanged, saving the gate that an artificial padding input would cost.
-/

@[expose] public section
set_option autoImplicit false
namespace TruthMines.Core.Complexity.DivisionFree.Prefix

/-- Bridges added by grouping consecutive input pairs and reinstating the
missing outputs. The last odd singleton is already a recursive output. -/
def pairWork (n : ℕ) := if n%2=0 then n-1 else n-2

/-- Work budgets of the tight and relaxed gate arrays, for every width. -/
def counts (n : ℕ) : ℕ × ℕ :=
  if _h : n≤1 then (0,0)
  else let lo := (n+1)/2; let hi := n/2
       ((counts lo).2 + (counts hi).1 + hi, (counts lo).1 + pairWork n)
termination_by n
decreasing_by all_goals omega

theorem counts_step {n : ℕ} (hn : 2≤n) :
    counts n =
    ((counts ((n+1)/2)).2 + (counts (n/2)).1 + n/2,
     (counts ((n+1)/2)).1 + pairWork n) := by
  rw [counts]; simp [show ¬n≤1 by omega]

/-- Keep a linear amount of work in both modes, without rounding the input
up to a power of two. Such padding would not prove the published 4n bound. -/
theorem counts_linear (n : ℕ) (hn : 0<n) :
    (counts n).1 ≤ 4*n-3 ∧ (counts n).2 ≤ 3*n-2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n≤1
    · have e : n=1 := by omega
      subst n; rw [counts]; decide
    · have h2 : 2≤n := by omega
      have ⟨a,b⟩ := ih ((n+1)/2) (by omega) (by omega)
      have ⟨c,_⟩ := ih (n/2) (by omega) (by omega)
      rw [counts_step h2]
      dsimp only
      unfold pairWork
      split <;> constructor <;> omega

/-- The larger half loses exactly one sharp tick. This is also the last
output deadline in the relaxed network, so it can feed the right half. -/
theorem half_clocks {n : ℕ} (hn : 2≤n) :
    Nat.clog 2 ((n+1)/2)+1 = Nat.clog 2 n ∧
    Nat.clog 2 (n/2)+1 ≤ Nat.clog 2 n := by
  have h := Nat.clog_of_two_le (by decide : 1<2) hn
  rw [show n+2-1=n+1 by omega] at h
  have le := Nat.clog_monotone 2 (show n/2≤(n+1)/2 by omega)
  omega

end TruthMines.Core.Complexity.DivisionFree.Prefix

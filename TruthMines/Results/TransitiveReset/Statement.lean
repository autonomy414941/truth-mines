module

public import TruthMines.Core.Automata.Basic

/-!
# Statement for Synchronization with Transitive Permutation Letters and Subpolynomial Defect

States the finite subcubic reset threshold bound `m * rt(A) ≤ 3 n^3` for
synchronizing automata whose permutation letters act transitively and whose
letters have defect at most `d`.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.TransitiveReset

abbrev Letter {Q α : Type*} (A : Automaton Q α) :=
  {a : α // Function.Injective (fun x => A.step x a)}

def forward {Q α : Type*} (A : Automaton Q α) : Automaton Q (Letter A) :=
  ⟨fun x a => A.step x a.val⟩

def Transitive {Q α : Type*} (A : Automaton Q α) :=
  (forward A).IsStronglyConnected

def Defect {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ a : α, Fintype.card Q ≤ #(A.image univ [a]) + d

def allowance (K B D U : ℕ) := 4 * K * B * D * U ^ 2

def increase (K B D U : ℕ) := U + K * (U * allowance K B D U) * B

def finalSize (K B D : ℕ) : ℕ → ℕ → ℕ
  | U, 0 => U
  | U, h + 1 => finalSize K B D (increase K B D U) h

def step (r K B D a : ℕ) := a + (a * r) ^ 2 + finalSize K B D (B * a) K

def limit (r K B D : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => step r K B D (limit r K B D i)

def saving (r q : ℕ) := 3 * 2 ^ r * q

def rate (r : ℕ) := (2 ^ r) ^ 2 + 1

def threshold (r q : ℕ) :=
  saving r q * limit r (2 ^ r) (rate r * r) (saving r q) (2 ^ r + 1)

/-! ## Claims -/

/-- A finite form of the subcubic bound with subpolynomial defect. -/
def Claim.transitive_reset_bound.{u_1, u_2} : Prop :=
  ∀ {Q : Type u_1} {α : Type u_2} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {d m : ℕ} (A : Automaton Q α),
    Transitive A → A.IsSynchronizing → Defect A d →
    0 < m → threshold (2 * m) m ≤ Fintype.card Q →
    m * (d + 3) ^ (2 * m) ≤ Fintype.card Q →
    m * A.resetThreshold ≤ 3 * Fintype.card Q ^ 3

end TruthMines.Results.TransitiveReset

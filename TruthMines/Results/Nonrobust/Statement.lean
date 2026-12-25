module

public import TruthMines.Core.Distributed.WaitFreeSystems

/-!
# Statements for Nonrobustness of the Deterministic Wait-Free Consensus Hierarchy

Declares single-type consensus solvability (`Can`), single-location register reads (`SingleReads`),
joint two-type consensus solvability (`Together`), finite deterministic types (`FiniteType`), and
the main claim (`Claim.nonrobust`).
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

/-- Single-type consensus with arbitrarily initialized copies and registers.
The impossibilities below hold even with snapshots and the log helpers. -/
def Can (P : Type) (T : Object) : Prop :=
  ∃ (I R V S : Type) (M : System P ⟨I,fun _ => T,R,V⟩ S Bool), M.Solves

/-- The selected register location is determined before the read. -/
def SingleReads {P S : Type} {K : Kit} (M : System P K S Bool) : Prop :=
  ∀ (p : P) (s : S) (f : (K.Key → K.Msg) → S),
    M.next p s = .ask .read f → ∃ k, ∀ a b, a k = b k → f a = f b

/-- The positive witness uses only the two types and individual registers.
Every returned bit belongs to a participating process. -/
def Together (P : Type) (T U : Object) : Prop :=
  ∃ (K : Kit) (_ : ∀ i, K.obj i = T ∨ K.obj i = U) (S : Type) (M : System P K S Bool),
    M.Ordinary ∧ SingleReads M ∧ M.Solves ∧
    ∀ u l p d, M.Decided (M.run u l) p d → ∃ q ∈ l, u q = d

/-- A deterministic object type with finite state, operation, and reply spaces. -/
def FiniteType (T : Object) : Prop := Finite T.State ∧ Finite T.Op ∧ Finite T.Reply

/-- At one finite process count, two finite, total deterministic object types
solve wait-free binary consensus jointly although neither suffices alone. -/
def Claim.nonrobust : Prop :=
  ∃ (P : Type) (_ : Fintype P) (T U : Object), Fintype.card P = 8912896 ∧
    FiniteType T ∧ FiniteType U ∧ ¬ Can P T ∧ ¬ Can P U ∧ Together P T U

end TruthMines.Results.Nonrobust

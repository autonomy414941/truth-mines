module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.Computable

/-!
# Is `k`-Clique fixed-parameter tractable?  Formal statement

`k`-Clique is fixed-parameter tractable when one deterministic machine decides, for every graph
on `n` vertices and every `k`, whether the graph has a clique on `k` vertices, in at most
`f k * (n + 1) ^ C` steps, for a computable `f : ℕ → ℕ` and a constant `C`.  Since `k`-Clique is
`W[1]`-complete under fpt-reductions (Downey and Fellows, 1995), this is the statement
`FPT = W[1]`, and its negation is `FPT ≠ W[1]`.

The machine model is Mathlib's `Turing.FinTM2` with step-counted time, with every stack alphabet
finite, as for a textbook machine.  (Mathlib requires this only of the input stack.)  An instance
is given by `k` in unary, a separator, and the adjacency matrix in row-major order.

This file only states the problem.  `KCliqueFPT` is open in both directions; nothing here proves
or refutes it.
-/

@[expose] public section

namespace TruthMines.FptVsW1

open Turing

/-- An instance of the clique problem: a parameter `k` and a graph on `n` labelled vertices. -/
structure CliqueInstance where
  /-- the size of the clique that is sought -/
  k : ℕ
  /-- the number of vertices -/
  n : ℕ
  /-- the graph -/
  G : SimpleGraph (Fin n)

namespace CliqueInstance

open Classical in
/-- The adjacency matrix in row-major order, `n * n` bits. -/
noncomputable def adjacencyBits (I : CliqueInstance) : List Bool :=
  (List.finRange I.n).flatMap fun i => (List.finRange I.n).map fun j => decide (I.G.Adj i j)

/-- The input word: `k` in unary, a separator, the adjacency matrix. -/
noncomputable def code (I : CliqueInstance) : List (Option Bool) :=
  List.replicate I.k (some true) ++ none :: I.adjacencyBits.map some

open Classical in
/-- Whether the graph has a clique on `k` vertices. -/
noncomputable def hasClique (I : CliqueInstance) : Bool :=
  decide (¬ I.G.CliqueFree I.k)

theorem hasClique_eq_true_iff (I : CliqueInstance) :
    I.hasClique = true ↔ ∃ s : Finset (Fin I.n), I.G.IsNClique I.k s := by
  simp only [hasClique, decide_eq_true_eq]
  exact not_forall_not

theorem length_adjacencyBits (I : CliqueInstance) : I.adjacencyBits.length = I.n * I.n := by
  simp [adjacencyBits, List.length_flatMap]

theorem length_code (I : CliqueInstance) : I.code.length = I.k + 1 + I.n * I.n := by
  simp only [code, List.length_append, List.length_replicate, List.length_cons, List.length_map,
    length_adjacencyBits]
  omega

end CliqueInstance

/-- The output word for a decision: a single bit. -/
def bitCode (b : Bool) : List Bool := [b]

/-- The machine `M` decides the clique problem, and on the instance `I` it halts within `T I`
steps. -/
def DecidesCliqueWithin (M : TM2ComputableAux (Option Bool) Bool) (T : CliqueInstance → ℕ) :
    Prop :=
  ∀ I : CliqueInstance,
    Nonempty (TM2OutputsInTime M.tm (I.code.map M.inputAlphabet.invFun)
      (some ((bitCode I.hasClique).map M.outputAlphabet.invFun)) (T I))

/-- `k`-Clique is fixed-parameter tractable: one machine with finite alphabets decides every
instance within `f k * (n + 1) ^ C` steps, for a computable `f` and a constant `C`. -/
def KCliqueFPT : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) Bool) (f : ℕ → ℕ) (C : ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧ Computable f ∧
      DecidesCliqueWithin M fun I => f I.k * (I.n + 1) ^ C

/-- The clique problem, with `k` part of the input, is decidable by a machine with finite
alphabets in time polynomial in the length of the input word. -/
def CliqueInP : Prop :=
  ∃ (M : TM2ComputableAux (Option Bool) Bool) (p : Polynomial ℕ),
    (∀ i, Finite (M.tm.Γ i)) ∧ DecidesCliqueWithin M fun I => p.eval I.code.length

end TruthMines.FptVsW1

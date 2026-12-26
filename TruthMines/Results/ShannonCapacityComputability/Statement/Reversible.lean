module

public import TruthMines.Core.Combinatorics.StrongProductCapacity
public import TruthMines.Results.ShannonCapacityComputability.Statement.NPO

/-!
# Reversible-Automaton Capacity Statements for Shannon Capacity Computability

Defines operational reversible graph automata (`ReversibleGraphAutomaton`), accepted word sets
(`acceptedWords`), distinguishability (`IsDistinguishable`), word and language growth rates
(`wordRate`, `growthRate`), unrestricted reversible capacity (`reversibleCapacity`), vertex
transitivity (`IsVertexTransitive`), strongly connected normal-form automata and Algorithm 1
(`IsStronglyConnectedDFA`, `ConfusableToDiag`, `PassesAlgorithm1`, `singleStateAutomaton`), and
normal-form reversible capacity (`sccReversibleCapacity`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph Filter TruthMines.Core.Combinatorics

noncomputable section

/-- Multi-step execution of a `k`-state reversible partial DFA along a list of symbols. -/
def runList {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) :
    List V → Fin k → Option (Fin k)
  | [], s => some s
  | g :: w, s => (M.step g s).bind (runList M w)

/-- Execution of `M` on an `n`-letter word `f : Fin n → V` via `List.ofFn f`. -/
def runWord {V : Type*} {k n : ℕ} (M : ReversiblePartialDFA V k)
    (f : Fin n → V) (s : Fin k) : Option (Fin k) :=
  runList M (List.ofFn f) s

/-- An operational `k`-state reversible partial DFA with designated initial state and accepting
state set (Meiburg `arXiv:2403.10985v1`, §2 & §5). -/
structure ReversibleGraphAutomaton (V : Type*) (k : ℕ) where
  dfa : ReversiblePartialDFA V k
  init : Fin k
  accept : Finset (Fin k)

/-- The finite set `L(n)` of `n`-letter words over `V` accepted by `A`. -/
def acceptedWords {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) (n : ℕ) : Finset (Fin n → V) :=
  open Classical in
  Finset.univ.filter fun f : Fin n → V =>
    ∃ q ∈ A.accept, runWord A.dfa f A.init = some q

/-- Meiburg Definition 2.1: `A` recognizes a distinguishable (zero-error) graph language on `G`
iff for every word length `n`, its accepted `n`-letter words form an independent set in
`strongPower G n` (`G^{\boxtimes n}`). -/
def IsDistinguishable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (A : ReversibleGraphAutomaton V k) : Prop :=
  ∀ n : ℕ, (strongPower G n).IsIndepSet (acceptedWords A n : Set (Fin n → V))

/-- Normalized length-`n` rate `|L(n)|^{1/n}` of `A`. -/
def wordRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) (n : ℕ) : ℝ :=
  ((acceptedWords A n).card : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Meiburg Definition 2.2: growth rate `limsup_{n → ∞} |L(n)|^{1/n}` of the regular language
recognized by `A`. -/
def growthRate {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : ReversibleGraphAutomaton V k) : ℝ :=
  Filter.limsup (wordRate A) Filter.atTop

/-- Set of growth rates attained by finite reversible partial DFAs recognizing distinguishable
languages on `G` (Meiburg `arXiv:2403.10985v1`, §5). -/
def reversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (A : ReversibleGraphAutomaton V k),
      IsDistinguishable G A ∧ r = growthRate A }

/-- Meiburg Section 5: the reversible capacity `Θ_REV(G)` of a finite simple graph `G`, defined as
the supremum of language growth rates over all finite reversible partial DFAs recognizing
distinguishable (zero-error) graph languages on `G`. -/
def reversibleCapacity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  sSup (reversibleGrowthScoreSet G)

/-- A simple graph `G` is vertex-transitive if its automorphism group `G ≃g G` acts transitively
on its vertex type `V`. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- After discarding the absorbing sink `none`, a `k`-state reversible partial DFA `M` is strongly
connected if every state `t` is reachable from every state `s` via some input word
(Meiburg `arXiv:2403.10985v1`, Section 3.1, Theorem 4). -/
def IsStronglyConnectedDFA {V : Type*} {k : ℕ} (M : ReversiblePartialDFA V k) : Prop :=
  ∀ s t : Fin k, ∃ w : List V, runList M w s = some t

/-- Declarative backwards-reachability relation corresponding to the least fixed-point set `Final`
computed by Meiburg's Section 3.3 Algorithm 1. -/
def ConfusableToDiag {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (M : ReversiblePartialDFA V k) (s₁ s₂ : Fin k) : Prop :=
  ∃ (w₁ w₂ : List V) (q : Fin k),
    List.Forall₂ (fun a b => a = b ∨ G.Adj a b) w₁ w₂ ∧
      runList M w₁ s₁ = some q ∧ runList M w₂ s₂ = some q

/-- Declarative acceptance predicate of Meiburg's Section 3.3 Algorithm 1. -/
def PassesAlgorithm1 {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (M : ReversiblePartialDFA V k) : Prop :=
  ∀ (s : Fin k) (g h : V), G.Adj g h →
    ∀ t₁ t₂ : Fin k, M.step g s = some t₁ → M.step h s = some t₂ →
      ¬ ConfusableToDiag G M t₁ t₂

/-- Meiburg's Section 3.2 Theorem 6 normal-form automaton attached to a reversible partial DFA `M`
and state `s₀ : Fin k`, with `init = s₀` and single accepting state `accept = {s₀}`. -/
def singleStateAutomaton {V : Type*} {k : ℕ}
    (M : ReversiblePartialDFA V k) (s₀ : Fin k) : ReversibleGraphAutomaton V k where
  dfa := M
  init := s₀
  accept := {s₀}

/-- Set of growth rates attained by strongly connected finite reversible partial DFAs with a single
accepting state equal to the initial state (`accept = {s₀}`) passing Meiburg's Section 3.3
Algorithm 1. -/
def sccReversibleGrowthScoreSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Set ℝ :=
  { r : ℝ | ∃ (k : ℕ) (M : ReversiblePartialDFA V k) (s₀ : Fin k),
      IsStronglyConnectedDFA M ∧ PassesAlgorithm1 G M ∧
      r = growthRate (singleStateAutomaton M s₀) }

/-- Meiburg Section 3 normal-form reversible capacity `Θ_REV^{SCC}(G)`: supremum of growth rates
over strongly connected finite reversible partial DFAs with `accept = {init}` passing Algorithm 1. -/
def sccReversibleCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sSup (sccReversibleGrowthScoreSet G)

end

end TruthMines.Results.ShannonCapacityComputability

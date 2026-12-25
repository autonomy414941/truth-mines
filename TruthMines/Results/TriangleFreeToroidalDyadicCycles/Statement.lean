module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Short power-of-two cycles in triangle-free polyhedral orientable surface maps

This module defines orientable rotation systems (`CyclicNeighbors`), their face
boundary orbits (`faceStep`, `Face`), Euler characteristic (`eulerCharacteristic`),
the polyhedral embedding condition (`IsPolyhedral`), cycle length existence
(`HasCycleLength`, `HasShortDyadicCycle`), and the three target claims for
Erdős Problem #64 on triangle-free polyhedral orientable maps of nonnegative
Euler characteristic (in particular toroidal maps).
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

/-- At each vertex, a single cyclic permutation orders its outgoing darts. -/
structure CyclicNeighbors {V : Type*} (G : SimpleGraph V) where
  next : Equiv.Perm G.Dart
  preservesTail : ∀ d : G.Dart, (next d).fst = d.fst
  orbitOnTail : ∀ d e : G.Dart, d.fst = e.fst → next.SameCycle d e

def reverseDart {V : Type*} {G : SimpleGraph V} : Equiv.Perm G.Dart where
  toFun := SimpleGraph.Dart.symm
  invFun := SimpleGraph.Dart.symm
  left_inv := SimpleGraph.Dart.symm_symm
  right_inv := SimpleGraph.Dart.symm_symm

/-- Face boundaries are the orbits obtained by reversing a dart and then advancing
in the cyclic order at the vertex reached. -/
def CyclicNeighbors.faceStep {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) : Equiv.Perm G.Dart :=
  reverseDart.trans R.next

def CyclicNeighbors.Face {V : Type*} {G : SimpleGraph V} (R : CyclicNeighbors G) :=
  Quotient (Equiv.Perm.SameCycle.setoid R.faceStep)

noncomputable def CyclicNeighbors.eulerCharacteristic {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (R : CyclicNeighbors G) : ℤ :=
  (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) + (Nat.card R.Face : ℤ)

/-- Membership of a vertex in the boundary orbit represented by a dart. -/
def CyclicNeighbors.faceHasVertex {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (x : V) : Prop :=
  ∃ e : G.Dart, R.faceStep.SameCycle d e ∧ e.fst = x

/-- Membership of an undirected edge in the boundary orbit represented by a dart. -/
def CyclicNeighbors.faceHasEdge {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) (d : G.Dart) (x y : V) : Prop :=
  ∃ e : G.Dart, R.faceStep.SameCycle d e ∧
    ((e.fst = x ∧ e.snd = y) ∨ (e.fst = y ∧ e.snd = x))

/-- Every orbit gives a simple boundary; distinct boundaries meet in the empty set,
one vertex, or one shared edge and its endpoints. -/
def CyclicNeighbors.IsPolyhedral {V : Type*} {G : SimpleGraph V}
    (R : CyclicNeighbors G) : Prop :=
  (∀ d e : G.Dart, R.faceStep.SameCycle d e → d.fst = e.fst → d = e) ∧
  ∀ d e : G.Dart, ¬ R.faceStep.SameCycle d e →
    ∀ x y : V, x ≠ y →
      R.faceHasVertex d x → R.faceHasVertex d y →
      R.faceHasVertex e x → R.faceHasVertex e y →
      R.faceHasEdge d x y ∧ R.faceHasEdge e x y ∧
        ∀ z : V, R.faceHasVertex d z → R.faceHasVertex e z → z = x ∨ z = y

def HasCycleLength {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (v : V) (w : G.Walk v v), w.IsCycle ∧ w.length = k

def HasShortDyadicCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  HasCycleLength G 4 ∨ HasCycleLength G 8 ∨ HasCycleLength G 16

/-! ## Claims -/

/-- Every nonempty finite triangle-free simple graph of minimum degree at least 3
admitting a polyhedral orientable rotation system of nonnegative Euler characteristic
contains a simple cycle of length 4, 8, or 16. -/
def Claim.polyhedral_nonnegative_euler_has_dyadic : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : CyclicNeighbors G),
    Nonempty V → R.IsPolyhedral → (∀ v, 3 ≤ G.degree v) → ¬ HasCycleLength G 3 →
    0 ≤ R.eulerCharacteristic → HasShortDyadicCycle G

/-- Every nonempty connected finite triangle-free simple graph on `Fin n` of minimum
degree at least 3 admitting a polyhedral orientable toroidal rotation system
(`eulerCharacteristic = 0`) contains a simple cycle of length 4, 8, or 16. -/
def Claim.toroidal_target : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 < n → G.Connected → (∀ v, 3 ≤ G.degree v) → ¬ HasCycleLength G 3 →
    (∃ R : CyclicNeighbors G, R.eulerCharacteristic = 0 ∧ R.IsPolyhedral) →
    HasShortDyadicCycle G

/-- Non-vacuity witness: there exists a nonempty connected finite triangle-free
simple graph on `Fin n` of minimum degree at least 3 with a polyhedral orientable
toroidal rotation system (`eulerCharacteristic = 0`). -/
def Claim.toroidal_polyhedral_nonvacuous : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    0 < n ∧ G.Connected ∧ (∀ v, 3 ≤ G.degree v) ∧ ¬ HasCycleLength G 3 ∧
    ∃ R : CyclicNeighbors G, R.eulerCharacteristic = 0 ∧ R.IsPolyhedral

end TruthMines.Results.TriangleFreeToroidalDyadicCycles

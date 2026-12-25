module

/-!
# Core Definitions for Ten-Vertex Graph Complexes and Fixed-Point Certificates
-/

@[expose] public section

namespace TruthMines.Results.Evasiveness10Vertices

/-- A graph on the vertices `0, …, 9`, given by its adjacency relation. -/
abbrev Graph := Fin 10 → Fin 10 → Bool

/-- Bit `10 * a + b` of `m`. The basic operations are written out so that the kernel
evaluates them directly. -/
def adj (m a b : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m (Nat.add (Nat.mul 10 a) b)) 1) 1

/-- The graph of a number: `a` and `b` are adjacent when bit `10 * a + b` of `m` is set. -/
def ofMask (m : Nat) : Graph := fun a b => adj m a.val b.val

/-- `Δ` is the set of faces of a nontrivial complex of graphs. -/
structure GraphComplex (Δ : Graph → Bool) : Prop where
  /-- Renaming the vertices by an injective map does not change membership. -/
  invariant : ∀ (π : Fin 10 → Fin 10) (g : Graph), (∀ a b, π a = π b → a = b) →
    Δ (fun a b => g (π a) (π b)) = Δ g
  /-- A subgraph of a face is a face. -/
  monotone : ∀ g h : Graph, (∀ a b, h a b = true → g a b = true) → Δ g = true → Δ h = true
  /-- The graph without edges is a face. -/
  empty : Δ (fun _ _ => false) = true
  /-- The complete graph is no face. -/
  complete : Δ (fun a b => a != b) = false

/-- `eulerSum Δ s base [o₁, …, oₙ]` is the sum of `s * (-1)^k` over all choices of `k` of
the edge sets `o₁, …, oₙ` whose union with `base` is a face. -/
def eulerSum (Δ : Graph → Bool) : Int → Nat → List Nat → Int
  | s, base, [] => if Δ (ofMask base) = true then s else 0
  | s, base, o :: rest => eulerSum Δ s base rest + eulerSum Δ (-s) (base ||| o) rest

/-- A fixed point statement: `modulus = 0` means the Euler sum is 0, and `modulus > 0` means it
is divisible by `modulus`. -/
structure State where
  modulus : Nat
  base : Nat
  orbits : List Nat
  terms : List (Nat × Nat)

/-- What the fixed point theorem says about a state: the sum is 0, or 0 modulo the modulus. -/
def State.Holds (Δ : Graph → Bool) (e : State) : Prop :=
  if e.modulus = 0 then eulerSum Δ 1 e.base e.orbits = 0
  else eulerSum Δ 1 e.base e.orbits % (e.modulus : Int) = 0

/-- The data of a certificate: representatives of the classes (numbers as in `ofMask`),
the classes of the graph without edges and of the complete graph, covers `(big, small, p)`,
and states. -/
structure Certificate where
  reps : List Nat
  empty : Nat
  complete : Nat
  covers : List (Nat × Nat × Nat)
  states : List State

/-- Two disjoint copies of `K_5`: two vertices are adjacent when they differ and have the
same parity. -/
def twoK5 : Graph := fun a b => a != b && a.val % 2 == b.val % 2

/-- The complete bipartite graph `K_{5,5}`: two vertices are adjacent when their parities
differ. -/
def k55 : Graph := fun a b => a.val % 2 != b.val % 2

/-- The circulant graph `G_j`: `a` and `b` are adjacent when they differ by `j` modulo 10. -/
def circ (j : Nat) (a b : Fin 10) : Bool :=
  (a.val + j) % 10 == b.val || (b.val + j) % 10 == a.val

/-- The first generator `(1 3 5 7 9)(2 4 6 8 10)`. -/
def rho (a : Fin 10) : Fin 10 := ⟨(a.val + 2) % 10, Nat.mod_lt _ (by decide)⟩

/-- The second generator `(1 2 9 8)(3 6 7 4)(5 10)`. -/
def tau (a : Fin 10) : Fin 10 :=
  match a with
  | 0 => 5 | 1 => 2 | 2 => 9 | 3 => 6 | 4 => 3 | 5 => 0 | 6 => 7 | 7 => 4 | 8 => 1 | 9 => 8

/-- The graph with the pentagon on even vertices and the pentagram on odd vertices. -/
def pentagonPentagram (a b : Fin 10) : Bool :=
  (a.val % 2 == 1 && b.val % 2 == 1 && circ 2 a b) ||
    (a.val % 2 == 0 && b.val % 2 == 0 && circ 4 a b)

/-- The pentagram on the odd vertices and the pentagon on the even vertices. -/
def pentagramPentagon (a b : Fin 10) : Bool :=
  (a.val % 2 == 1 && b.val % 2 == 1 && circ 4 a b) ||
    (a.val % 2 == 0 && b.val % 2 == 0 && circ 2 a b)

end TruthMines.Results.Evasiveness10Vertices

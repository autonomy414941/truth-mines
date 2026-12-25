module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import TruthMines.Core.Combinatorics.StrongProductCapacity

/-!
# Auxiliary-Factor Shannon Capacity Statements

Defines the auxiliary-channel multiplicative factor `auxiliaryFactor`, the fractional independence
number `fractionalIndependenceNumber`, generalized Petersen graphs and `petersenGraph`, Chvátal's
graph `chvatalGraph`, the Mycielskian construction `mycielskian`, and Schrijver graphs
`SchrijverVert` / `schrijverGraph`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph BigOperators TruthMines.Core.Combinatorics

/-- Optimal auxiliary-channel multiplicative factor `Λ(G) := sup_{H ≠ ∅} Θ(G ⊠ H) / Θ(H)`. -/
noncomputable def auxiliaryFactor {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (H : SimpleGraph (Fin m)),
    r = shannonCapacity (strongProd G H) / shannonCapacity H }

/-- The fractional independence (fractional packing) number `α_f(G)` of a finite simple graph `G`:
the supremum of `∑ v, w v` over nonnegative vertex weights `w : V → ℝ` assigning total weight
at most `1` to every clique of `G`. -/
noncomputable def fractionalIndependenceNumber {α : Type*} [Fintype α] (G : SimpleGraph α) : ℝ :=
  sSup { s : ℝ | ∃ w : α → ℝ, (∀ v, 0 ≤ w v) ∧
    (∀ C : Finset α, G.IsClique (C : Set α) → ∑ v ∈ C, w v ≤ 1) ∧
    s = ∑ v : α, w v }

/-- Step-`s` Cayley graph on `Fin n`: `i ~ j` iff `(i + s) % n = j` or `(j + s) % n = i`. -/
def stepGraph (n s : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.1 + s) % n = j.1 ∨ (j.1 + s) % n = i.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The Generalized Petersen graph `GP(n, s)` on `Fin n ⊕ Fin n`. -/
def generalizedPetersen (n s : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => (stepGraph n 1).Adj i j
    | Sum.inr i, Sum.inr j => (stepGraph n s).Adj i j
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact (stepGraph n 1).adj_symm h
    · exact h.symm
    · exact h.symm
    · exact (stepGraph n s).adj_symm h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact (stepGraph n 1).ne_of_adj h rfl
    · exact (stepGraph n s).ne_of_adj h rfl⟩

/-- The Petersen graph `KG(5, 2) = GP(5, 2)`. -/
abbrev petersenGraph : SimpleGraph (Fin 5 ⊕ Fin 5) := generalizedPetersen 5 2

/-- Adjacency predicate of Chvátal's `12`-vertex `4`-regular triangle-free `4`-chromatic graph
(Chvátal, *J. Combin. Theory* **9** (1970), 93–94), in its `ℤ/4ℤ` three-orbit presentation. -/
def chvatalAdjBool (u v : Fin 12) : Bool :=
  let a := u.1
  let b := v.1
  let dir (x y : ℕ) : Bool :=
    ((x < 4) && (y == (x + 1) % 4 || y == 4 + x || y == 8 + x)) ||
    ((4 ≤ x && x < 8) &&
      (y == 4 + (x - 4 + 2) % 4 || y == 8 + (x - 4 + 1) % 4 || y == 8 + (x - 4 + 2) % 4)) ||
    ((8 ≤ x && x < 12) && (y == 8 + (x - 8 + 2) % 4))
  (a != b) && (dir a b || dir b a)

/-- Chvátal's `12`-vertex `4`-regular triangle-free `4`-chromatic graph. -/
def chvatalGraph : SimpleGraph (Fin 12) where
  Adj u v := chvatalAdjBool u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel chvatalGraph.Adj := fun u v =>
  inferInstanceAs (Decidable (chvatalAdjBool u v = true))

/-- The Mycielskian `μ(G)` of a simple graph `G` on `V ⊕ V ⊕ Unit`:
- `Sum.inl x`: original graph `G` (`X`);
- `Sum.inr (Sum.inl y)`: shadow independent set `Y`;
- `Sum.inr (Sum.inr ())`: apex vertex `z`. -/
def mycielskian {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj a b := match a, b with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | Sum.inl u, Sum.inr (Sum.inl v) => G.Adj u v
    | Sum.inr (Sum.inl u), Sum.inl v => G.Adj u v
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ()) => True
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl _) => True
    | _, _ => False
  symm := ⟨by
    rintro (u | (u | ⟨⟩)) (v | (v | ⟨⟩)) h <;> try exact False.elim h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · trivial
    · trivial⟩
  loopless := ⟨by
    rintro (u | (u | ⟨⟩)) h
    · exact G.ne_of_adj h rfl
    · exact h
    · exact h⟩

/-- A cyclically stable `k`-subset of `ℤ/nℤ`: a `k`-element subset of `Fin n` containing no two
cyclically adjacent elements `(x + 1) % n = y`. -/
def IsCyclicStableSubset (n k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, (x.1 + 1) % n ≠ y.1

instance (n k : ℕ) (S : Finset (Fin n)) : Decidable (IsCyclicStableSubset n k S) :=
  inferInstanceAs (Decidable (S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, (x.1 + 1) % n ≠ y.1))

/-- Vertex type of the Schrijver graph `SG(n, k)` (Schrijver, *Nieuw Arch. Wiskd.* **26** (1978),
454–461). -/
abbrev SchrijverVert (n k : ℕ) := { S : Finset (Fin n) // IsCyclicStableSubset n k S }

/-- The Schrijver graph `SG(n, k)` on cyclically stable `k`-subsets of `Fin n`, adjacent iff
disjoint. -/
def schrijverGraph (n k : ℕ) : SimpleGraph (SchrijverVert n k) where
  Adj S T := S ≠ T ∧ Disjoint S.1 T.1
  symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

end TruthMines.Results.ShannonCapacityComputability

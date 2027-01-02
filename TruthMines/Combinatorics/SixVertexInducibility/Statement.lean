module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Definitions and Claims for Six-Vertex Graph Inducibility (`F_{33}`)

Standard definitions of induced subgraph count (`inducedCount`), induced density (`inducedDensity`),
maximum `n`-vertex induced density (`maxInducedDensity`), the inducibility constant (`inducibility`),
and the six-vertex open graph `graph33` (`F_{33}`), together with the improved pure-kernel rational
lower bound claims on `inducibility graph33`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Combinatorics.SixVertexInducibility

/-- Number of `k`-element vertex subsets `S ⊆ Fin n` inducing a subgraph isomorphic to `H`. -/
noncomputable def inducedCount {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : ℕ :=
  open Classical in
  ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
    (fun (S : Finset (Fin n)) => Nonempty (H ≃g G.induce (S : Set (Fin n))))).card

/-- Induced density `p_ind(H, G) = inducedCount H G / C(n, k)` as a real number. -/
noncomputable def inducedDensity {k n : ℕ} (H : SimpleGraph (Fin k))
    (G : SimpleGraph (Fin n)) : ℝ :=
  (inducedCount H G : ℝ) / (Nat.choose n k : ℝ)

/-- Maximum induced density of `H` over all `n`-vertex simple graphs on `Fin n`. -/
noncomputable def maxInducedDensity {k : ℕ} (H : SimpleGraph (Fin k)) (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ G : SimpleGraph (Fin n), d = inducedDensity H G }

/-- Inducibility constant `λ_H = liminf_{n → ∞} max_{|V(G)| = n} p_ind(H, G)`. -/
noncomputable def inducibility {k : ℕ} (H : SimpleGraph (Fin k)) : ℝ :=
  Filter.liminf (fun n => maxInducedDensity H n) Filter.atTop

/-- Helper to build a `SimpleGraph (Fin n)` from a symmetric irreflexive boolean adjacency
function. -/
def mkGraph {n : ℕ} (adj : Fin n → Fin n → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    SimpleGraph (Fin n) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => by rw [hsym v u]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr u] at h; exact Bool.false_ne_true h⟩

/-- Graph 33 from Bodnár–Gao–León–Liu–Pikhurko–Sun (`arXiv:2606.00290v4`, `guess_rows.tex`):
edges `{0/1, 0/2, 0/4, 0/5, 1/2, 1/5}` on `Fin 6` (vertex `3` isolated). -/
def graph33Adj (u v : Fin 6) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  (a == 0 && (b == 1 || b == 2 || b == 4 || b == 5)) ||
  (a == 1 && (b == 2 || b == 5))

def graph33 : SimpleGraph (Fin 6) :=
  mkGraph graph33Adj
    (by decide)
    (by decide)

/-! ## Claims -/

/-- **Improved Lower Bound on Six-Vertex Inducibility `λ_{F_{33}}`**:
`5155751507298798888562965585388193007 / 67871664982572168406250000000000000000 ≤ inducibility graph33`. -/
def Claim.graph33_inducibility_lower_bound : Prop :=
  (5155751507298798888562965585388193007 : ℝ) /
    67871664982572168406250000000000000000 ≤ inducibility graph33

/-- Explicit strict improvement over Bo Zhang's lower bound (`hexagon:2612.00672v2`) and
Bodnár et al.'s lower bound (`arXiv:2606.00290v4`). -/
def Claim.graph33_strictly_improves_prior_bounds : Prop :=
  (688329004 : ℝ) / 10000000000 < (757017271 : ℝ) / 10000000000 ∧
  (757017271 : ℝ) / 10000000000 <
    (5155751507298798888562965585388193007 : ℝ) /
      67871664982572168406250000000000000000 ∧
  (757017271 : ℝ) / 10000000000 < inducibility graph33

end TruthMines.Combinatorics.SixVertexInducibility

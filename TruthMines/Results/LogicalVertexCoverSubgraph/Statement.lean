module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

/-!
# Symmetric Algebraic Circuits, Counting Width, and Logical Vertex Cover for Subgraph Polynomials

Faithful definitions of:
1. Simple bipartite pattern graphs, vertex cover number `vc(F)`, isolated-vertex padding,
   bipartite complementation, logical vertex cover number `lvc_{n,m}(F)`, and the subgraph
   counting polynomial `sub_{F,n,m} ∈ ℚ[X_{n,m}]`;
2. `(Sym_n × Sym_m)`-symmetric algebraic circuits over `ℚ[X_{n,m}]` with wire multiplicities,
   deduplicated input gate labels, total gate-plus-wire size `‖C‖`, rigidity, and maximum gate
   orbit size `maxOrb(C)`; and
3. Counting width of `(Sym_n × Sym_m)`-invariant polynomials on `(n, m)`-vertex `ℚ`-edge-weighted
   bipartite graphs via Hella's `k`-pebble bijective game (`C^k`-equivalence),

following:

* Anuj Dawar, Benedikt Pago, and Tim Seppelt,
  *Symmetric Algebraic Circuits and Homomorphism Polynomials*,
  17th Innovations in Theoretical Computer Science Conference (ITCS 2026),
  LIPIcs vol. 362, pp. 46:1–46:15 (`https://doi.org/10.4230/LIPIcs.ITCS.2026.46`,
  Sections 2–3 and Conjecture 11, p. 46:11);
  full version `arXiv:2502.06740v4` (March 17, 2026, Sections 2.2, 2.4, 3.1, 4, 5, and 7,
  Definition 5.1, Definition 7.5, and Conjecture 7.7, p. 41).
-/

@[expose] public section

namespace TruthMines.Results.LogicalVertexCoverSubgraph

/-! ## 1. Simple bipartite graphs, `lvc_{n,m}`, and `sub_{F,n,m}` (Sections 3.1, 4, and 7) -/

/-- A finite simple bipartite graph `F` with fixed bipartition `Fin F.left ⊎ Fin F.right`
and Boolean bi-adjacency predicate `F.adj : Fin F.left → Fin F.right → Bool`. -/
structure SimpleBipartiteGraph where
  left : ℕ
  right : ℕ
  adj : Fin left → Fin right → Bool

namespace SimpleBipartiteGraph

/-- Neither part of `F` contains an isolated vertex: every left vertex has at least one
right neighbor and every right vertex has at least one left neighbor. -/
def HasNoIsolatedVertices (F : SimpleBipartiteGraph) : Prop :=
  (∀ u : Fin F.left, ∃ v : Fin F.right, F.adj u v = true) ∧
  (∀ v : Fin F.right, ∃ u : Fin F.left, F.adj u v = true)

/-- The bipartite complement `F̄` of `F` on the same fixed bipartition `Fin F.left ⊎ Fin F.right`,
with edge set `(A × B) \ E(F)` (`arXiv:2502.06740v4`, Definition 7.5, p. 40). -/
def bipComplement (F : SimpleBipartiteGraph) : SimpleBipartiteGraph where
  left := F.left
  right := F.right
  adj u v := !F.adj u v

/-- Padding `F` to an `(n, m)`-vertex simple bipartite graph by adding `n - F.left` isolated
left vertices and `m - F.right` isolated right vertices when `F.left ≤ n` and `F.right ≤ m`
(`arXiv:2502.06740v4`, Definition 7.5, p. 40). -/
def padTo (n m : ℕ) (F : SimpleBipartiteGraph) : SimpleBipartiteGraph where
  left := n
  right := m
  adj i j :=
    if h : i.1 < F.left ∧ j.1 < F.right then
      F.adj ⟨i.1, h.1⟩ ⟨j.1, h.2⟩
    else
      false

/-- A pair `(CA, CB)` of vertex subsets forms a vertex cover of `F` if every edge `(u, v)` of `F`
has `u ∈ CA` or `v ∈ CB` (`arXiv:2502.06740v4`, Section 7, p. 40). -/
def IsVertexCover (F : SimpleBipartiteGraph)
    (CA : Finset (Fin F.left)) (CB : Finset (Fin F.right)) : Prop :=
  ∀ u : Fin F.left, ∀ v : Fin F.right, F.adj u v = true → u ∈ CA ∨ v ∈ CB

lemma exists_vertexCover (F : SimpleBipartiteGraph) :
    ∃ k : ℕ, ∃ (CA : Finset (Fin F.left)) (CB : Finset (Fin F.right)),
      F.IsVertexCover CA CB ∧ CA.card + CB.card = k :=
  ⟨F.left + F.right, Finset.univ, Finset.univ,
    fun u _ _ => Or.inl (Finset.mem_univ u), by simp⟩

/-- The vertex cover number `vc(F)` of a simple bipartite graph `F`: the minimum size
`|CA| + |CB|` of a vertex cover of `F` (`arXiv:2502.06740v4`, Section 7, p. 40). -/
noncomputable def vertexCoverNum (F : SimpleBipartiteGraph) : ℕ := by
  classical
  exact Nat.find F.exists_vertexCover

/-- The logical vertex cover number `lvc_{n,m}(F)` (`arXiv:2502.06740v4`, Definition 7.5, p. 40;
`LIPIcs.ITCS.2026.46`, Section 3.3, p. 46:11): for `F.left ≤ n` and `F.right ≤ m`, take `F'`
obtained from `F` by adding `n - F.left` isolated left vertices and `m - F.right` isolated right
vertices and put `lvc_{n,m}(F) := min(vc(F'), vc(F'̄))`; if `n < F.left` or `m < F.right`, put `0`. -/
noncomputable def logicalVertexCoverNum (n m : ℕ) (F : SimpleBipartiteGraph) : ℕ :=
  if F.left ≤ n ∧ F.right ≤ m then
    min (F.padTo n m).vertexCoverNum (F.padTo n m).bipComplement.vertexCoverNum
  else
    0

/-- Bipartition-preserving automorphisms `(α, β) ∈ Sym(A) × Sym(B)` of `F`
(`arXiv:2502.06740v4`, Sections 2.4, 3.1, and 4, pp. 11, 15, 28, 42).
Following the two-sorted bipartite convention `(F, n, m)` with fixed left/right parts,
automorphisms preserve each part (when `F.left = F.right`, any part-swapping symmetry
changes `|Aut(F)|` by at most a factor of `2`, leaving counting width and polynomial
circuit/orbit complexity over `ℚ` unchanged). -/
def IsBipAut (F : SimpleBipartiteGraph)
    (p : Equiv.Perm (Fin F.left) × Equiv.Perm (Fin F.right)) : Prop :=
  ∀ u : Fin F.left, ∀ v : Fin F.right, F.adj (p.1 u) (p.2 v) = F.adj u v

/-- Number `|Aut(F)|` of bipartition-preserving automorphisms of `F`. -/
noncomputable def autCard (F : SimpleBipartiteGraph) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Equiv.Perm (Fin F.left) × Equiv.Perm (Fin F.right) =>
    F.IsBipAut p).card

/-- The subgraph counting polynomial `sub_{F,n,m} ∈ ℚ[X_{n,m}]` (`LIPIcs.ITCS.2026.46`,
Section 3.1, p. 46:7; `arXiv:2502.06740v4`, Section 3.1, p. 11 & Section 4, p. 15):
`sub_{F,n,m} := (1 / |Aut(F)|) * ∑_{h : A ⊎ B ↪ [n] ⊎ [m]} ∏_{ab ∈ E(F)} x_{h(a), h(b)}`,
where `h` ranges over bipartition-respecting injections `A ↪ [n]` and `B ↪ [m]`. -/
noncomputable def subPoly (n m : ℕ) (F : SimpleBipartiteGraph) :
    MvPolynomial (Fin n × Fin m) ℚ := by
  classical
  exact MvPolynomial.C ((F.autCard : ℚ)⁻¹) *
    ∑ hL : Fin F.left → Fin n,
      ∑ hR : Fin F.right → Fin m,
        if Function.Injective hL ∧ Function.Injective hR then
          ∏ uv ∈ Finset.univ.filter (fun uv : Fin F.left × Fin F.right => F.adj uv.1 uv.2 = true),
            MvPolynomial.X (hL uv.1, hR uv.2)
        else
          0

end SimpleBipartiteGraph

/-! ## 2. Rigid `(Sym_n × Sym_m)`-symmetric algebraic circuits over `ℚ[X_{n,m}]` (Section 2.2) -/

/-- Gate labels of an algebraic circuit over matrix variables `X_{n,m}` (`Fin n × Fin m`)
and field `F` (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
inductive MatrixGateLabel (n m : ℕ) (F : Type*)
  | add : MatrixGateLabel n m F
  | mul : MatrixGateLabel n m F
  | var : Fin n × Fin m → MatrixGateLabel n m F
  | const : F → MatrixGateLabel n m F
  deriving DecidableEq

/-- Whether a gate label is a variable or field constant (`X_{n,m} ∪ F`) rather than `{+, ×}`. -/
def MatrixGateLabel.isInput {n m : ℕ} {F : Type*} : MatrixGateLabel n m F → Bool
  | .add => false
  | .mul => false
  | .var _ => true
  | .const _ => true

/-- Action of `(π, σ) ∈ Sym_n × Sym_m` on gate labels: `(π, σ)(x_{i,j}) = x_{π(i), σ(j)}`,
while field elements and `{+, ×}` are fixed (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
def MatrixGateLabel.act {n m : ℕ} {F : Type*}
    (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    MatrixGateLabel n m F → MatrixGateLabel n m F
  | .add => .add
  | .mul => .mul
  | .var ij => .var (π.1 ij.1, π.2 ij.2)
  | .const c => .const c

/-- An algebraic circuit over matrix variables `X_{n,m}` and field `F`
(`arXiv:2502.06740v4`, Section 2.2, pp. 6–7): a finite connected directed acyclic multigraph
with wire multiplicities `wireMult : Gate → Gate → ℕ`, deduplicated input labels in
`X_{n,m} ∪ F` on in-degree-`0` gates, operation labels `{+, ×}` on positive-in-degree gates,
and a unique out-degree-`0` output gate. -/
structure MatrixCircuit (n m : ℕ) (F : Type*) where
  Gate : Type
  [fintypeGate : Fintype Gate]
  [decEqGate : DecidableEq Gate]
  wireMult : Gate → Gate → ℕ
  label : Gate → MatrixGateLabel n m F
  output : Gate
  input_label_injective :
    ∀ g₁ g₂ : Gate, (label g₁).isInput = true → label g₁ = label g₂ → g₁ = g₂
  acyclic : ∀ g : Gate, ¬ Relation.TransGen (fun u v => 0 < wireMult u v) g g
  label_iff_inDeg : ∀ g : Gate, (∀ u : Gate, wireMult u g = 0) ↔ (label g).isInput = true
  unique_output : ∀ g : Gate, (∀ v : Gate, wireMult g v = 0) ↔ g = output
  connected : ∀ g : Gate,
    Relation.ReflTransGen (fun u v => 0 < wireMult u v ∨ 0 < wireMult v u) g output

attribute [instance] MatrixCircuit.fintypeGate MatrixCircuit.decEqGate

namespace MatrixCircuit

/-- Total size `‖C‖` of an algebraic circuit: number of gates plus number of wires counted
with multiplicities (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
def totalSize {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) : ℕ :=
  Fintype.card C.Gate + ∑ u : C.Gate, ∑ v : C.Gate, C.wireMult u v

/-- Set of incoming child gates `{u ∈ V(C) | wireMult u g > 0}` of a gate `g`. -/
def inChildren {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) (g : C.Gate) : Finset C.Gate :=
  Finset.univ.filter fun u => 0 < C.wireMult u g

lemma mem_inChildren {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) (u g : C.Gate) :
    u ∈ C.inChildren g ↔ 0 < C.wireMult u g := by
  simp [inChildren]

lemma wires_wf {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) :
    WellFounded (fun u v : C.Gate => 0 < C.wireMult u v) := by
  let r := Relation.TransGen fun u v : C.Gate => 0 < C.wireMult u v
  have : IsTrans C.Gate r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl r := ⟨C.acyclic⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  exact Subrelation.wf
    (q := fun u v : C.Gate => 0 < C.wireMult u v) (r := r)
    (fun {_ _} h => Relation.TransGen.single h) hwf

/-- Polynomial in `F[X_{n,m}]` computed at gate `g`, interpreting `+` and `×` with wire
multiplicities (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
noncomputable def evalGate {n m : ℕ} {F : Type*} [CommRing F]
    (C : MatrixCircuit n m F) : C.Gate → MvPolynomial (Fin n × Fin m) F :=
  C.wires_wf.fix fun g rec =>
    match C.label g with
    | .var ij => MvPolynomial.X ij
    | .const c => MvPolynomial.C c
    | .add => ∑ u ∈ (C.inChildren g).attach,
        (C.wireMult u.1 g : MvPolynomial (Fin n × Fin m) F) *
          rec u.1 ((C.mem_inChildren u.1 g).mp u.2)
    | .mul => ∏ u ∈ (C.inChildren g).attach,
        (rec u.1 ((C.mem_inChildren u.1 g).mp u.2)) ^ (C.wireMult u.1 g)

/-- Polynomial in `F[X_{n,m}]` computed at the output gate of `C`. -/
noncomputable def eval {n m : ℕ} {F : Type*} [CommRing F]
    (C : MatrixCircuit n m F) : MvPolynomial (Fin n × Fin m) F :=
  C.evalGate C.output

/-- `τ ∈ Sym(V(C))` is a circuit automorphism extending `π ∈ Sym_n × Sym_m` if `τ` preserves
wire multiplicities and transforms gate labels by `MatrixGateLabel.act π`
(`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
def IsAutomorphismExtending {n m : ℕ} {F : Type*}
    (C : MatrixCircuit n m F)
    (π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m))
    (τ : Equiv.Perm C.Gate) : Prop :=
  (∀ u v : C.Gate, C.wireMult (τ u) (τ v) = C.wireMult u v) ∧
  (∀ g : C.Gate, C.label (τ g) = (C.label g).act π)

/-- `C` is `(Sym_n × Sym_m)`-symmetric if every `π ∈ Sym_n × Sym_m` extends to a circuit
automorphism of `C` (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
def IsMatrixSymmetric {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) : Prop :=
  ∀ π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m),
    ∃ τ : Equiv.Perm C.Gate, C.IsAutomorphismExtending π τ

/-- A `(Sym_n × Sym_m)`-symmetric circuit is *rigid* if it has no non-trivial circuit
automorphism fixing every input gate (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
def IsRigid {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) : Prop :=
  ∀ τ : Equiv.Perm C.Gate,
    (∀ u v : C.Gate, C.wireMult (τ u) (τ v) = C.wireMult u v) →
    (∀ g : C.Gate, (C.label g).isInput = false → C.label (τ g) = C.label g) →
    (∀ g : C.Gate, (C.label g).isInput = true → τ g = g) →
    τ = 1

/-- Orbit of a gate `g ∈ V(C)` under all circuit automorphisms extending elements of
`Sym_n × Sym_m` (`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
noncomputable def gateOrbit {n m : ℕ} {F : Type*}
    (C : MatrixCircuit n m F) (g : C.Gate) : Finset C.Gate := by
  classical
  exact Finset.univ.filter fun g' : C.Gate =>
    ∃ π : Equiv.Perm (Fin n) × Equiv.Perm (Fin m),
      ∃ τ : Equiv.Perm C.Gate, C.IsAutomorphismExtending π τ ∧ τ g = g'

/-- Maximum gate orbit size `maxOrb(C) := max_{g ∈ V(C)} |Orb(g)|`
(`arXiv:2502.06740v4`, Section 2.2, p. 7). -/
noncomputable def maxOrb {n m : ℕ} {F : Type*} (C : MatrixCircuit n m F) : ℕ :=
  Finset.univ.sup fun g : C.Gate => (C.gateOrbit g).card

end MatrixCircuit

/-! ## 3. Counting width on `ℚ`-edge-weighted bipartite graphs (Sections 2.4 & 5) -/

/-- A `k`-pebble configuration on `(n, m)`-vertex bipartite graphs `G, H ∈ ℚ^{n × m}`
with universe `Fin n ⊕ Fin m` (`arXiv:2502.06740v4`, Section 2.4, p. 10 & Section 5, p. 28). -/
abbrev PebbleConfig (k n m : ℕ) :=
  Fin k → Option ((Fin n ⊕ Fin m) × (Fin n ⊕ Fin m))

/-- A `k`-pebble configuration `pos` defines a partial isomorphism between `(n, m)`-vertex
`ℚ`-edge-weighted bipartite graphs `G, H : Fin n × Fin m → ℚ` viewed as `τ`-structures
with unary part predicates `A = Fin n`, `B = Fin m` and binary weight relations
`R_q = {(i, j) | G(i, j) = q}` for `q ∈ ℚ` (`arXiv:2502.06740v4`, Sections 2.4 & 5,
pp. 10, 28). -/
def IsWeightedBipPartialIso {k n m : ℕ}
    (G H : Fin n × Fin m → ℚ) (pos : PebbleConfig k n m) : Prop :=
  (∀ s : Fin k, ∀ u v : Fin n ⊕ Fin m, pos s = some (u, v) → u.isLeft = v.isLeft) ∧
  (∀ s₁ s₂ : Fin k, ∀ u₁ v₁ u₂ v₂ : Fin n ⊕ Fin m,
    pos s₁ = some (u₁, v₁) → pos s₂ = some (u₂, v₂) → (u₁ = u₂ ↔ v₁ = v₂)) ∧
  (∀ s₁ s₂ : Fin k, ∀ i i' : Fin n, ∀ j j' : Fin m,
    pos s₁ = some (.inl i, .inl i') → pos s₂ = some (.inr j, .inr j') →
      G (i, j) = H (i', j'))

/-- `C^k`-equivalence of `(n, m)`-vertex `ℚ`-edge-weighted bipartite graphs `G, H ∈ ℚ^{n × m}`,
characterized via Duplicator's winning strategy in Hella's `k`-pebble bijective game
(`arXiv:2502.06740v4`, Section 2.4, pp. 10–11 & Section 5, pp. 28–29).
Requiring Duplicator's bijection `f` to agree with the other `k - 1` active pebble pairs is
without loss of generality in Hella's game (since violating an active pebble loses immediately
under partial-isomorphism checking) and corresponds to `C^k`-equivalence as in Definition 5.1. -/
def BijectivePebbleEquiv (k : ℕ) {n m : ℕ} (G H : Fin n × Fin m → ℚ) : Prop :=
  ∃ W : Set (PebbleConfig k n m),
    (fun _ => none) ∈ W ∧
    (∀ pos ∈ W, IsWeightedBipPartialIso G H pos) ∧
    (∀ pos ∈ W, ∀ s : Fin k,
      ∃ f : (Fin n ⊕ Fin m) ≃ (Fin n ⊕ Fin m),
        (∀ s' : Fin k, s' ≠ s → ∀ u v : Fin n ⊕ Fin m, pos s' = some (u, v) → f u = v) ∧
        (∀ u : Fin n ⊕ Fin m, Function.update pos s (some (u, f u)) ∈ W))

/-- A polynomial `p ∈ ℚ[X_{n,m}]` has counting width at most `k` on `(n, m)`-vertex
`ℚ`-edge-weighted bipartite graphs if `p(G) = p(H)` for all `C^k`-equivalent
`G, H ∈ ℚ^{n × m}` (`arXiv:2502.06740v4`, Definition 5.1(2), pp. 28–29). -/
def HasEdgeWeightedCountingWidthLe (k : ℕ) {n m : ℕ}
    (p : MvPolynomial (Fin n × Fin m) ℚ) : Prop :=
  ∀ G H : Fin n × Fin m → ℚ,
    BijectivePebbleEquiv k G H → MvPolynomial.aeval G p = MvPolynomial.aeval H p

/-! ## 4. Statement of Conjecture 11 (ITCS 2026) / Conjecture 7.7 (`arXiv:2502.06740v4`) -/

/-- **Conjecture 11 (Dawar–Pago–Seppelt, ITCS 2026, p. 46:11) / Conjecture 7.7
(`arXiv:2502.06740v4`, p. 41):**
For every family `(F_{n,m})_{n,m ∈ ℕ}` of simple bipartite graphs, the following four
conditions are mutually equivalent:
1. `lvc_{n,m}(F_{n,m})` is bounded by a constant;
2. the counting width of `sub_{F_{n,m}, n, m}` on `(n, m)`-vertex `ℚ`-edge-weighted bipartite
   graphs is bounded by a constant;
3. `sub_{F_{n,m}, n, m}` admits rigid `(Sym_n × Sym_m)`-symmetric circuits over `ℚ` of orbit
   size polynomial in `n + m`;
4. `sub_{F_{n,m}, n, m}` admits `(Sym_n × Sym_m)`-symmetric circuits over `ℚ` of total size
   polynomial in `n + m`. -/
def LogicalVertexCoverConjecture : Prop :=
  ∀ F : ℕ → ℕ → SimpleBipartiteGraph,
    let P1 : Prop := ∃ B : ℕ, ∀ n m : ℕ, SimpleBipartiteGraph.logicalVertexCoverNum n m (F n m) ≤ B
    let P2 : Prop := ∃ k : ℕ, ∀ n m : ℕ,
      HasEdgeWeightedCountingWidthLe k (SimpleBipartiteGraph.subPoly n m (F n m))
    let P3 : Prop := ∃ c d : ℕ, ∀ n m : ℕ,
      ∃ C : MatrixCircuit n m ℚ,
        C.IsMatrixSymmetric ∧ C.IsRigid ∧
        C.eval = SimpleBipartiteGraph.subPoly n m (F n m) ∧
        C.maxOrb ≤ c * (n + m + 1) ^ d
    let P4 : Prop := ∃ c d : ℕ, ∀ n m : ℕ,
      ∃ C : MatrixCircuit n m ℚ,
        C.IsMatrixSymmetric ∧
        C.eval = SimpleBipartiteGraph.subPoly n m (F n m) ∧
        C.totalSize ≤ c * (n + m + 1) ^ d
    (P1 ↔ P2) ∧ (P2 ↔ P3) ∧ (P3 ↔ P4)


/-- **Main Claim — Refutation of Conjecture 11 / Conjecture 7.7 of Dawar, Pago, and Seppelt
(ITCS 2026 / `arXiv:2502.06740v4`):**
There exists an explicit family `F : ℕ → ℕ → SimpleBipartiteGraph` of spanning simple
bipartite graphs (`(F n m).left = n` and `(F n m).right = m`), isolate-free together with
their bipartite complements for all `n ≥ 4` and `m ≥ 3`, such that `lvc_{n,m}(F_{n,m})` grows
linearly, `sub_{F_{n,m}, n, m}` has counting width at most `3`, and `sub_{F_{n,m}, n, m}` is
computed by rigid `(Sym_n × Sym_m)`-symmetric circuits over `ℚ` of cubic total size and
quadratic maximum orbit size; in particular `¬ LogicalVertexCoverConjecture`. -/
def Claim.refute_logical_vertex_cover_conjecture : Prop :=
  (∃ F : ℕ → ℕ → SimpleBipartiteGraph,
    (∀ n m : ℕ, (F n m).left = n ∧ (F n m).right = m) ∧
    (∀ n m : ℕ, 4 ≤ n → 3 ≤ m →
      (F n m).HasNoIsolatedVertices ∧ (F n m).bipComplement.HasNoIsolatedVertices) ∧
    (∀ n m : ℕ, 4 ≤ n → n / 2 + 1 ≤ m →
      n / 2 + 1 ≤ (F n m).logicalVertexCoverNum n m) ∧
    (∀ n m : ℕ, HasEdgeWeightedCountingWidthLe 3 ((F n m).subPoly n m)) ∧
    (∀ n m : ℕ,
      ∃ C : MatrixCircuit n m ℚ,
        C.IsMatrixSymmetric ∧
        C.IsRigid ∧
        C.eval = (F n m).subPoly n m ∧
        C.totalSize ≤ 12 * (n + m + 1) ^ 3 ∧
        C.maxOrb ≤ (n + m + 1) ^ 2)) ∧
  ¬ LogicalVertexCoverConjecture

end TruthMines.Results.LogicalVertexCoverSubgraph

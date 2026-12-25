module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Relation

/-!
# Symmetric Linear Ideal Proof System and Cai–Fürer–Immerman Equations

Faithful definitions of (symmetric) algebraic circuits, the Ideal Proof System (`IPS`)
and its `y`-linear (Hilbert-like) symmetric fragment (`Γ-sym-IPS_LIN`), and the
Cai–Fürer–Immerman (`CFI`) polynomial equation system `F_CFI(G, u, a)` over `𝔽₂`,
following:

* Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  *Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345,
  pp. 40:1–40:18 (full version `arXiv:2504.16820`), Definitions 1, 3, 4, and 14.
-/

@[expose] public section

namespace TruthMines.Results.CFILinearSymmetricIPS

/-! ## 1. Algebraic circuits and `Γ`-symmetry (Definition 1 & Section 2.1) -/

/-- Labels of gates in an algebraic circuit over variable set `Z` and ring `F`:
addition (`+`), multiplication (`×`), input variables in `Z`, or constants in `F`. -/
inductive GateLabel (Z F : Type*)
  | add : GateLabel Z F
  | mul : GateLabel Z F
  | var : Z → GateLabel Z F
  | const : F → GateLabel Z F
  deriving DecidableEq

/-- Whether a `GateLabel` is an input/constant label (`Z ∪ F`) rather than an
internal arithmetic operation (`{+, ×}`). -/
def GateLabel.isInput {Z F : Type*} : GateLabel Z F → Bool
  | .add => false
  | .mul => false
  | .var _ => true
  | .const _ => true

/-- Action of a variable map `π : Z → Z` on gate labels, acting trivially on constants
in `F` and on internal operation labels `{+, ×}` (Section 2.1, p. 40:5). -/
def GateLabel.mapVar {Z F : Type*} (π : Z → Z) : GateLabel Z F → GateLabel Z F
  | .add => .add
  | .mul => .mul
  | .var z => .var (π z)
  | .const c => .const c

/-- An algebraic circuit `C = (D, W)` over variable set `Z` and ring `F`
(Dawar–Grädel–Kullmann–Pago, Definition 1, p. 40:4): a finite connected directed
acyclic graph with a unique output gate (out-degree `0`), where gates of in-degree `0`
carry labels in `Z ∪ F` and gates of positive in-degree carry labels in `{+, ×}`. -/
structure AlgebraicCircuit (Z F : Type*) where
  Gate : Type
  [fintypeGate : Fintype Gate]
  [decEqGate : DecidableEq Gate]
  wires : Finset (Gate × Gate)
  label : Gate → GateLabel Z F
  output : Gate
  acyclic : ∀ g : Gate, ¬ Relation.TransGen (fun u v => (u, v) ∈ wires) g g
  label_iff_inDeg : ∀ g : Gate, (∀ u : Gate, (u, g) ∉ wires) ↔ (label g).isInput = true
  unique_output : ∀ g : Gate, (∀ v : Gate, (g, v) ∉ wires) ↔ g = output
  connected : ∀ g : Gate,
    Relation.ReflTransGen (fun u v => (u, v) ∈ wires ∨ (v, u) ∈ wires) g output

attribute [instance] AlgebraicCircuit.fintypeGate AlgebraicCircuit.decEqGate

namespace AlgebraicCircuit

/-- The size `|C| := |D|` of an algebraic circuit is its number of gates
(Definition 1, p. 40:4). -/
def size {Z F : Type*} (C : AlgebraicCircuit Z F) : ℕ :=
  Fintype.card C.Gate

/-- Incoming child gates `{u ∈ D | (u, g) ∈ W}` of a gate `g`. -/
def inChildren {Z F : Type*} (C : AlgebraicCircuit Z F) (g : C.Gate) : Finset C.Gate :=
  Finset.univ.filter fun u => (u, g) ∈ C.wires

lemma mem_inChildren {Z F : Type*} (C : AlgebraicCircuit Z F) (u g : C.Gate) :
    u ∈ C.inChildren g ↔ (u, g) ∈ C.wires := by
  simp [inChildren]

lemma wires_wf {Z F : Type*} (C : AlgebraicCircuit Z F) :
    WellFounded (fun u v : C.Gate => (u, v) ∈ C.wires) := by
  let r := Relation.TransGen fun u v : C.Gate => (u, v) ∈ C.wires
  have : IsTrans C.Gate r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl r := ⟨C.acyclic⟩
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  exact Subrelation.wf (fun {_ _} h => Relation.TransGen.single h) hwf

/-- Polynomial `C_g(x) ∈ F[Z]` computed at gate `g` by evaluating input gates to
variables/constants and `+`, `×` to ring operations (Definition 1, p. 40:4). -/
noncomputable def evalGate {Z F : Type*} [CommRing F]
    (C : AlgebraicCircuit Z F) : C.Gate → MvPolynomial Z F :=
  C.wires_wf.fix fun g rec =>
    match C.label g with
    | .var z => MvPolynomial.X z
    | .const c => MvPolynomial.C c
    | .add => ∑ u ∈ (C.inChildren g).attach,
        rec u.1 ((C.mem_inChildren u.1 g).mp u.2)
    | .mul => ∏ u ∈ (C.inChildren g).attach,
        rec u.1 ((C.mem_inChildren u.1 g).mp u.2)

/-- The polynomial `C(x) ∈ F[Z]` computed at the output gate of `C`. -/
noncomputable def eval {Z F : Type*} [CommRing F]
    (C : AlgebraicCircuit Z F) : MvPolynomial Z F :=
  C.evalGate C.output

/-- A variable permutation `π : Z → Z` extends to a circuit automorphism of `C = (D, W)`
if some bijection `σ ∈ Sym(D)` preserves `W` and internal labels while mapping input
labels by `π` (Section 2.1, p. 40:5). -/
def ExtendsToAutomorphism {Z F : Type*}
    (C : AlgebraicCircuit Z F) (π : Z → Z) : Prop :=
  ∃ σ : Equiv.Perm C.Gate,
    (∀ u v : C.Gate, (σ u, σ v) ∈ C.wires ↔ (u, v) ∈ C.wires) ∧
    (∀ g : C.Gate, C.label (σ g) = (C.label g).mapVar π)

end AlgebraicCircuit

/-! ## 2. Ideal Proof System and `Γ-sym-IPS_LIN` (Definitions 3 & 4, Section 3.2) -/

/-- Substitution `C(x, y) ↦ C(x, 0)` setting all placeholder variables `Y` to `0`. -/
noncomputable def evalZeroY {X Y F : Type*} [CommRing F] :
    MvPolynomial (X ⊕ Y) F →ₐ[F] MvPolynomial X F :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))

/-- Substitution `C(x, y) ↦ C(x, f)` replacing each placeholder `y ∈ Y` with its axiom `f_y(x)`. -/
noncomputable def evalAxioms {X Y F : Type*} [CommRing F]
    (axioms : Y → MvPolynomial X F) :
    MvPolynomial (X ⊕ Y) F →ₐ[F] MvPolynomial X F :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X axioms)

/-- `P(x, y) ∈ F[X ⊎ Y]` is an IPS certificate of unsatisfiability of `axioms` if
`P(x, 0) = 0` and `P(x, f) = 1` as formal polynomial identities (Definition 3, p. 40:7). -/
def IsIPSCertificate {X Y F : Type*} [CommRing F]
    (axioms : Y → MvPolynomial X F) (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  evalZeroY P = 0 ∧ evalAxioms axioms P = 1

/-- `P(x, y) ∈ F[X ⊎ Y]` is `y`-linear (Hilbert-like, `IPS_LIN`, Section 3.2, p. 40:7)
if `P(x, y) = ∑_{y ∈ Y} y · g_y(x)` for some family `g : Y → F[X]`. -/
def IsYLinear {X Y F : Type*} [Fintype Y] [CommRing F]
    (P : MvPolynomial (X ⊕ Y) F) : Prop :=
  ∃ g : Y → MvPolynomial X F,
    P = ∑ y : Y, MvPolynomial.X (Sum.inr y) * MvPolynomial.rename Sum.inl (g y)

/-- `C` is a `Γ`-symmetric `y`-linear IPS refutation (`Γ-sym-IPS_LIN`, Definition 4 &
Section 3.2, pp. 40:7–40:8) of `axioms : Y → F[X]` under actions `actX : Γ → X → X` and
`actY : Γ → Y → Y` if:
1. the lifted `Γ`-action on `Y` is equivariant with the `Γ`-action on `axioms`
   (`π(f_y) = f_{π(y)}` for every `π ∈ Γ` and `y ∈ Y`),
2. `C` computes a `y`-linear IPS certificate of unsatisfiability of `axioms`, and
3. every `π ∈ Γ` extends to a DAG automorphism of `C` under `actX π ⊎ actY π`. -/
structure IsSymLinearIPSRefutation {X Y F Γ : Type*} [Fintype Y] [CommRing F]
    (axioms : Y → MvPolynomial X F)
    (actX : Γ → X → X) (actY : Γ → Y → Y)
    (C : AlgebraicCircuit (X ⊕ Y) F) : Prop where
  equivariant : ∀ (π : Γ) (y : Y),
    MvPolynomial.rename (actX π) (axioms y) = axioms (actY π y)
  certificate : IsIPSCertificate axioms C.eval
  yLinear : IsYLinear C.eval
  symmetric : ∀ π : Γ, C.ExtendsToAutomorphism (Sum.map (actX π) (actY π))

/-! ## 3. Cai–Fürer–Immerman equation system `F_CFI(G, u, a)` over `𝔽₂` (Definition 14) -/

/-- The variable set `X = {x^e_i | e ∈ E(G), i ∈ 𝔽₂}` of `F_CFI(G, u, a)`. -/
abbrev CFIVar {V : Type*} (G : SimpleGraph V) : Type _ :=
  G.edgeSet × ZMod 2

/-- Incident edges `E(v) = {e ∈ E(G) | v ∈ e}` of a vertex `v` in `G`. -/
abbrev IncidentEdge {V : Type*} (G : SimpleGraph V) (v : V) : Type _ :=
  {e : G.edgeSet // v ∈ (e : Sym2 V)}

/-- Placeholder variable / axiom index set `Y` for `F_CFI(G, u, a)`
(Definition 14, p. 40:13, & `arXiv:2504.16820` Appendix C.1, p. 22):
* `vertex v α` for each `v ∈ V` and local bit assignment `α : E(v) → 𝔽₂`,
* `edge e` for each `e ∈ E(G)`, and
* `bool e i` for each `e ∈ E(G)` and `i ∈ 𝔽₂`. -/
inductive CFIAxiomIdx {V : Type*} (G : SimpleGraph V)
  | vertex (v : V) (α : IncidentEdge G v → ZMod 2) : CFIAxiomIdx G
  | edge (e : G.edgeSet) : CFIAxiomIdx G
  | bool (e : G.edgeSet) (i : ZMod 2) : CFIAxiomIdx G

noncomputable instance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Fintype (CFIAxiomIdx G) := by
  classical
  let E1 := Σ v : V, (IncidentEdge G v → ZMod 2)
  let E2 := G.edgeSet
  let E3 := G.edgeSet × ZMod 2
  exact Fintype.ofEquiv (E1 ⊕ E2 ⊕ E3)
    { toFun := fun
        | Sum.inl ⟨v, α⟩ => .vertex v α
        | Sum.inr (Sum.inl e) => .edge e
        | Sum.inr (Sum.inr ⟨e, i⟩) => .bool e i
      invFun := fun
        | .vertex v α => Sum.inl ⟨v, α⟩
        | .edge e => Sum.inr (Sum.inl e)
        | .bool e i => Sum.inr (Sum.inr ⟨e, i⟩)
      left_inv := fun x => by rcases x with ⟨v, α⟩ | (e | ⟨e, i⟩) <;> rfl
      right_inv := fun y => by cases y <;> rfl }

/-- The CFI polynomial equation system `F_CFI(G, u, a)` over `𝔽₂` (Definition 14, p. 40:13):
* for `v ≠ u` and `α : E(v) → 𝔽₂`: `(∑_{e ∈ E(v)} x^e_{α(e)}) - (∑_{e ∈ E(v)} α(e)) = 0`,
* for `v = u` and `α : E(u) → 𝔽₂`: `(∑_{e ∈ E(u)} x^e_{α(e)}) - (∑_{e ∈ E(u)} α(e) + a) = 0`,
* for `e ∈ E(G)`: `x^e_0 + x^e_1 - 1 = 0`,
* Boolean axioms `(x^e_i)^2 - x^e_i = 0` for all `e ∈ E(G)` and `i ∈ 𝔽₂`. -/
noncomputable def cfiAxiom {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) (a : ZMod 2) :
    CFIAxiomIdx G → MvPolynomial (CFIVar G) (ZMod 2)
  | .vertex v α =>
      (∑ e : IncidentEdge G v, MvPolynomial.X (e.1, α e)) -
        MvPolynomial.C ((∑ e : IncidentEdge G v, α e) + if v = u then a else 0)
  | .edge e =>
      MvPolynomial.X (e, 0) + MvPolynomial.X (e, 1) - 1
  | .bool e i =>
      (MvPolynomial.X (e, i)) ^ 2 - MvPolynomial.X (e, i)

/-- The CFI edge-flip symmetry condition: `π ∈ 𝔽₂^{E(G)}` flips an even number of edges
incident to every vertex `v ∈ V` (Section 6.1, p. 40:14). -/
def IsEvenEdgeFlip {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : G.edgeSet → ZMod 2) : Prop :=
  ∀ v : V, (∑ e : IncidentEdge G v, π e.1) = 0

/-- The CFI edge-flip symmetry group `Γ(G) ≤ (𝔽₂^{E(G)}, +)` (Section 6.1, p. 40:14). -/
abbrev CFISymGroup {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Type _ :=
  {π : G.edgeSet → ZMod 2 // IsEvenEdgeFlip G π}

/-- Action of `π ∈ Γ(G)` on CFI variables `x^e_i ↦ x^e_{i + π_e}` (Section 6.1, p. 40:14). -/
def cfiActVar {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : CFISymGroup G) : CFIVar G → CFIVar G
  | (e, i) => (e, i + π.1 e)

/-- Lifted action of `π ∈ Γ(G)` on CFI axiom placeholders `Y`
(`arXiv:2504.16820` Appendix C.1, p. 22). -/
def cfiActAxiom {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (π : CFISymGroup G) : CFIAxiomIdx G → CFIAxiomIdx G
  | .vertex v α => .vertex v (fun e => α e + π.1 e.1)
  | .edge e => .edge e
  | .bool e i => .bool e (i + π.1 e)

/-! ## 4. Main Claim -/

/-- **Main Claim (Resolving the CFI `sym-IPS_LIN` Open Question of Dawar–Grädel–Kullmann–Pago,
MFCS 2025):**
For every finite `3`-regular simple graph `G` on vertex set `V` and every distinguished
vertex `u ∈ V`, the unsatisfiable Cai–Fürer–Immerman equation system `F_CFI(G, u, 1)` over
`𝔽₂` admits a `Γ(G)`-symmetric `y`-linear Ideal Proof System refutation of size at most
`55 |V|`. -/
def Claim.cfi_linear_sym_ips_refutation.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v = 3) →
    ∀ (v₀ : V),
      ∃ C : AlgebraicCircuit (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2),
        IsSymLinearIPSRefutation (cfiAxiom G v₀ 1)
          (cfiActVar (G := G)) (cfiActAxiom (G := G)) C ∧
        C.size ≤ 55 * Fintype.card V

end TruthMines.Results.CFILinearSymmetricIPS

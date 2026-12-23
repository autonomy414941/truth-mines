module

public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Topologically ordered division-free arithmetic circuits

The existing finite, ordered arithmetic gate DAG and its formal multivariate-polynomial evaluation over a commutative ring. Wires are variables, scalars, or previous gates; different gates may reuse the same wire.

Consolidated from the existing tetrahedron tensor circuit implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.DivisionFree

open scoped BigOperators Classical

/-! ## Division-free arithmetic circuit DAGs -/

/-- Binary arithmetic operations permitted in a division-free arithmetic circuit. -/
inductive GateOp : Type
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

/-- Formal polynomial operation performed by a binary arithmetic gate. -/
noncomputable def GateOp.applyPoly {K V : Type*} [CommRing K] :
    GateOp → MvPolynomial V K → MvPolynomial V K → MvPolynomial V K
  | .add, p, q => p + q
  | .sub, p, q => p - q
  | .mul, p, q => p * q

@[simp]
lemma GateOp.map_applyPoly {K V U : Type*} [CommRing K]
    (φ : MvPolynomial V K →+* MvPolynomial U K) (op : GateOp)
    (p q : MvPolynomial V K) :
    φ (op.applyPoly p q) = op.applyPoly (φ p) (φ q) := by
  cases op <;> simp [GateOp.applyPoly]

/-- Wire available before gate `m`: an input variable in `V`, a scalar constant in `K`,
or an earlier gate output in `Fin m`. -/
abbrev WireRef (K V : Type*) (m : ℕ) : Type _ := V ⊕ K ⊕ Fin m

/-- Embed a wire reference from `m` gates into `m + 1` gates. -/
def WireRef.weaken {K V : Type*} {m : ℕ} : WireRef K V m → WireRef K V (m + 1)
  | .inl v => .inl v
  | .inr (.inl c) => .inr (.inl c)
  | .inr (.inr i) => .inr (.inr i.castSucc)

/-- Topologically ordered DAG of `m` binary `{+, -, ×}` gates with leaves in `V ⊕ K`. -/
inductive CircuitDag (K V : Type*) : ℕ → Type _
  | nil : CircuitDag K V 0
  | snoc {m : ℕ} (prev : CircuitDag K V m) (op : GateOp)
      (lhs rhs : WireRef K V m) : CircuitDag K V (m + 1)

/-- Formal polynomial computed at internal gate `i : Fin m` of `d : CircuitDag K V m`. -/
noncomputable def evalDag {K V : Type*} [CommRing K] :
    {m : ℕ} → CircuitDag K V m → Fin m → MvPolynomial V K
  | 0, .nil, i => i.elim0
  | _ + 1, .snoc prev op lhs rhs, i =>
      Fin.lastCases
        (op.applyPoly
          (Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag prev)) lhs)
          (Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag prev)) rhs))
        (evalDag prev) i

/-- Formal polynomial carried by a wire reference in `d : CircuitDag K V m`. -/
noncomputable def evalWire {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) : WireRef K V m → MvPolynomial V K :=
  Sum.elim MvPolynomial.X (Sum.elim MvPolynomial.C (evalDag d))

@[simp]
lemma evalWire_inl {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (v : V) :
    evalWire d (.inl v) = MvPolynomial.X v := rfl

@[simp]
lemma evalWire_const {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (c : K) :
    evalWire d (.inr (.inl c)) = MvPolynomial.C c := rfl

@[simp]
lemma evalWire_weaken {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (op : GateOp) (lhs rhs w : WireRef K V m) :
    evalWire (.snoc d op lhs rhs) (WireRef.weaken w) = evalWire d w := by
  rcases w with v | (c | i) <;> simp [WireRef.weaken, evalWire, evalDag]

@[simp]
lemma evalWire_last {K V : Type*} [CommRing K] {m : ℕ}
    (d : CircuitDag K V m) (op : GateOp) (lhs rhs : WireRef K V m) :
    evalWire (.snoc d op lhs rhs) (.inr (.inr (Fin.last m))) =
      op.applyPoly (evalWire d lhs) (evalWire d rhs) := by
  simp [evalWire, evalDag]

/-- A division-free arithmetic circuit over `K` on variable set `V`, with `size` internal binary
`{+, -, ×}` gates and a designated output wire. -/
structure ArithmeticCircuit (K V : Type*) : Type _ where
  size : ℕ
  dag : CircuitDag K V size
  output : WireRef K V size

/-- Formal multivariate polynomial computed by an arithmetic circuit. -/
noncomputable def ArithmeticCircuit.eval {K V : Type*} [CommRing K]
    (C : ArithmeticCircuit K V) : MvPolynomial V K :=
  evalWire C.dag C.output

/-- Multi-output division-free arithmetic circuit sharing a single underlying gate DAG. -/
structure MultiCircuit (K V O : Type*) : Type _ where
  size : ℕ
  dag : CircuitDag K V size
  outs : O → WireRef K V size

/-- Formal polynomial computed at output `o : O` of a multi-output circuit. -/
noncomputable def MultiCircuit.eval {K V O : Type*} [CommRing K]
    (C : MultiCircuit K V O) (o : O) : MvPolynomial V K :=
  evalWire C.dag (C.outs o)

/-- Single-output projection of a multi-output circuit. -/
def MultiCircuit.toSingle {K V O : Type*} (C : MultiCircuit K V O) (o : O) :
    ArithmeticCircuit K V :=
  ⟨C.size, C.dag, C.outs o⟩

@[simp]
lemma MultiCircuit.size_toSingle {K V O : Type*}
    (C : MultiCircuit K V O) (o : O) :
    (C.toSingle o).size = C.size := rfl

@[simp]
lemma MultiCircuit.eval_toSingle {K V O : Type*} [CommRing K]
    (C : MultiCircuit K V O) (o : O) :
    (C.toSingle o).eval = C.eval o := rfl

end TruthMines.Core.Complexity.DivisionFree

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Statements for Improved `(4n - 9d + 5)` General Boolean Circuit Size Lower Bounds

Core definitions for unrestricted fan-in-two Boolean circuits over `B₂` (`FullBinaryGate`,
`OutputPin`, `FullBinaryCircuit`, `FullBinaryCircuit.eval`, `FullBinaryCircuit.syntacticUsedInputs`,
`FullBinaryCircuit.syntacticUnusedInputs`) and affine / quadratic dispersers (`IsAffineDisperser`,
`IsQuadraticVariety`, `IsQuadraticDisperser`), together with the closed `Claim.*` propositions.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PvsNPCircuitReductions

/-- A fan-in-two Boolean gate at topological position `idx` reading two earlier wires in
`Fin (n + idx)` (`< n` for primary inputs, `n + j` with `j < idx` for earlier gates). -/
structure FullBinaryGate (n idx : ℕ) where
  op : ZMod 2 → ZMod 2 → ZMod 2
  left : Fin (n + idx)
  right : Fin (n + idx)

/-- Output pin of a circuit on `wCount` total wires: either a fixed constant or a wire literal. -/
inductive OutputPin (wCount : ℕ) : Type
  | constBit (b : ZMod 2) : OutputPin wCount
  | wireLit (w : Fin wCount) (neg : ZMod 2) : OutputPin wCount

/-- Unrestricted fan-in-two, unbounded-fan-out Boolean circuit over the full sixteen-operation
binary basis `B₂` on `n` primary inputs with `numGates` internal gates. -/
structure FullBinaryCircuit (n : ℕ) where
  numGates : ℕ
  gates : (idx : Fin numGates) → FullBinaryGate n idx.val
  output : OutputPin (n + numGates)

namespace FullBinaryCircuit

/-- Prefix wire evaluation up to the first `t ≤ C.numGates` gates. -/
def prefixEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, w => x ⟨w.val, by omega⟩
  | t + 1, ht, w =>
      let prev := C.prefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + t then
        prev ⟨w.val, hw⟩
      else
        let g := C.gates ⟨t, ht⟩
        g.op (prev g.left) (prev g.right)

/-- Value of wire `w : Fin (n + C.numGates)` on input `x`. -/
def wireEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    (w : Fin (n + C.numGates)) : ZMod 2 :=
  C.prefixEval x C.numGates le_rfl w

/-- Boolean value computed by `C` on input `x : Fin n → ZMod 2`. -/
def eval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) : ZMod 2 :=
  match C.output with
  | OutputPin.constBit b => b
  | OutputPin.wireLit w neg => C.wireEval x w + neg

/-- Decidable predicate testing whether `out : OutputPin wCount` reads wire index `k`. -/
def isOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) : Prop :=
  match out with
  | OutputPin.constBit _ => False
  | OutputPin.wireLit w _ => w.val = k

instance instDecidableIsOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) :
    Decidable (isOutputWire out k) := by
  cases out <;> unfold isOutputWire <;> infer_instance

/-- Set of primary inputs `i : Fin n` syntactically read by at least one gate or by `C.output`. -/
def syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (∃ idx : Fin C.numGates,
      (C.gates idx).left.val = i.val ∨ (C.gates idx).right.val = i.val) ∨
    isOutputWire C.output i.val

/-- Set of primary inputs never referenced anywhere in `C`. -/
def syntacticUnusedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ \ C.syntacticUsedInputs

end FullBinaryCircuit

/-- `IsAffineDisperser d f` holds when `f : (Fin n → ZMod 2) → ZMod 2` is non-constant on every
`d`-dimensional affine subspace `{b + L u | u ∈ 𝔽₂ᵈ}` (`L` injective `𝔽₂`-linear). -/
def IsAffineDisperser {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (b : Fin n → ZMod 2)
    (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
    Function.Injective L →
    ∃ u v : Fin d → ZMod 2, f (b + L u) ≠ f (b + L v)

/-- An `(n, k)`-quadratic variety in `𝔽₂ⁿ` is the common zero set of `t ≤ k` polynomials in
`MvPolynomial (Fin n) (ZMod 2)` of total degree `≤ 2`. -/
def IsQuadraticVariety {n : ℕ} (k : ℕ) (S : Finset (Fin n → ZMod 2)) : Prop :=
  ∃ (t : ℕ) (_ : t ≤ k) (polys : Fin t → MvPolynomial (Fin n) (ZMod 2)),
    (∀ j : Fin t, (polys j).totalDegree ≤ 2) ∧
    ∀ x : Fin n → ZMod 2, x ∈ S ↔ ∀ j : Fin t, MvPolynomial.eval x (polys j) = 0

/-- An `(n, k, s)`-quadratic disperser is a Boolean function non-constant on every
`(n, k)`-quadratic variety of size at least `s`. -/
def IsQuadraticDisperser {n : ℕ} (k s : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ S : Finset (Fin n → ZMod 2),
    IsQuadraticVariety k S → s ≤ S.card →
    ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y

/-! ## Claims -/

/-- **Improved `(4n - 9d + 5 u₀ + 5)` Unrestricted General `B₂` Circuit Lower Bound for Affine
Dispersers** (settled frontier form). -/
def Claim.fourInputsMinusNineDimGeneralCircuitLowerBoundForAffineDispersers_proved : Prop :=
  ∀ (n d : ℕ), d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) (f : (Fin n → ZMod 2) → ZMod 2),
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d

/-- Implicit-parameter form of the `(4n - 9d + 5 u₀ + 5)` affine disperser circuit lower bound. -/
def Claim.four_mul_inputs_add_five_unused_add_five_le_of_affineDisperser : Prop :=
  ∀ {n d : ℕ}, d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2},
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 5 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 9 * d

/-- Direct `(4n - 9d + 5)` general `B₂` circuit lower bound for affine dispersers. -/
def Claim.four_mul_inputs_add_five_le_of_affineDisperser : Prop :=
  ∀ {n d : ℕ}, d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2},
      IsAffineDisperser d f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 5 ≤ C.numGates + 9 * d

/-- Linear-variety corollary: `(4n - 9d + 5)` lower bound for `(n, n - d, 2^d)`-quadratic dispersers. -/
def Claim.four_mul_inputs_add_five_le_of_quadraticDisperser : Prop :=
  ∀ {n d : ℕ}, d + 1 ≤ n →
    ∀ (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2},
      IsQuadraticDisperser (n - d) (2 ^ d) f →
      (∀ x : Fin n → ZMod 2, C.eval x = f x) →
      4 * n + 5 ≤ C.numGates + 9 * d

/-- High-dimension Maiorana–McFarland `2(n - d)`-gate affine disperser upper-bound construction. -/
def Claim.exists_two_mul_codim_gate_affineDisperser : Prop :=
  ∀ {n d : ℕ}, d < n → n < 2 * d →
    ∃ (f : (Fin n → ZMod 2) → ZMod 2) (C : FullBinaryCircuit n),
      IsAffineDisperser d f ∧
      C.numGates = 2 * (n - d) ∧
      ∀ x : Fin n → ZMod 2, C.eval x = f x

end TruthMines.Results.PvsNPCircuitReductions

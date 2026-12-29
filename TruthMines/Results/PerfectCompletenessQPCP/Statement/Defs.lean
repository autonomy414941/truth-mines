module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates

/-!
# Adaptive and Non-Adaptive Quantum PCP Verifiers, Verifier-Independent Templates, and `UnivGate` Circuits

Formalizes per-instance adaptive and non-adaptive quantum probabilistically checkable proof
verifiers (`QPCP` and `QPCP_NA`, with the classical problem instance hardcoded into the verifier as
in Remark 1 following Definition 4 of Buhrman, Helsen, and Weggemans, *Quantum* **9**, 1791 (2025),
`arXiv:2403.04841v3`, Section 3, pp. 12–13), together with fixed verifier-independent circuit
templates (`TemplateStep` / `TemplateCircuit`) and concrete elementary quantum gate circuits over
the exact universal gate set `UnivGate` serialized over the finite alphabet `CircuitSym`:

* **`QubitBasis n` and `IsDensityMatrix`**: Computational basis `(Fin n → Bool)` of an `n`-qubit
  register and mixed quantum witness states `ρ : Matrix (QubitBasis M) (QubitBasis M) ℂ`
  (`ρ.PosSemidef ∧ ρ.trace = 1`).
* **`embedLocalOp`**: Canonical subsystem operator embedding lifting an operator on
  `W × QubitBasis t` along an injective proof-wire tuple `wires : Fin t ↪ Fin M` to
  `W × QubitBasis M` (acting as the identity on all `M - t` unqueried proof qubits).
* **`AdaptiveQPCPVerifier M q w L` (Definition 4)**: `q`-query adaptive quantum PCP verifier on an
  `M`-qubit quantum proof with `L`-qubit query-index PVM register (`M ≤ 2 ^ L`), `1`-qubit output
  register, `w`-qubit internal workspace initialized to `|0⟩`, local stage unitaries `V_0, …, V_q`
  where `V_t` touches only the `t` previously queried proof qubits, and `ValidDistinctQueries`
  enforcing Definition 4's in-range duplicate-free query invariant.
* **`NonAdaptiveQPCPVerifier M q' w' L'` (Definition 4a)**: `q'`-query non-adaptive quantum PCP
  verifier with a proof-independent query-selection unitary `selectUnitary` (`W₁`, touching zero
  proof qubits), a single simultaneous `q'`-index PVM enforcing duplicate-free queries
  (`ValidDistinctQueriesNA`), and a local verification unitary `verifyUnitary` (`W₂`, touching only
  the `q'` selected proof qubits).
* **`TemplateStep` / `TemplateCircuit` and `UnivGate` / `GateAdaptiveVerifier` /
  `GateNonAdaptiveVerifier` / `CircuitSym`**: Fixed verifier-independent circuit templates over
  `{H, X, Z, CNOT, Toffoli}` plus syntactic `1`-controlled stage placeholders `.ctrlStage`, and
  concrete zero-error elementary gate verifiers over `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}`
  with lossless flat serialization over `CircuitSym` for polynomial-time `FinTM2` compilation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.Complexity.FiniteStackTM2

/-! ## Qubit Registers, Binary Index Encoding, and Mixed Quantum States -/

/-- Computational basis of an `n`-qubit register. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- All-zero computational basis state `|0⋯0⟩` on `n` qubits. -/
def zeroQubits (n : ℕ) : QubitBasis n := fun _ => false

/-- Little-endian natural-number decoding of an `L`-qubit computational basis string. -/
def bitVecToNat {L : ℕ} (b : QubitBasis L) : ℕ :=
  ∑ k : Fin L, if b k then 2 ^ k.val else 0

/-- Little-endian `L`-qubit encoding of a natural number `m`. -/
def natToBitVec (L m : ℕ) : QubitBasis L :=
  fun k => m.testBit k.val

/-- Mixed quantum state (density matrix) on a finite basis `α`: positive semidefinite (which in
Mathlib includes Hermitian symmetry) and unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Rank-one projector `|ψ⟩⟨ψ|` associated with a state vector `ψ : α → ℂ`. -/
def pureDensityMatrix {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun a b => ψ a * star (ψ b)

/-- Canonical subsystem lifting of an operator `U` acting on workspace `W` and `t` active proof
qubits (`QubitBasis t`) to `W × QubitBasis M` along an injective tuple `wires : Fin t ↪ Fin M`,
acting identically on all `M - t` proof qubits outside `Set.range wires`. -/
def embedLocalOp {W : Type*} {t M : ℕ} (wires : Fin t ↪ Fin M)
    (U : Matrix (W × QubitBasis t) (W × QubitBasis t) ℂ) :
    Matrix (W × QubitBasis M) (W × QubitBasis M) ℂ :=
  Matrix.of fun wx wy =>
    if ∀ j : Fin M, (∀ a : Fin t, wires a ≠ j) → wx.2 j = wy.2 j then
      U (wx.1, fun a => wx.2 (wires a)) (wy.1, fun a => wy.2 (wires a))
    else
      0

/-- Initial workspace isometric embedding `|w₀⟩ ⊗ I_M : QubitBasis M → W × QubitBasis M`. -/
def workspaceInitEmbed {W : Type*} [DecidableEq W] (w₀ : W) (M : ℕ) :
    Matrix (W × QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun wx y => if wx.1 = w₀ ∧ wx.2 = y then 1 else 0

/-- Restrict an injective `t'`-wire tuple to its first `t ≤ t'` wires. -/
def prefixWires {t t' M : ℕ} (h : t ≤ t') (wires : Fin t' ↪ Fin M) : Fin t ↪ Fin M :=
  ⟨fun a => wires ⟨a.val, Nat.lt_of_lt_of_le a.isLt h⟩, fun a b hab => by
    have h' := wires.injective hab
    exact Fin.ext (Fin.mk.inj h')⟩

/-! ## Adaptive Quantum PCP Verifier (Buhrman–Helsen–Weggemans Definition 4) -/

/-- Workspace basis of an adaptive verifier: `L` query-index qubits, `1` output qubit, and `w`
internal ancilla qubits. -/
abbrev AdaptiveWorkspace (L w : ℕ) : Type := QubitBasis L × Bool × QubitBasis w

/-- Initial all-zero workspace state `|0⟩^{\otimes (L + 1 + w)}`. -/
def initAdaptiveWorkspace (L w : ℕ) : AdaptiveWorkspace L w :=
  (zeroQubits L, false, zeroQubits w)

/-- Projective measurement element `Π_b = |b⟩⟨b| ⊗ I` on the `L`-qubit query-index subregister. -/
def adaptiveIdxProj (L w : ℕ) (b : QubitBasis L) :
    Matrix (AdaptiveWorkspace L w) (AdaptiveWorkspace L w) ℂ :=
  Matrix.diagonal fun s => if s.1 = b then 1 else 0

/-- Binary output PVM element `Π^{\mathrm{out}}_{\mathrm{val}}` (`true` = accept `|1⟩`,
`false` = reject `|0⟩`). -/
def adaptiveOutProj (L w : ℕ) (val : Bool) :
    Matrix (AdaptiveWorkspace L w) (AdaptiveWorkspace L w) ℂ :=
  Matrix.diagonal fun s => if s.2.1 = val then 1 else 0

/-- A `q`-query adaptive quantum PCP verifier on an `M`-qubit proof (`Definition 4` of
Buhrman–Helsen–Weggemans, *Quantum* 9, 1791 (2025), p. 12). At stage `t ∈ {0, …, q}`, `stage t` is
a unitary acting solely on `AdaptiveWorkspace L w` and the `t` previously queried proof qubits. -/
structure AdaptiveQPCPVerifier (M q w L : ℕ) where
  hML : M ≤ 2 ^ L
  stage : ∀ (t : Fin (q + 1)),
    Matrix (AdaptiveWorkspace L w × QubitBasis t.val)
      (AdaptiveWorkspace L w × QubitBasis t.val) ℂ
  stage_unitary : ∀ t,
    stage t ∈ Matrix.unitaryGroup (AdaptiveWorkspace L w × QubitBasis t.val) ℂ

/-- Unnormalized contraction along the first `t ≤ q` adaptive queries specified by an injective
prefix `wires : Fin t ↪ Fin M`, starting from `|0_W⟩ ⊗ I_M`. -/
def adaptivePrefixOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) :
    ∀ (t : ℕ) (_ : t ≤ q) (_ : Fin t ↪ Fin M),
      Matrix (AdaptiveWorkspace L w × QubitBasis M) (QubitBasis M) ℂ
  | 0, _, _ => workspaceInitEmbed (initAdaptiveWorkspace L w) M
  | t + 1, ht, wires =>
      let prev := prefixWires (Nat.le_succ t) wires
      let idxBits := natToBitVec L (wires ⟨t, Nat.lt_succ_self t⟩).val
      ((adaptiveIdxProj L w idxBits) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        embedLocalOp prev (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) *
        adaptivePrefixOp V t (Nat.le_of_lt ht) prev

/-- Definition 4's in-range and duplicate-free query condition: after any valid distinct query
prefix `wires : Fin t ↪ Fin M` (`t < q`), every raw `L`-bit index outcome `b` outside `0, …, M - 1`
or repeating a previously queried index in `wires` occurs with zero amplitude on all proof states. -/
def ValidDistinctQueries {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) : Prop :=
  q ≤ M ∧
  ∀ (t : ℕ) (ht : t < q) (wires : Fin t ↪ Fin M) (b : QubitBasis L),
    (M ≤ bitVecToNat b ∨ ∃ s : Fin t, (wires s).val = bitVecToNat b) →
      ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
        embedLocalOp wires (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) *
        adaptivePrefixOp V t (Nat.le_of_lt ht) wires = 0

/-- Full branch operator along query path `wires : Fin q ↪ Fin M` ending in output `accept : Bool`
(`true` = accept `|1⟩`, `false` = reject `|0⟩`; cf. BHW25 Lemma 3, Eq. (2)). -/
def adaptiveOutcomeOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (wires : Fin q ↪ Fin M) (accept : Bool) :
    Matrix (AdaptiveWorkspace L w × QubitBasis M) (QubitBasis M) ℂ :=
  ((adaptiveOutProj L w accept) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
    embedLocalOp wires (V.stage ⟨q, Nat.lt_succ_self q⟩) *
    adaptivePrefixOp V q (le_refl q) wires

/-- Joint probability that `V` follows distinct query path `wires` and produces output `accept`
on an `M`-qubit proof state `ξ`. -/
def AdaptiveQPCPVerifier.pathOutcomeProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) (wires : Fin q ↪ Fin M) (accept : Bool) : ℝ :=
  let A := adaptiveOutcomeOp V wires accept
  (Aᴴ * A * ξ).trace.re

/-- Joint probability that `V` follows distinct query path `wires` on proof state `ξ`. -/
def AdaptiveQPCPVerifier.pathProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) (wires : Fin q ↪ Fin M) : ℝ :=
  let P := adaptivePrefixOp V q (le_refl q) wires
  (Pᴴ * P * ξ).trace.re

/-- Total acceptance probability of adaptive verifier `V` on `M`-qubit proof state `ξ`. -/
def AdaptiveQPCPVerifier.acceptProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) : ℝ :=
  ∑ wires : Fin q ↪ Fin M, V.pathOutcomeProb ξ wires true

/-- Total rejection probability of adaptive verifier `V` on `M`-qubit proof state `ξ`. -/
def AdaptiveQPCPVerifier.rejectProb {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) : ℝ :=
  ∑ wires : Fin q ↪ Fin M, V.pathOutcomeProb ξ wires false

/-! ## Non-Adaptive Quantum PCP Verifier (Buhrman–Helsen–Weggemans Definition 4a) -/

/-- Workspace basis of a `q'`-query non-adaptive verifier: `q'` index registers of `L'` qubits
each, `1` output qubit, and `w'` internal ancilla qubits. -/
abbrev NAWorkspace (q' L' w' : ℕ) : Type := (Fin q' → QubitBasis L') × Bool × QubitBasis w'

/-- Initial all-zero workspace state of a non-adaptive verifier. -/
def initNAWorkspace (q' L' w' : ℕ) : NAWorkspace q' L' w' :=
  (fun _ => zeroQubits L', false, zeroQubits w')

/-- Simultaneous projective measurement element `Π_{raw}` on all `q'` index registers. -/
def naRawTupleProj (q' L' w' : ℕ) (raw : Fin q' → QubitBasis L') :
    Matrix (NAWorkspace q' L' w') (NAWorkspace q' L' w') ℂ :=
  Matrix.diagonal fun s => if s.1 = raw then 1 else 0

/-- Simultaneous projective measurement element `Π_J` decoding to an injective `q'`-tuple
`J : Fin q' ↪ Fin M`. -/
def naTupleProj {M : ℕ} (q' L' w' : ℕ) (J : Fin q' ↪ Fin M) :
    Matrix (NAWorkspace q' L' w') (NAWorkspace q' L' w') ℂ :=
  naRawTupleProj q' L' w' (fun a => natToBitVec L' (J a).val)

/-- Binary output PVM element of a non-adaptive verifier (`true` = accept, `false` = reject). -/
def naOutProj (q' L' w' : ℕ) (val : Bool) :
    Matrix (NAWorkspace q' L' w') (NAWorkspace q' L' w') ℂ :=
  Matrix.diagonal fun s => if s.2.1 = val then 1 else 0

/-- A `q'`-query non-adaptive quantum PCP verifier on an `M`-qubit proof (`Definition 4a` of
Buhrman–Helsen–Weggemans, *Quantum* 9, 1791 (2025), p. 12):
1. `selectUnitary` (`W₁`) acts solely on `NAWorkspace q' L' w'` without touching the quantum proof;
2. a single PVM simultaneously measures all `q'` index registers;
3. `verifyUnitary` (`W₂`) acts solely on `NAWorkspace q' L' w'` and the `q'` selected proof qubits,
   followed by measuring the single output qubit. -/
structure NonAdaptiveQPCPVerifier (M q' w' L' : ℕ) where
  hML : M ≤ 2 ^ L'
  selectUnitary : Matrix (NAWorkspace q' L' w') (NAWorkspace q' L' w') ℂ
  select_unitary : selectUnitary ∈ Matrix.unitaryGroup (NAWorkspace q' L' w') ℂ
  verifyUnitary :
    Matrix (NAWorkspace q' L' w' × QubitBasis q') (NAWorkspace q' L' w' × QubitBasis q') ℂ
  verify_unitary :
    verifyUnitary ∈ Matrix.unitaryGroup (NAWorkspace q' L' w' × QubitBasis q') ℂ

/-- Definition 4a's in-range and duplicate-free query condition: every raw `q'`-tuple of `L'`-bit
strings with nonzero amplitude after `selectUnitary |0_{W'}⟩` decodes to `q'` pairwise-distinct
indices in `0, …, M - 1`. -/
def ValidDistinctQueriesNA {M q' w' L' : ℕ} (V : NonAdaptiveQPCPVerifier M q' w' L') : Prop :=
  q' ≤ M ∧
  ∀ (raw : Fin q' → QubitBasis L'),
    ((∃ a : Fin q', M ≤ bitVecToNat (raw a)) ∨
      ¬ Function.Injective (fun a : Fin q' => bitVecToNat (raw a))) →
      ∀ s : NAWorkspace q' L' w',
        (naRawTupleProj q' L' w' raw * V.selectUnitary) s (initNAWorkspace q' L' w') = 0

/-- Full branch operator of non-adaptive verifier `V` on injective query tuple `J : Fin q' ↪ Fin M`
ending in output `accept : Bool`. -/
def naOutcomeOp {M q' w' L' : ℕ} (V : NonAdaptiveQPCPVerifier M q' w' L')
    (J : Fin q' ↪ Fin M) (accept : Bool) :
    Matrix (NAWorkspace q' L' w' × QubitBasis M) (QubitBasis M) ℂ :=
  ((naOutProj q' L' w' accept) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
    embedLocalOp J V.verifyUnitary *
    (((naTupleProj q' L' w' J * V.selectUnitary) ⊗ₖ
      (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ)) *
      workspaceInitEmbed (initNAWorkspace q' L' w') M)

/-- Total acceptance probability of non-adaptive verifier `V` on `M`-qubit proof state `ξ`. -/
def NonAdaptiveQPCPVerifier.acceptProbNA {M q' w' L' : ℕ}
    (V : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) : ℝ :=
  ∑ J : Fin q' ↪ Fin M,
    let A := naOutcomeOp V J true
    (Aᴴ * A * ξ).trace.re

/-- Total rejection probability of non-adaptive verifier `V` on `M`-qubit proof state `ξ`. -/
def NonAdaptiveQPCPVerifier.rejectProbNA {M q' w' L' : ℕ}
    (V : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) : ℝ :=
  ∑ J : Fin q' ↪ Fin M,
    let A := naOutcomeOp V J false
    (Aᴴ * A * ξ).trace.re

/-! ## Reduced Output Witness State (Witness-Restoration Semantics) -/

/-- Partial trace over `NAWorkspace q' L' w'`, projecting a joint operator on
`NAWorkspace q' L' w' × QubitBasis M` onto the `M`-qubit proof register `QubitBasis M`. -/
def partialTraceNAWorkspace {M q' w' L' : ℕ}
    (ρ : Matrix (NAWorkspace q' L' w' × QubitBasis M)
                (NAWorkspace q' L' w' × QubitBasis M) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y => ∑ ws : NAWorkspace q' L' w', ρ (ws, x) (ws, y)

/-- Reduced `M`-qubit state remaining on the proof register after running non-adaptive verifier `V`
on input proof state `ξ` (summing over all duplicate-free query tuples `J` and both measurement
outcomes `accept ∈ {true, false}`). -/
def NonAdaptiveQPCPVerifier.outputWitnessState {M q' w' L' : ℕ}
    (V : NonAdaptiveQPCPVerifier M q' w' L')
    (ξ : Matrix (QubitBasis M) (QubitBasis M) ℂ) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  ∑ J : Fin q' ↪ Fin M,
    (partialTraceNAWorkspace (naOutcomeOp V J true * ξ * (naOutcomeOp V J true)ᴴ) +
     partialTraceNAWorkspace (naOutcomeOp V J false * ξ * (naOutcomeOp V J false)ᴴ))

/-! ## Verifier-Independent Circuit Templates (`TemplateStep`) -/

/-- Canonical bit flattening of `AdaptiveWorkspace L w × QubitBasis t` onto `L + 1 + w + t` wires. -/
def decodeAdaptiveWires (L w t : ℕ) (bits : QubitBasis (L + 1 + w + t)) :
    AdaptiveWorkspace L w × QubitBasis t :=
  ((fun i => bits ⟨i.val, by omega⟩,
    bits ⟨L, by omega⟩,
    fun j => bits ⟨L + 1 + j.val, by omega⟩),
   fun k => bits ⟨L + 1 + w + k.val, by omega⟩)

/-- Canonical bit flattening of `NAWorkspace q' L' w'` onto `q' * L' + 1 + w'` wires. -/
def decodeNAWorkspaceWires (q' L' w' : ℕ) (bits : QubitBasis (q' * L' + 1 + w')) :
    NAWorkspace q' L' w' :=
  (fun a i => bits ⟨a.val * L' + i.val, by
      have ha : a.val + 1 ≤ q' := a.isLt
      have hmul : a.val * L' + L' ≤ q' * L' := by
        simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right L' ha
      omega⟩,
   bits ⟨q' * L', by omega⟩,
   fun j => bits ⟨q' * L' + 1 + j.val, by omega⟩)

/-- Canonical bit flattening of `NAWorkspace q' L' w' × QubitBasis q'` onto
`q' * L' + 1 + w' + q'` wires. -/
def decodeNAVerifyWires (q' L' w' : ℕ) (bits : QubitBasis (q' * L' + 1 + w' + q')) :
    NAWorkspace q' L' w' × QubitBasis q' :=
  (decodeNAWorkspaceWires q' L' w' (fun idx => bits ⟨idx.val, by omega⟩),
   fun k => bits ⟨q' * L' + 1 + w' + k.val, by omega⟩)

/-- Verifier-independent circuit template instructions over elementary `{H, X, Z, CNOT, Toffoli}`
gates and `1`-qubit controlled stage-call slots `ctrlStage t invert ctrl wires` on `N` wires.
Crucially, `TemplateStep q L w N` depends only on the register widths `(q, L, w, N)` and **not** on
the verifier `V`, so circuit templates are fixed syntactically before any verifier `V` is supplied. -/
inductive TemplateStep (q L w N : ℕ) : Type
  | hadamard (a : Fin N)
  | pauliX (a : Fin N)
  | pauliZ (a : Fin N)
  | cnot (ctrl targ : Fin N) (hne : ctrl ≠ targ)
  | toffoli (c₁ c₂ targ : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ targ) (h₂t : c₂ ≠ targ)
  | ctrlStage (t : Fin (q + 1)) (invert : Bool) (ctrl : Fin N)
      (wires : Fin (L + 1 + w + t.val) ↪ Fin N) (hdisj : ∀ i, wires i ≠ ctrl)

/-- Update a single wire `a` of an `N`-qubit computational basis state `x`. -/
def updateWire {N : ℕ} (x : QubitBasis N) (a : Fin N) (v : Bool) : QubitBasis N :=
  fun i => if i = a then v else x i

/-- Exact `2^N × 2^N` unitary matrix semantics of a `TemplateStep q L w N` when its stage slots are
interpreted by `V : AdaptiveQPCPVerifier M q w L`. -/
noncomputable def evalTemplateStep {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (step : TemplateStep q L w N) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  match step with
  | .hadamard a =>
      Matrix.of fun x y =>
        if ∀ i : Fin N, i ≠ a → x i = y i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
        else 0
  | .pauliX a =>
      Matrix.of fun x y => if x = updateWire y a (!y a) then 1 else 0
  | .pauliZ a =>
      Matrix.of fun x y => if x = y then (if y a then -1 else 1) else 0
  | .cnot ctrl targ _ =>
      Matrix.of fun x y => if x = updateWire y targ (xor (y ctrl) (y targ)) then 1 else 0
  | .toffoli c₁ c₂ targ _ _ _ =>
      Matrix.of fun x y =>
        if x = updateWire y targ (xor (y c₁ && y c₂) (y targ)) then 1 else 0
  | .ctrlStage t invert ctrl wires _ =>
      let Uraw := if invert then (V.stage t)ᴴ else V.stage t
      Matrix.of fun x y =>
        if x ctrl = y ctrl then
          if y ctrl then
            if ∀ j : Fin N, (∀ i, wires i ≠ j) → x j = y j then
              Uraw (decodeAdaptiveWires L w t.val (fun i => x (wires i)))
                   (decodeAdaptiveWires L w t.val (fun i => y (wires i)))
            else 0
          else
            if x = y then 1 else 0
        else 0

/-- A verifier-independent circuit template on `N` qubits, applied from head to tail. -/
abbrev TemplateCircuit (q L w N : ℕ) : Type :=
  List (TemplateStep q L w N)

/-- Unitary matrix evaluated by running `C : TemplateCircuit q L w N` from head to tail against
the stage unitaries of `V`. -/
noncomputable def evalTemplateCircuit {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (C : TemplateCircuit q L w N) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  C.foldl (fun acc g => evalTemplateStep V g * acc) 1

/-! ## Concrete Elementary Universal Gate Circuits (`UnivGate`) and `P`-Uniformity -/

/-- Standard elementary universal quantum gate set `{H, S, S†, T, T†, X, Z, CNOT, Toffoli}` on `N`
wires, closed under exact `1`-gate inversion and exact zero-error `1`-controlled synthesis with one
clean `|0⟩` ancilla qubit. -/
inductive UnivGate (N : ℕ) : Type
  | hadamard (a : Fin N)
  | phaseS (a : Fin N)
  | phaseSdg (a : Fin N)
  | phaseT (a : Fin N)
  | phaseTdg (a : Fin N)
  | pauliX (a : Fin N)
  | pauliZ (a : Fin N)
  | cnot (ctrl targ : Fin N) (hne : ctrl ≠ targ)
  | toffoli (c₁ c₂ targ : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ targ) (h₂t : c₂ ≠ targ)
  deriving DecidableEq

/-- Exact `2^N × 2^N` unitary matrix semantics of an elementary universal gate `UnivGate N`. -/
noncomputable def evalUnivGate {N : ℕ} (g : UnivGate N) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  match g with
  | .hadamard a =>
      Matrix.of fun x y =>
        if ∀ i : Fin N, i ≠ a → x i = y i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
        else 0
  | .phaseS a =>
      Matrix.of fun x y => if x = y then (if y a then Complex.I else 1) else 0
  | .phaseSdg a =>
      Matrix.of fun x y => if x = y then (if y a then -Complex.I else 1) else 0
  | .phaseT a =>
      Matrix.of fun x y =>
        if x = y then
          if y a then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I) else 1
        else 0
  | .phaseTdg a =>
      Matrix.of fun x y =>
        if x = y then
          if y a then ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I) else 1
        else 0
  | .pauliX a =>
      Matrix.of fun x y => if x = updateWire y a (!y a) then 1 else 0
  | .pauliZ a =>
      Matrix.of fun x y => if x = y then (if y a then -1 else 1) else 0
  | .cnot ctrl targ _ =>
      Matrix.of fun x y => if x = updateWire y targ (xor (y ctrl) (y targ)) then 1 else 0
  | .toffoli c₁ c₂ targ _ _ _ =>
      Matrix.of fun x y =>
        if x = updateWire y targ (xor (y c₁ && y c₂) (y targ)) then 1 else 0

/-- Unitary matrix evaluated by running an elementary universal circuit `List (UnivGate N)` from
head to tail. -/
noncomputable def evalUnivCircuit {N : ℕ} (C : List (UnivGate N)) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  C.foldl (fun acc g => evalUnivGate g * acc) 1

/-- Concrete gate-level description of a hardcoded-input `q`-query adaptive quantum PCP verifier
(specializing BHW25 Definition 4 and Remark 1 to the fixed exact universal gate set `UnivGate`)
where each stage circuit `t ∈ {0, …, q}` is an explicit finite list of elementary `UnivGate`s. -/
structure GateAdaptiveVerifier (q : ℕ) where
  M : ℕ
  w : ℕ
  L : ℕ
  hML : M ≤ 2 ^ L
  stageGates : ∀ t : Fin (q + 1), List (UnivGate (L + 1 + w + t.val))

/-- Concrete gate-level description of a hardcoded-input non-adaptive quantum PCP verifier
(specializing BHW25 Definition 4a and Remark 1 to the fixed exact universal gate set `UnivGate`)
where `selectGates` and `verifyGates` are explicit finite lists of elementary `UnivGate`s. -/
structure GateNonAdaptiveVerifier where
  M : ℕ
  q' : ℕ
  w' : ℕ
  L' : ℕ
  hML : M ≤ 2 ^ L'
  selectGates : List (UnivGate (q' * L' + 1 + w'))
  verifyGates : List (UnivGate (q' * L' + 1 + w' + q'))

/-- Finite tape/stack alphabet for lossless flat serialization of gate-level adaptive and
non-adaptive quantum PCP verifier descriptions (`Turing.TM2ComputableInPolyTime`). -/
inductive CircuitSym : Type
  | tick
  | sep
  | stageSep
  | opH
  | opS
  | opSdg
  | opT
  | opTdg
  | opX
  | opZ
  | opCNOT
  | opToffoli
  deriving DecidableEq, Repr

instance : Fintype CircuitSym where
  elems := {.tick, .sep, .stageSep, .opH, .opS, .opSdg, .opT, .opTdg, .opX, .opZ, .opCNOT,
    .opToffoli}
  complete x := by cases x <;> simp

/-- Unary natural-number field `1^n,` in `CircuitSym`. -/
def encodeNatField (n : ℕ) : List CircuitSym :=
  List.replicate n .tick ++ [.sep]

/-- Flat gate-by-gate serialization of an elementary universal gate `UnivGate N`. -/
def encodeUnivGate {N : ℕ} (g : UnivGate N) : List CircuitSym :=
  match g with
  | .hadamard a => .opH :: encodeNatField a.val
  | .phaseS a => .opS :: encodeNatField a.val
  | .phaseSdg a => .opSdg :: encodeNatField a.val
  | .phaseT a => .opT :: encodeNatField a.val
  | .phaseTdg a => .opTdg :: encodeNatField a.val
  | .pauliX a => .opX :: encodeNatField a.val
  | .pauliZ a => .opZ :: encodeNatField a.val
  | .cnot c t _ => .opCNOT :: (encodeNatField c.val ++ encodeNatField t.val)
  | .toffoli c₁ c₂ t _ _ _ =>
      .opToffoli :: (encodeNatField c₁.val ++ encodeNatField c₂.val ++ encodeNatField t.val)

/-- Flat symbol-by-symbol encoding of a `GateAdaptiveVerifier q`. -/
def encodeGateAdaptive {q : ℕ} (D : GateAdaptiveVerifier q) : List CircuitSym :=
  encodeNatField D.M ++ encodeNatField D.w ++ encodeNatField D.L ++
    ((List.finRange (q + 1)).flatMap fun t =>
      ((D.stageGates t).flatMap encodeUnivGate) ++ [.stageSep])

/-- Flat symbol-by-symbol encoding of a `GateNonAdaptiveVerifier`. -/
def encodeGateNonAdaptive (D : GateNonAdaptiveVerifier) : List CircuitSym :=
  encodeNatField D.M ++ encodeNatField D.q' ++ encodeNatField D.w' ++ encodeNatField D.L' ++
    (D.selectGates.flatMap encodeUnivGate) ++ [.stageSep] ++
    (D.verifyGates.flatMap encodeUnivGate) ++ [.stageSep]

/-! ## Promise Problems and Indexed / `P`-Uniform Perfect-Completeness QPCP Classes -/

/-- A promise problem over an instance alphabet `X` with disjoint YES and NO sets. -/
structure PromiseProblem (X : Type*) where
  yes : Set X
  no : Set X
  disjoint : Disjoint yes no

/-- An indexed family of adaptive `q`-query verifiers decides `P` with perfect completeness
(`c = 1`) and soundness `s` using `M(x)`-qubit quantum witnesses. -/
def DecidesAdaptivePerfectCompleteness {X : Type*} (P : PromiseProblem X)
    (M q w L : X → ℕ) (s : X → ℝ)
    (V : ∀ x : X, AdaptiveQPCPVerifier (M x) (q x) (w x) (L x)) : Prop :=
  (∀ x : X, ValidDistinctQueries (V x)) ∧
  (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (M x)) (QubitBasis (M x)) ℂ,
    IsDensityMatrix ξ ∧ (V x).acceptProb ξ = 1) ∧
  (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (M x)) (QubitBasis (M x)) ℂ,
    IsDensityMatrix ξ → (V x).acceptProb ξ ≤ s x)

/-- An indexed family of non-adaptive `q'`-query verifiers decides `P` with perfect completeness
(`c = 1`, including exact witness restoration on `c = 1` witnesses) and soundness `s'` using
`M(x)`-qubit quantum witnesses. -/
def DecidesNonAdaptivePerfectCompleteness {X : Type*} (P : PromiseProblem X)
    (M q' w' L' : X → ℕ) (s' : X → ℝ)
    (V_NA : ∀ x : X, NonAdaptiveQPCPVerifier (M x) (q' x) (w' x) (L' x)) : Prop :=
  (∀ x : X, ValidDistinctQueriesNA (V_NA x)) ∧
  (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (M x)) (QubitBasis (M x)) ℂ,
    IsDensityMatrix ξ ∧
    (V_NA x).acceptProbNA ξ = 1 ∧
    (V_NA x).outputWitnessState ξ = ξ) ∧
  (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (M x)) (QubitBasis (M x)) ℂ,
    IsDensityMatrix ξ → (V_NA x).acceptProbNA ξ ≤ s' x)


/-! ## 4. Unitarity of Elementary Universal Gates (`UnivGate`) and Circuit Templates (`TemplateStep`) -/

lemma involMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) (hσ : ∀ x : α, σ (σ x) = x) :
    (Matrix.of fun x y : α => if x = σ y then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext x z
  rw [Matrix.mul_apply]
  have hterm : ∀ y : α,
      (Matrix.of fun a b : α => if a = σ b then (1 : ℂ) else 0)ᴴ x y *
        (Matrix.of fun a b : α => if a = σ b then (1 : ℂ) else 0) y z =
      if y = σ x then (if σ x = σ z then 1 else 0) else 0 := by
    intro y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hy : y = σ x
    · subst hy; simp
    · simp [hy]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (σ x)]
  simp only [Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  by_cases hxz : x = z
  · subst hxz; simp
  · have hne : σ x ≠ σ z := fun h => hxz (by rw [← hσ x, h, hσ z])
    simp [hxz, hne]

lemma diagUnit_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (hd : ∀ x : α, star (d x) * d x = 1) :
    (Matrix.of fun x y : α => if x = y then d y else 0) ∈ Matrix.unitaryGroup α ℂ := by
  have heq : (Matrix.of fun x y : α => if x = y then d y else 0) = Matrix.diagonal d := by
    ext x y
    by_cases h : x = y <;> simp [h]
  rw [heq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext x
  exact hd x

lemma hadamardWire_mem_unitaryGroup {N : ℕ} (a : Fin N) :
    (Matrix.of fun x y : QubitBasis N =>
      if ∀ i : Fin N, i ≠ a → x i = y i then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
      else 0) ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  set H : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    Matrix.of fun x y =>
      if ∀ i : Fin N, i ≠ a → x i = y i then
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if x a && y a then -1 else 1)
      else 0
  have hH_entry : ∀ u v : QubitBasis N,
      H u v =
        if ∀ i : Fin N, i ≠ a → u i = v i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if u a && v a then -1 else 1)
        else 0 := fun _ _ => rfl
  ext x z
  rw [Matrix.mul_apply]
  have hsub :
      (∑ y : QubitBasis N, Hᴴ x y * H y z) =
        Hᴴ x (updateWire x a false) * H (updateWire x a false) z +
        Hᴴ x (updateWire x a true) * H (updateWire x a true) z := by
    let pair : Finset (QubitBasis N) := {updateWire x a false, updateWire x a true}
    have hne_pair : updateWire x a false ≠ updateWire x a true := by
      intro h
      have ha := congrFun h a
      simp [updateWire] at ha
    rw [← Finset.sum_subset (Finset.subset_univ pair)]
    · exact Finset.sum_pair hne_pair
    · intro y _ hynot
      have hdiff : ¬ (∀ i : Fin N, i ≠ a → y i = x i) := by
        intro hall
        apply hynot
        cases hya : y a
        · have hy_eq : y = updateWire x a false := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [updateWire, hya]
            · simp [updateWire, hia, hall i hia]
          exact Finset.mem_insert_self _ _ |> fun h => hy_eq ▸ h
        · have hy_eq : y = updateWire x a true := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [updateWire, hya]
            · simp [updateWire, hia, hall i hia]
          have hmem : updateWire x a true ∈ pair := by simp [pair]
          exact hy_eq ▸ hmem
      have h0 : Hᴴ x y = 0 := by
        rw [Matrix.conjTranspose_apply, hH_entry,
          ite_eq_right_iff.mpr fun h => False.elim (hdiff h), star_zero]
      rw [h0, zero_mul]
  rw [hsub]
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  simp only [Matrix.conjTranspose_apply, hH_entry]
  by_cases hall_xz : ∀ i : Fin N, i ≠ a → x i = z i
  · have hf_x : ∀ i : Fin N, i ≠ a → updateWire x a false i = x i := fun i hi => by
      simp [updateWire, hi]
    have ht_x : ∀ i : Fin N, i ≠ a → updateWire x a true i = x i := fun i hi => by
      simp [updateWire, hi]
    have hf_z : ∀ i : Fin N, i ≠ a → updateWire x a false i = z i := fun i hi => by
      simp [updateWire, hi, hall_xz i hi]
    have ht_z : ∀ i : Fin N, i ≠ a → updateWire x a true i = z i := fun i hi => by
      simp [updateWire, hi, hall_xz i hi]
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hf_x),
        ite_eq_left_iff.mpr fun h => False.elim (h hf_z),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_x),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_z)]
    have huf : updateWire x a false a = false := by simp [updateWire]
    have hut : updateWire x a true a = true := by simp [updateWire]
    rw [huf, hut]
    by_cases hxa_eq : x a = z a
    · have hxz : x = z := by
        funext i
        by_cases hia : i = a
        · subst hia; exact hxa_eq
        · exact hall_xz i hia
      subst hxz
      rw [Matrix.one_apply_eq]
      cases hxa : x a
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte, mul_one,
          RCLike.star_def, Complex.conj_ofReal]
        linear_combination 2 * hsq2
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, star_neg, RCLike.star_def, Complex.conj_ofReal]
        linear_combination 2 * hsq2
    · have hxz : x ≠ z := fun h => hxa_eq (congrFun h a)
      rw [Matrix.one_apply_ne hxz]
      cases hxa : x a <;> cases hza : z a
      · exact False.elim (hxa_eq (hxa.trans hza.symm))
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, RCLike.star_def, Complex.conj_ofReal]
        ring
      · simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          mul_one, mul_neg, star_neg, RCLike.star_def, Complex.conj_ofReal]
        ring
      · exact False.elim (hxa_eq (hxa.trans hza.symm))
  · have hxz : x ≠ z := fun h => hall_xz fun i _ => congrFun h i
    rw [Matrix.one_apply_ne hxz]
    have hnf : ¬ (∀ i : Fin N, i ≠ a → updateWire x a false i = z i) := by
      intro hf; apply hall_xz; intro i hi; simpa [updateWire, hi] using hf i hi
    have hnt : ¬ (∀ i : Fin N, i ≠ a → updateWire x a true i = z i) := by
      intro ht; apply hall_xz; intro i hi; simpa [updateWire, hi] using ht i hi
    rw [ite_eq_right_iff.mpr fun h => False.elim (hnf h),
        ite_eq_right_iff.mpr fun h => False.elim (hnt h), mul_zero, mul_zero, add_zero]

lemma updateWire_invol_not {N : ℕ} (a : Fin N) (y : QubitBasis N) :
    updateWire (updateWire y a (!y a)) a (!(updateWire y a (!y a) a)) = y := by
  funext i
  by_cases h : i = a
  · subst h; simp [updateWire]
  · simp [updateWire, h]

lemma updateWire_invol_cnot {N : ℕ} {ctrl targ : Fin N} (hne : ctrl ≠ targ)
    (y : QubitBasis N) :
    let y' := updateWire y targ (xor (y ctrl) (y targ))
    updateWire y' targ (xor (y' ctrl) (y' targ)) = y := by
  intro y'
  funext i
  by_cases h : i = targ
  · subst h
    have hc : y' ctrl = y ctrl := by simp [y', updateWire, hne]
    have ht : y' i = xor (y ctrl) (y i) := by simp [y', updateWire]
    simp [updateWire, hc, ht]
  · simp [y', updateWire, h]

lemma updateWire_invol_toffoli {N : ℕ} {c₁ c₂ targ : Fin N}
    (h₁t : c₁ ≠ targ) (h₂t : c₂ ≠ targ) (y : QubitBasis N) :
    let y' := updateWire y targ (xor (y c₁ && y c₂) (y targ))
    updateWire y' targ (xor (y' c₁ && y' c₂) (y' targ)) = y := by
  intro y'
  funext i
  by_cases h : i = targ
  · subst h
    have hc₁ : y' c₁ = y c₁ := by simp [y', updateWire, h₁t]
    have hc₂ : y' c₂ = y c₂ := by simp [y', updateWire, h₂t]
    have ht : y' i = xor (y c₁ && y c₂) (y i) := by simp [y', updateWire]
    simp [updateWire, hc₁, hc₂, ht]
  · simp [y', updateWire, h]

theorem evalUnivGate_mem_unitaryGroup {N : ℕ} (g : UnivGate N) :
    evalUnivGate g ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  cases g with
  | hadamard a => exact hadamardWire_mem_unitaryGroup a
  | phaseS a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp [Complex.I_mul_I]
  | phaseSdg a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp [Complex.I_mul_I]
  | phaseT a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a
      · simp
      · simp only [ ↓reduceIte, star_mul', star_add, star_one, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I]
        have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hI : ((1 : ℂ) - Complex.I) * (1 + Complex.I) = 2 := by
          calc
            ((1 : ℂ) - Complex.I) * (1 + Complex.I) = 1 - Complex.I * Complex.I := by ring
            _ = 2 := by rw [Complex.I_mul_I]; norm_num
        calc
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I))
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (((1 : ℂ) - Complex.I) * (1 + Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hsq2, hI]
          _ = 1 := by norm_num
  | phaseTdg a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a
      · simp
      · simp only [↓reduceIte, star_mul', star_sub, star_one, Complex.star_def,
          Complex.conj_ofReal, Complex.conj_I, sub_neg_eq_add]
        have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        have hI : ((1 : ℂ) + Complex.I) * (1 - Complex.I) = 2 := by
          calc
            ((1 : ℂ) + Complex.I) * (1 - Complex.I) = 1 - Complex.I * Complex.I := by ring
            _ = 2 := by rw [Complex.I_mul_I]; norm_num
        calc
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I))
              = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
                  (((1 : ℂ) + Complex.I) * (1 - Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hsq2, hI]
          _ = 1 := by norm_num
  | pauliX a => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_not a)
  | pauliZ a =>
      refine diagUnit_mem_unitaryGroup _ fun x => ?_
      cases x a <;> simp
  | cnot ctrl targ hne => exact involMatrix_mem_unitaryGroup _ (updateWire_invol_cnot hne)
  | toffoli c₁ c₂ targ _ h₁t h₂t =>
      exact involMatrix_mem_unitaryGroup _ (updateWire_invol_toffoli h₁t h₂t)

theorem evalUnivCircuit_mem_unitaryGroup {N : ℕ} (C : List (UnivGate N)) :
    evalUnivCircuit C ∈ Matrix.unitaryGroup (QubitBasis N) ℂ := by
  unfold evalUnivCircuit
  suffices h : ∀ (acc : Matrix (QubitBasis N) (QubitBasis N) ℂ),
      acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ →
      C.foldl (fun a g => evalUnivGate g * a) acc ∈ Matrix.unitaryGroup (QubitBasis N) ℂ from
    h 1 (one_mem _)
  induction C with
  | nil => intro acc hacc; exact hacc
  | cons g rest ih =>
      intro acc hacc
      exact ih (evalUnivGate g * acc) (mul_mem (evalUnivGate_mem_unitaryGroup g) hacc)

/-- Canonical bit-flattening equivalence `QubitBasis (L + 1 + w + t) ≃ AdaptiveWorkspace L w × QubitBasis t`. -/
def decodeAdaptiveWiresEquiv (L w t : ℕ) :
    QubitBasis (L + 1 + w + t) ≃ (AdaptiveWorkspace L w × QubitBasis t) where
  toFun := decodeAdaptiveWires L w t
  invFun p k :=
    if h1 : k.val < L then p.1.1 ⟨k.val, h1⟩
    else if _ : k.val = L then p.1.2.1
    else if h3 : k.val < L + 1 + w then p.1.2.2 ⟨k.val - (L + 1), by omega⟩
    else p.2 ⟨k.val - (L + 1 + w), by omega⟩
  left_inv bits := by
    funext k
    dsimp [decodeAdaptiveWires]
    by_cases h1 : k.val < L
    · simp [h1]
    · by_cases h2 : k.val = L
      · have hk : (⟨L, by omega⟩ : Fin (L + 1 + w + t)) = k := Fin.ext (by dsimp; omega)
        simp [h2, hk]
      · by_cases h3 : k.val < L + 1 + w
        · have hk : (⟨L + 1 + (k.val - (L + 1)), by omega⟩ : Fin (L + 1 + w + t)) = k :=
            Fin.ext (by dsimp; omega)
          simp [h1, h2, h3, hk]
        · have hk : (⟨L + 1 + w + (k.val - (L + 1 + w)), by omega⟩ : Fin (L + 1 + w + t)) = k :=
            Fin.ext (by dsimp; omega)
          simp [h1, h2, h3, hk]
  right_inv := fun ⟨(idx, out, anc), pf⟩ => by
    dsimp [decodeAdaptiveWires]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · funext i; simp [i.isLt]
    · simp
    · funext j
      have h1 : ¬ (L + 1 + j.val < L) := by omega
      have h2 : ¬ (L + 1 + j.val = L) := by omega
      have h3 : L + 1 + j.val < L + 1 + w := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg anc (Fin.ext (by dsimp; omega))
    · funext r
      have h1 : ¬ (L + 1 + w + r.val < L) := by omega
      have h2 : ¬ (L + 1 + w + r.val = L) := by omega
      have h3 : ¬ (L + 1 + w + r.val < L + 1 + w) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      exact congrArg pf (Fin.ext (by dsimp; omega))

/-- Canonical bit-flattening equivalence `QubitBasis (q' * L' + 1 + w') ≃ NAWorkspace q' L' w'`. -/
def decodeNAWorkspaceWiresEquiv (q' L' w' : ℕ) :
    QubitBasis (q' * L' + 1 + w') ≃ NAWorkspace q' L' w' where
  toFun := decodeNAWorkspaceWires q' L' w'
  invFun ws k :=
    if h1 : k.val < q' * L' then
      have hL_pos : 0 < L' := by
        by_contra h0
        have hL0 : L' = 0 := by omega
        have hmul0 : q' * L' = 0 := by rw [hL0, Nat.mul_zero]
        omega
      ws.1 ⟨k.val / L', (Nat.div_lt_iff_lt_mul hL_pos).mpr h1⟩ ⟨k.val % L', Nat.mod_lt _ hL_pos⟩
    else if _ : k.val = q' * L' then ws.2.1
    else ws.2.2 ⟨k.val - (q' * L' + 1), by omega⟩
  left_inv bits := by
    funext k
    dsimp [decodeNAWorkspaceWires]
    by_cases h1 : k.val < q' * L'
    · have hdm : k.val / L' * L' + k.val % L' = k.val := Nat.div_add_mod' k.val L'
      have hk : (⟨k.val / L' * L' + k.val % L', by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
        Fin.ext (by dsimp; exact hdm)
      simp [h1, hk]
    · by_cases h2 : k.val = q' * L'
      · have hk : (⟨q' * L', by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
          Fin.ext (by dsimp; omega)
        simp [h2, hk]
      · have hk : (⟨q' * L' + 1 + (k.val - (q' * L' + 1)), by omega⟩ : Fin (q' * L' + 1 + w')) = k :=
          Fin.ext (by dsimp; omega)
        simp [h1, h2, hk]
  right_inv ws := by
    rcases ws with ⟨idx, out, anc⟩
    dsimp [decodeNAWorkspaceWires]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext a i
      have hlt : a.val * L' + i.val < q' * L' := by
        have ha : a.val + 1 ≤ q' := a.isLt
        have hmul : a.val * L' + L' ≤ q' * L' := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right L' ha
        omega
      have hL_pos : 0 < L' := Nat.zero_lt_of_lt i.isLt
      have hdiv : (a.val * L' + i.val) / L' = a.val := by
        rw [Nat.mul_comm a.val L', Nat.mul_add_div hL_pos, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hmod : (a.val * L' + i.val) % L' = i.val := by
        rw [Nat.mul_comm a.val L', Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      simp [hlt, hdiv, hmod]
    · simp
    · funext j
      have h1 : ¬ (q' * L' + 1 + j.val < q' * L') := by omega
      have h2 : ¬ (q' * L' + 1 + j.val = q' * L') := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg anc (Fin.ext (by dsimp; omega))

/-- Canonical bit-flattening equivalence `QubitBasis (q' * L' + 1 + w' + q') ≃ NAWorkspace q' L' w' × QubitBasis q'`. -/
def decodeNAVerifyWiresEquiv (q' L' w' : ℕ) :
    QubitBasis (q' * L' + 1 + w' + q') ≃ (NAWorkspace q' L' w' × QubitBasis q') where
  toFun := decodeNAVerifyWires q' L' w'
  invFun p k :=
    if h : k.val < q' * L' + 1 + w' then
      (decodeNAWorkspaceWiresEquiv q' L' w').symm p.1 ⟨k.val, h⟩
    else
      p.2 ⟨k.val - (q' * L' + 1 + w'), by omega⟩
  left_inv bits := by
    funext k
    by_cases h : k.val < q' * L' + 1 + w'
    · simp only [h, ↓reduceDIte]
      let sub : QubitBasis (q' * L' + 1 + w') := fun idx => bits ⟨idx.val, by omega⟩
      have heq : (decodeNAWorkspaceWiresEquiv q' L' w').symm
          (decodeNAWorkspaceWires q' L' w' sub) = sub :=
        (decodeNAWorkspaceWiresEquiv q' L' w').left_inv sub
      exact congrFun heq ⟨k.val, h⟩
    · simp only [h, ↓reduceDIte, decodeNAVerifyWires]
      exact congrArg bits (Fin.ext (by dsimp; omega))
  right_inv p := by
    rcases p with ⟨ws, pf⟩
    refine Prod.ext ?_ ?_
    · change decodeNAWorkspaceWires q' L' w' (fun idx : Fin (q' * L' + 1 + w') =>
        if h : idx.val < q' * L' + 1 + w' then
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨idx.val, h⟩
        else pf ⟨idx.val - (q' * L' + 1 + w'), by omega⟩) = ws
      have hfn : (fun idx : Fin (q' * L' + 1 + w') =>
          if h : idx.val < q' * L' + 1 + w' then
            (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨idx.val, h⟩
          else pf ⟨idx.val - (q' * L' + 1 + w'), by omega⟩) =
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws := by
        funext idx; simp [idx.isLt]
      rw [hfn]
      exact (decodeNAWorkspaceWiresEquiv q' L' w').right_inv ws
    · funext r
      change (if h : q' * L' + 1 + w' + r.val < q' * L' + 1 + w' then
          (decodeNAWorkspaceWiresEquiv q' L' w').symm ws ⟨q' * L' + 1 + w' + r.val, h⟩
        else pf ⟨q' * L' + 1 + w' + r.val - (q' * L' + 1 + w'), by omega⟩) = pf r
      have h : ¬ (q' * L' + 1 + w' + r.val < q' * L' + 1 + w') := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg pf (Fin.ext (by dsimp; omega))


/-! ## 5. Semantic Realizations `.toVerifier` for Concrete `UnivGate` Verifiers -/

/-- Semantic `AdaptiveQPCPVerifier` evaluated by a concrete gate-level `GateAdaptiveVerifier q`. -/
noncomputable def GateAdaptiveVerifier.toVerifier {q : ℕ}
    (D : GateAdaptiveVerifier q) : AdaptiveQPCPVerifier D.M q D.w D.L where
  hML := D.hML
  stage t :=
    let e := decodeAdaptiveWiresEquiv D.L D.w t.val
    Matrix.reindex e e (evalUnivCircuit (D.stageGates t))
  stage_unitary t := by
    let e := decodeAdaptiveWiresEquiv D.L D.w t.val
    have hU := evalUnivCircuit_mem_unitaryGroup (D.stageGates t)
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit (D.stageGates t))ᴴ * evalUnivCircuit (D.stageGates t) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeAdaptiveWiresEquiv D.L D.w t.val).symm.injective.eq_iff,
      (decodeAdaptiveWiresEquiv D.L D.w t.val).symm_apply_apply] using hentry

/-- Semantic `NonAdaptiveQPCPVerifier` evaluated by a concrete gate-level `GateNonAdaptiveVerifier`. -/
noncomputable def GateNonAdaptiveVerifier.toVerifier
    (D : GateNonAdaptiveVerifier) : NonAdaptiveQPCPVerifier D.M D.q' D.w' D.L' where
  hML := D.hML
  selectUnitary :=
    let e := decodeNAWorkspaceWiresEquiv D.q' D.L' D.w'
    Matrix.reindex e e (evalUnivCircuit D.selectGates)
  select_unitary := by
    let e := decodeNAWorkspaceWiresEquiv D.q' D.L' D.w'
    have hU := evalUnivCircuit_mem_unitaryGroup D.selectGates
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit D.selectGates)ᴴ * evalUnivCircuit D.selectGates = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeNAWorkspaceWiresEquiv D.q' D.L' D.w').symm.injective.eq_iff,
      (decodeNAWorkspaceWiresEquiv D.q' D.L' D.w').symm_apply_apply] using hentry
  verifyUnitary :=
    let e := decodeNAVerifyWiresEquiv D.q' D.L' D.w'
    Matrix.reindex e e (evalUnivCircuit D.verifyGates)
  verify_unitary := by
    let e := decodeNAVerifyWiresEquiv D.q' D.L' D.w'
    have hU := evalUnivCircuit_mem_unitaryGroup D.verifyGates
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext p₁ p₂
    rw [Matrix.mul_apply, ← Equiv.sum_comp e]
    have hU' : (evalUnivCircuit D.verifyGates)ᴴ * evalUnivCircuit D.verifyGates = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    have hentry := congr_fun (congr_fun hU' (e.symm p₁)) (e.symm p₂)
    simpa [e, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply,
      Matrix.mul_apply, Matrix.one_apply, (decodeNAVerifyWiresEquiv D.q' D.L' D.w').symm.injective.eq_iff,
      (decodeNAVerifyWiresEquiv D.q' D.L' D.w').symm_apply_apply] using hentry


/-- Total gate count across all `q + 1` stage circuits of `D : GateAdaptiveVerifier q`. -/
def totalStageGates {q : ℕ} (D : GateAdaptiveVerifier q) : ℕ :=
  ∑ t : Fin (q + 1), (D.stageGates t).length

/-- Number of witness-preserving rounds required to drive soundness below `s' > 0` from
single-round rejection gap `(1 - s) / (54 · 2^q)` (depends **only** on `q, s, s'`, independent of
input length `n`, witness size `M`, and workspace size `w`). -/
noncomputable def amplificationRounds (q : ℕ) (s s' : ℝ) : ℕ :=
  max 1 ⌈(54 * (2 : ℝ) ^ q / (1 - s)) * Real.log (1 / s')⌉₊

/-- **Instance-Uniform `UnivGate` Adaptive Perfect-Completeness Quantum PCP Class**:
adapts Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025), Definitions 4 & 5 and
Remark 1, pp. 12–13) to the exact `c = 1` setting over the fixed gate set
`UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}` with per-instance polynomial-time circuit
generation `x ↦ gen x` (`FinStackTM2ComputableInPolyTime` under `encodeGateAdaptive`, rather than a
single circuit `V_n` generated from `1^n` with a separate `n`-qubit input register), polynomial
upper bounds `pM pw pL pGates : Polynomial ℕ` in `x.length`, `ValidDistinctQueries` (matching
Definition 4's duplicate-free query convention), perfect completeness `c = 1`, and soundness
`s x`. -/
def UniformAdaptiveQPCP1 (q : ℕ) (s : List Bool → ℝ) (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw pL pGates : Polynomial ℕ) (gen : List Bool → GateAdaptiveVerifier q),
    Function.Injective (@encodeGateAdaptive q) ∧
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateAdaptive gen) ∧
    (∀ x : List Bool,
      (gen x).M ≤ pM.eval x.length ∧
      (gen x).w ≤ pw.eval x.length ∧
      (gen x).L ≤ pL.eval x.length ∧
      totalStageGates (gen x) ≤ pGates.eval x.length) ∧
    (∀ x : List Bool, ValidDistinctQueries (gen x).toVerifier) ∧
    (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (gen x).M) (QubitBasis (gen x).M) ℂ,
      IsDensityMatrix ξ ∧ (gen x).toVerifier.acceptProb ξ = 1) ∧
    (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (gen x).M) (QubitBasis (gen x).M) ℂ,
      IsDensityMatrix ξ → (gen x).toVerifier.acceptProb ξ ≤ s x)

/-- **Instance-Uniform `UnivGate` Non-Adaptive Perfect-Completeness Quantum PCP Class**:
adapts Buhrman, Helsen, and Weggemans (*Quantum* **9**, 1791 (2025), Definitions 4a & 5a and
Remark 1, pp. 12–13) to the exact `c = 1` setting over `UnivGate` with per-instance polynomial-time
circuit generation `x ↦ genNA x` (`FinStackTM2ComputableInPolyTime` under `encodeGateNonAdaptive`),
polynomial upper bounds `pM pw' pL' pGates' : Polynomial ℕ` in `x.length`, at most `q_max`
simultaneous duplicate-free queries (`ValidDistinctQueriesNA`), perfect completeness `c = 1` with
exact single-copy witness restoration `outputWitnessState ξ = ξ`, and soundness `s' x`. -/
def UniformNonAdaptiveQPCP1 (q_max : ℕ) (s' : List Bool → ℝ)
    (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw' pL' pGates' : Polynomial ℕ) (genNA : List Bool → GateNonAdaptiveVerifier),
    Function.Injective encodeGateNonAdaptive ∧
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateNonAdaptive genNA) ∧
    (∀ x : List Bool,
      (genNA x).q' ≤ q_max ∧
      (genNA x).M ≤ pM.eval x.length ∧
      (genNA x).w' ≤ pw'.eval x.length ∧
      (genNA x).L' ≤ pL'.eval x.length ∧
      (genNA x).selectGates.length + (genNA x).verifyGates.length ≤ pGates'.eval x.length) ∧
    (∀ x : List Bool, ValidDistinctQueriesNA (genNA x).toVerifier) ∧
    (∀ x ∈ P.yes, ∃ ξ : Matrix (QubitBasis (genNA x).M) (QubitBasis (genNA x).M) ℂ,
      IsDensityMatrix ξ ∧
      (genNA x).toVerifier.acceptProbNA ξ = 1 ∧
      (genNA x).toVerifier.outputWitnessState ξ = ξ) ∧
    (∀ x ∈ P.no, ∀ ξ : Matrix (QubitBasis (genNA x).M) (QubitBasis (genNA x).M) ℂ,
      IsDensityMatrix ξ → (genNA x).toVerifier.acceptProbNA ξ ≤ s' x)


end TruthMines.Results.PerfectCompletenessQPCP
end

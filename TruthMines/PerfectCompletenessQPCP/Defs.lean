module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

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

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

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

end TruthMines.PerfectCompletenessQPCP
end

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TruthMines.Core.Complexity.FiniteStackTM2.Certificates
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace

/-!
# Witness-Preserving Strong Error Reduction for General Imperfect-Completeness Quantum PCPs

In the proof-checking formulation of the Quantum PCP Conjecture (Aharonov, Arad, and Vidick, *ACM
SIGACT News* **44**(2), 47–79 (2013), `arXiv:1309.7495`), Harry Buhrman, Jonas Helsen, and Jordi
Weggemans (*Quantum PCPs: on Adaptivity, Multiple Provers and Reductions to Local Hamiltonians*,
*Quantum* **9**, 1791 (July 11, 2025), `https://doi.org/10.22331/q-2025-07-11-1791`,
`arXiv:2403.04841v3`; see also Jordi Weggemans, *Quantum versus classical resources in
computational complexity*, PhD Thesis, Universiteit van Amsterdam (2025), Chapters 6–7, pp. 137,
165) introduced polynomial-time uniform adaptive and non-adaptive quantum probabilistically
checkable proof verifiers (`Definitions 4, 4a, 5, 5a`, pp. 12–13) and distinguished two forms of
completeness/soundness amplification:

* **Weak error reduction (`Lemma 2`, p. 13):** running `R` parallel repetitions on an `R`-fold
  tensor-product witness `ξ^{⊗ R}`, which multiplies the quantum proof length from `M` qubits to
  `R · M` qubits;
* **Strong (witness-preserving) error reduction (`Claim 1`, p. 14, and `Appendix A`, pp. 48–50):**
  boosting completeness and soundness while reusing a *single* `M`-qubit quantum proof (`M' = M`,
  analogous to Marriott and Watrous, *Computational Complexity* **14**, 122–152 (2005), for `QMA`).

In `Claim 1` (`Appendix A`), Buhrman, Helsen, and Weggemans established strong error reduction only
for *already non-adaptive* verifiers with *near-perfect completeness* `c = 1 - 2^{-Ω(n)}` (via the
Gentle Measurement Lemma, reducing soundness `s = 1/2` to `s' = 2^{-O(ℓ)}` at query budget
`q' = ℓ q` for `ℓ ∈ O(1)`), and posed the general imperfect-completeness case (`0 ≤ s < c ≤ 1`) as
an open problem in **Section 1.4 (*"Strong error reduction"*, p. 9)**:

> *"It is easy to show that non-adaptive quantum PCPs with near-perfect completeness allow, just
> like `QMA` [37], for strong error reduction (Appendix A). However, we do not know whether this
> also holds in the general case. The idea of taking polynomials of the Hamiltonian to manipulate
> its spectrum seems not to be compatible with Kitaev's energy estimation protocol, as this in
> general introduces coefficients that can be negative and have large absolute values, which is
> incompatible with Kitaev's energy estimation protocol (Section 4.3) which requires each term to
> have to be PSD and have operator norm at most one."*

Moreover, their general adaptive-to-non-adaptive simulation (`Theorem 3`, pp. 30–31) relies on
`Lemma 2` weak error reduction—blowing up the quantum proof from `M` qubits to `R · M` qubits—and
on a *randomized quantum reduction* (`Theorem 1` / `Algorithm 1` Hadamard-test Hamiltonian learning
with failure probability `δ > 0`) outputting fixed thresholds `(2/3, 1/3)`. The companion package
`TruthMines.PerfectCompletenessQPCP` resolved only the strictly frustration-free `c = 1` case
(`Section 1.4`, *"Quantum PCPs with perfect completeness"*), explicitly leaving the general
`c < 1` strong-error-reduction problem open.

This module states the affirmative resolution of the Section 1.4 strong-error-reduction question
for all `1 ≤ q`, all `0 ≤ s < c ≤ 1`, and all target error tolerances `0 < ε_c < 1`, `0 < ε_s < 1`,
preserving the *exact* per-instance quantum proof length `M : List Bool → ℕ` (`(genNA x).M = M x`)
under deterministic polynomial-time `FinTM2` circuit compilation over the exact elementary
universal gate set `UnivGate = {H, S, S†, T, T†, X, Z, CNOT, Toffoli}` (following the per-instance
hardcoded-input formulation of Buhrman–Helsen–Weggemans `Remark 1`, p. 12):

1. **`Claim.uniform_nonadaptive_qpcp_strong_error_reduction`**: every promise problem in
   `UniformNonAdaptiveQPCP M q (fun _ => c) (fun _ => s)` lies in
   `UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s)` with unchanged witness-size
   function `M` and *linear-in-`q`* query budget
   `q_max ≤ q * (256 / ((c - s)^2 * ε_c) + 32768 * (1 + log(1 / ε_s)) / (c - s)^3)`,
   removing the near-perfect completeness restriction `c = 1 - 2^{-Ω(n)}` of `BHW25` `Claim 1`
   while retaining exponential soundness decay in the query-expansion factor `q_max / q`.
2. **`Claim.uniform_adaptive_qpcp_strong_error_reduction`**: every promise problem in
   `UniformAdaptiveQPCP M q (fun _ => c) (fun _ => s)` lies in
   `UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s)` with unchanged witness-size
   function `M` and non-adaptive query budget
   `q_max ≤ q * (256 * 4^q / ((c - s)^2 * ε_c) + 32768 * 8^q * (1 + log(1 / ε_s)) / (c - s)^3)`,
   simultaneously resolving strong error reduction for general adaptive quantum PCPs and
   eliminating both the `R · M` witness blowup and the randomized quantum reduction of `BHW25`
   `Theorem 3`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open scoped BigOperators Matrix Kronecker
open TruthMines.Core.Complexity.FiniteStackTM2
open TruthMines.Core.InformationTheory.Quantum

/-! ## Qubit Registers, Binary Index Encodings, and Subsystem Operator Embeddings -/

/-- Computational basis of an `n`-qubit quantum register. -/
abbrev QubitBasis (n : ℕ) : Type := Fin n → Bool

/-- All-zero computational basis state `|0⋯0⟩` on `n` qubits. -/
def zeroQubits (n : ℕ) : QubitBasis n := fun _ => false

/-- Little-endian natural-number decoding of an `L`-qubit computational basis string. -/
def bitVecToNat {L : ℕ} (b : QubitBasis L) : ℕ :=
  ∑ k : Fin L, if b k then 2 ^ k.val else 0

/-- Little-endian `L`-qubit encoding of a natural number `m`. -/
def natToBitVec (L m : ℕ) : QubitBasis L :=
  fun k => m.testBit k.val

/-- Single-wire update on an `N`-qubit computational basis configuration. -/
def updateWire {N : ℕ} (x : QubitBasis N) (a : Fin N) (v : Bool) : QubitBasis N :=
  fun i => if i = a then v else x i

/-- Canonical subsystem lifting of an operator `U` acting on workspace `W` and `t` active proof
qubits (`QubitBasis t`) to `W × QubitBasis M` along an injective tuple `wires : Fin t ↪ Fin M`,
acting identically on all `M - t` unqueried proof qubits. -/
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

/-! ## Elementary Universal Gate Set `UnivGate` and Flat `CircuitSym` Serialization -/

/-- Exact elementary universal quantum gate set `{H, S, S†, T, T†, X, Z, CNOT, Toffoli}` on `N`
wires. -/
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
def evalUnivGate {N : ℕ} (g : UnivGate N) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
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
def evalUnivCircuit {N : ℕ} (C : List (UnivGate N)) : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  C.foldl (fun acc g => evalUnivGate g * acc) 1

/-- Finite tape/stack alphabet for lossless flat serialization of gate-level adaptive and
non-adaptive quantum PCP verifiers (`FinStackTM2ComputableInPolyTime`). -/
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

/-! ## Adaptive Quantum PCP Verifiers (Buhrman–Helsen–Weggemans Definition 4 & Remark 1) -/

/-- Workspace basis of an adaptive verifier: `L` query-index qubits, `1` output qubit, and `w`
internal ancilla qubits. -/
abbrev AdaptiveWorkspace (L w : ℕ) : Type := QubitBasis L × Bool × QubitBasis w

/-- Initial all-zero workspace configuration `|0⟩^{⊗ (L + 1 + w)}`. -/
def initAdaptiveWorkspace (L w : ℕ) : AdaptiveWorkspace L w :=
  (zeroQubits L, false, zeroQubits w)

/-- Projective measurement element `Π_b = |b⟩⟨b| ⊗ I` on the `L`-qubit query-index subregister. -/
def adaptiveIdxProj (L w : ℕ) (b : QubitBasis L) :
    Matrix (AdaptiveWorkspace L w) (AdaptiveWorkspace L w) ℂ :=
  Matrix.diagonal fun s => if s.1 = b then 1 else 0

/-- Binary output PVM element `Π^{out}_{val}` (`true` = accept `|1⟩`, `false` = reject `|0⟩`). -/
def adaptiveOutProj (L w : ℕ) (val : Bool) :
    Matrix (AdaptiveWorkspace L w) (AdaptiveWorkspace L w) ℂ :=
  Matrix.diagonal fun s => if s.2.1 = val then 1 else 0

/-- Canonical wire packing of `AdaptiveWorkspace L w × QubitBasis t` onto `L + 1 + w + t` wires
(`0 .. L - 1` = query index, `L` = output bit, `L + 1 .. L + w` = internal ancilla,
`L + 1 + w .. L + w + t` = active proof qubits). -/
def encodeAdaptiveWires (L w t : ℕ)
    (p : AdaptiveWorkspace L w × QubitBasis t) : QubitBasis (L + 1 + w + t) :=
  fun k =>
    if h1 : k.val < L then
      p.1.1 ⟨k.val, h1⟩
    else if _ : k.val = L then
      p.1.2.1
    else if h3 : k.val < L + 1 + w then
      p.1.2.2 ⟨k.val - (L + 1), by omega⟩
    else
      p.2 ⟨k.val - (L + 1 + w), by omega⟩

/-- Concrete gate-level description of a hardcoded-input `q`-query adaptive quantum PCP verifier on
an `M`-qubit quantum proof (`Definition 4` and `Remark 1` of Buhrman–Helsen–Weggemans, *Quantum*
**9**, 1791 (2025), p. 12). At stage `t ∈ {0, …, q}`, `stageGates t` is a finite circuit over
`UnivGate` acting solely on `AdaptiveWorkspace L w` and the `t` previously queried proof qubits. -/
structure GateAdaptiveVerifier (q : ℕ) where
  M : ℕ
  w : ℕ
  L : ℕ
  hML : M ≤ 2 ^ L
  stageGates : ∀ t : Fin (q + 1), List (UnivGate (L + 1 + w + t.val))

/-- Total elementary gate count across all `q + 1` stages of `D : GateAdaptiveVerifier q`. -/
def totalStageGates {q : ℕ} (D : GateAdaptiveVerifier q) : ℕ :=
  ∑ t : Fin (q + 1), (D.stageGates t).length

/-- Lossless flat symbol-by-symbol encoding of `D : GateAdaptiveVerifier q` over `CircuitSym`. -/
def encodeGateAdaptive {q : ℕ} (D : GateAdaptiveVerifier q) : List CircuitSym :=
  encodeNatField D.M ++ encodeNatField D.w ++ encodeNatField D.L ++
    ((List.finRange (q + 1)).flatMap fun t =>
      ((D.stageGates t).flatMap encodeUnivGate) ++ [.stageSep])

/-- Unitary matrix on `AdaptiveWorkspace D.L D.w × QubitBasis t.val` evaluated by stage `t` of `D`. -/
def GateAdaptiveVerifier.stageUnitary {q : ℕ} (D : GateAdaptiveVerifier q) (t : Fin (q + 1)) :
    Matrix (AdaptiveWorkspace D.L D.w × QubitBasis t.val)
      (AdaptiveWorkspace D.L D.w × QubitBasis t.val) ℂ :=
  let U := evalUnivCircuit (D.stageGates t)
  Matrix.of fun p₁ p₂ =>
    U (encodeAdaptiveWires D.L D.w t.val p₁) (encodeAdaptiveWires D.L D.w t.val p₂)

/-- Unnormalized branch contraction along the first `t ≤ q` adaptive queries specified by an
injective prefix `wires : Fin t ↪ Fin D.M`, starting from `|0_W⟩ ⊗ I_{D.M}`. -/
def adaptivePrefixOp {q : ℕ} (D : GateAdaptiveVerifier q) :
    ∀ (t : ℕ) (_ : t ≤ q) (_ : Fin t ↪ Fin D.M),
      Matrix (AdaptiveWorkspace D.L D.w × QubitBasis D.M) (QubitBasis D.M) ℂ
  | 0, _, _ => workspaceInitEmbed (initAdaptiveWorkspace D.L D.w) D.M
  | t + 1, ht, wires =>
      let prev := prefixWires (Nat.le_succ t) wires
      let idxBits := natToBitVec D.L (wires ⟨t, Nat.lt_succ_self t⟩).val
      ((adaptiveIdxProj D.L D.w idxBits) ⊗ₖ (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        embedLocalOp prev (D.stageUnitary ⟨t, Nat.lt_succ_of_lt ht⟩) *
        adaptivePrefixOp D t (Nat.le_of_lt ht) prev

/-- Definition 4's in-range and duplicate-free query invariant: after any valid distinct query
prefix `wires : Fin t ↪ Fin D.M` (`t < q`), every raw `L`-bit index outcome `b` outside
`{0, …, D.M - 1}` or repeating a previously queried index in `wires` occurs with zero amplitude on
all proof states. -/
def GateAdaptiveVerifier.ValidDistinctQueries {q : ℕ} (D : GateAdaptiveVerifier q) : Prop :=
  q ≤ D.M ∧
  ∀ (t : ℕ) (ht : t < q) (wires : Fin t ↪ Fin D.M) (b : QubitBasis D.L),
    (D.M ≤ bitVecToNat b ∨ ∃ s : Fin t, (wires s).val = bitVecToNat b) →
      ((adaptiveIdxProj D.L D.w b) ⊗ₖ (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
        embedLocalOp wires (D.stageUnitary ⟨t, Nat.lt_succ_of_lt ht⟩) *
        adaptivePrefixOp D t (Nat.le_of_lt ht) wires = 0

/-- Full branch operator of adaptive verifier `D` along distinct query path `wires : Fin q ↪ Fin D.M`
ending in output `accept : Bool` (`BHW25` Lemma 3, Eq. (2)). -/
def adaptiveOutcomeOp {q : ℕ} (D : GateAdaptiveVerifier q)
    (wires : Fin q ↪ Fin D.M) (accept : Bool) :
    Matrix (AdaptiveWorkspace D.L D.w × QubitBasis D.M) (QubitBasis D.M) ℂ :=
  ((adaptiveOutProj D.L D.w accept) ⊗ₖ (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
    embedLocalOp wires (D.stageUnitary ⟨q, Nat.lt_succ_self q⟩) *
    adaptivePrefixOp D q (le_refl q) wires

/-- Total acceptance probability of adaptive verifier `D` on `D.M`-qubit quantum witness state `ξ`. -/
def GateAdaptiveVerifier.acceptProb {q : ℕ} (D : GateAdaptiveVerifier q)
    (ξ : DensityMatrix (QubitBasis D.M)) : ℝ :=
  ∑ wires : Fin q ↪ Fin D.M,
    let A := adaptiveOutcomeOp D wires true
    (Aᴴ * A * ξ.mat).trace.re

/-! ## Non-Adaptive Quantum PCP Verifiers (Buhrman–Helsen–Weggemans Definition 4a & Remark 1) -/

/-- Workspace basis of a `q'`-query non-adaptive verifier: `q'` index registers of `L'` qubits
each, `1` output qubit, and `w'` internal ancilla qubits. -/
abbrev NAWorkspace (q' L' w' : ℕ) : Type := (Fin q' → QubitBasis L') × Bool × QubitBasis w'

/-- Initial all-zero workspace configuration of a non-adaptive verifier. -/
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

/-- Canonical wire packing of `NAWorkspace q' L' w'` onto `q' * L' + 1 + w'` wires. -/
def encodeNAWorkspaceWires (q' L' w' : ℕ) (ws : NAWorkspace q' L' w') :
    QubitBasis (q' * L' + 1 + w') :=
  fun k =>
    if h1 : k.val < q' * L' then
      have hL : 0 < L' := by
        by_contra h0
        have hL0 : L' = 0 := Nat.eq_zero_of_not_pos h0
        subst hL0
        omega
      ws.1 ⟨k.val / L', (Nat.div_lt_iff_lt_mul hL).mpr h1⟩ ⟨k.val % L', Nat.mod_lt _ hL⟩
    else if _ : k.val = q' * L' then
      ws.2.1
    else
      ws.2.2 ⟨k.val - (q' * L' + 1), by omega⟩

/-- Canonical wire packing of `NAWorkspace q' L' w' × QubitBasis q'` onto
`q' * L' + 1 + w' + q'` wires. -/
def encodeNAVerifyWires (q' L' w' : ℕ) (p : NAWorkspace q' L' w' × QubitBasis q') :
    QubitBasis (q' * L' + 1 + w' + q') :=
  fun k =>
    if h1 : k.val < q' * L' + 1 + w' then
      encodeNAWorkspaceWires q' L' w' p.1 ⟨k.val, h1⟩
    else
      p.2 ⟨k.val - (q' * L' + 1 + w'), by omega⟩

/-- Concrete gate-level description of a hardcoded-input `q'`-query non-adaptive quantum PCP
verifier on an `M`-qubit quantum proof (`Definition 4a` and `Remark 1` of Buhrman–Helsen–Weggemans,
*Quantum* **9**, 1791 (2025), p. 12):
1. `selectGates` (`W₁`) acts solely on `NAWorkspace q' L' w'` without touching the quantum proof;
2. a single simultaneous PVM measures all `q'` query-index registers;
3. `verifyGates` (`W₂`) acts solely on `NAWorkspace q' L' w'` and the `q'` selected proof qubits,
   followed by measuring the single output qubit. -/
structure GateNonAdaptiveVerifier where
  M : ℕ
  q' : ℕ
  w' : ℕ
  L' : ℕ
  hML : M ≤ 2 ^ L'
  selectGates : List (UnivGate (q' * L' + 1 + w'))
  verifyGates : List (UnivGate (q' * L' + 1 + w' + q'))

/-- Lossless flat symbol-by-symbol encoding of `D : GateNonAdaptiveVerifier` over `CircuitSym`. -/
def encodeGateNonAdaptive (D : GateNonAdaptiveVerifier) : List CircuitSym :=
  encodeNatField D.M ++ encodeNatField D.q' ++ encodeNatField D.w' ++ encodeNatField D.L' ++
    (D.selectGates.flatMap encodeUnivGate) ++ [.stageSep] ++
    (D.verifyGates.flatMap encodeUnivGate) ++ [.stageSep]

/-- Proof-independent query-selection unitary matrix `W₁` on `NAWorkspace D.q' D.L' D.w'`. -/
def GateNonAdaptiveVerifier.selectUnitary (D : GateNonAdaptiveVerifier) :
    Matrix (NAWorkspace D.q' D.L' D.w') (NAWorkspace D.q' D.L' D.w') ℂ :=
  let U := evalUnivCircuit D.selectGates
  Matrix.of fun ws₁ ws₂ =>
    U (encodeNAWorkspaceWires D.q' D.L' D.w' ws₁) (encodeNAWorkspaceWires D.q' D.L' D.w' ws₂)

/-- Local verification unitary matrix `W₂` on `NAWorkspace D.q' D.L' D.w' × QubitBasis D.q'`. -/
def GateNonAdaptiveVerifier.verifyUnitary (D : GateNonAdaptiveVerifier) :
    Matrix (NAWorkspace D.q' D.L' D.w' × QubitBasis D.q')
      (NAWorkspace D.q' D.L' D.w' × QubitBasis D.q') ℂ :=
  let U := evalUnivCircuit D.verifyGates
  Matrix.of fun p₁ p₂ =>
    U (encodeNAVerifyWires D.q' D.L' D.w' p₁) (encodeNAVerifyWires D.q' D.L' D.w' p₂)

/-- Definition 4a's in-range and duplicate-free query invariant: every raw `q'`-tuple of `L'`-bit
strings with nonzero amplitude after `selectUnitary |0_{W'}⟩` decodes to `q'` pairwise-distinct
indices in `{0, …, D.M - 1}`. -/
def GateNonAdaptiveVerifier.ValidDistinctQueriesNA (D : GateNonAdaptiveVerifier) : Prop :=
  D.q' ≤ D.M ∧
  ∀ (raw : Fin D.q' → QubitBasis D.L'),
    ((∃ a : Fin D.q', D.M ≤ bitVecToNat (raw a)) ∨
      ¬ Function.Injective (fun a : Fin D.q' => bitVecToNat (raw a))) →
      ∀ s : NAWorkspace D.q' D.L' D.w',
        (naRawTupleProj D.q' D.L' D.w' raw * D.selectUnitary) s
          (initNAWorkspace D.q' D.L' D.w') = 0

/-- Full branch operator of non-adaptive verifier `D` on injective query tuple `J : Fin D.q' ↪ Fin D.M`
ending in output `accept : Bool`. -/
def naOutcomeOp (D : GateNonAdaptiveVerifier) (J : Fin D.q' ↪ Fin D.M) (accept : Bool) :
    Matrix (NAWorkspace D.q' D.L' D.w' × QubitBasis D.M) (QubitBasis D.M) ℂ :=
  ((naOutProj D.q' D.L' D.w' accept) ⊗ₖ (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
    embedLocalOp J D.verifyUnitary *
    (((naTupleProj D.q' D.L' D.w' J * D.selectUnitary) ⊗ₖ
      (1 : Matrix (QubitBasis D.M) (QubitBasis D.M) ℂ)) *
      workspaceInitEmbed (initNAWorkspace D.q' D.L' D.w') D.M)

/-- Total acceptance probability of non-adaptive verifier `D` on `D.M`-qubit quantum witness `ξ`. -/
def GateNonAdaptiveVerifier.acceptProbNA (D : GateNonAdaptiveVerifier)
    (ξ : DensityMatrix (QubitBasis D.M)) : ℝ :=
  ∑ J : Fin D.q' ↪ Fin D.M,
    let A := naOutcomeOp D J true
    (Aᴴ * A * ξ.mat).trace.re

/-! ## Promise Problems, Witness-Indexed Uniform `QPCP` Classes, and Main Claims -/

/-- A promise problem over an instance alphabet `X` with disjoint YES and NO sets. -/
structure PromiseProblem (X : Type*) where
  yes : Set X
  no : Set X
  disjoint : Disjoint yes no

/-- **Witness-Length-Indexed `P`-Uniform Adaptive Quantum PCP Class**
(`QPCP[1, q, c, s]` with per-instance proof length `M x`, Buhrman–Helsen–Weggemans Definitions 4 &
5 and Remark 1, pp. 12–13): a deterministic polynomial-time `FinTM2` maps each classical input
`x : List Bool` to a `q`-query `UnivGate` adaptive verifier `gen x` on `M x` quantum proof qubits
with polynomial register and gate bounds in `x.length`, duplicate-free queries, completeness `c x`,
and soundness `s x` against all `M x`-qubit mixed quantum states. -/
def UniformAdaptiveQPCP (M : List Bool → ℕ) (q : ℕ) (c s : List Bool → ℝ)
    (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw pL pGates : Polynomial ℕ) (gen : List Bool → GateAdaptiveVerifier q),
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateAdaptive gen) ∧
    (∀ x : List Bool,
      (gen x).M = M x ∧
      M x ≤ pM.eval x.length ∧
      (gen x).w ≤ pw.eval x.length ∧
      (gen x).L ≤ pL.eval x.length ∧
      totalStageGates (gen x) ≤ pGates.eval x.length) ∧
    (∀ x : List Bool, (gen x).ValidDistinctQueries) ∧
    (∀ x ∈ P.yes, ∃ ξ : DensityMatrix (QubitBasis (gen x).M),
      c x ≤ (gen x).acceptProb ξ) ∧
    (∀ x ∈ P.no, ∀ ξ : DensityMatrix (QubitBasis (gen x).M),
      (gen x).acceptProb ξ ≤ s x)

/-- **Witness-Length-Indexed `P`-Uniform Non-Adaptive Quantum PCP Class**
(`QPCP_NA[1, q_max, c', s']` with per-instance proof length `M x`, Buhrman–Helsen–Weggemans
Definitions 4a & 5a and Remark 1, pp. 12–13): a deterministic polynomial-time `FinTM2` maps each
classical input `x : List Bool` to a non-adaptive `UnivGate` verifier `genNA x` on `M x` quantum
proof qubits making at most `q_max` simultaneous duplicate-free queries, with polynomial register
and gate bounds in `x.length`, completeness `c' x`, and soundness `s' x` against all `M x`-qubit
mixed quantum states. -/
def UniformNonAdaptiveQPCP (M : List Bool → ℕ) (q_max : ℕ) (c' s' : List Bool → ℝ)
    (P : PromiseProblem (List Bool)) : Prop :=
  ∃ (pM pw' pL' pGates' : Polynomial ℕ) (genNA : List Bool → GateNonAdaptiveVerifier),
    Nonempty (FinStackTM2ComputableInPolyTime (id : List Bool → List Bool)
      encodeGateNonAdaptive genNA) ∧
    (∀ x : List Bool,
      (genNA x).M = M x ∧
      (genNA x).q' ≤ q_max ∧
      M x ≤ pM.eval x.length ∧
      (genNA x).w' ≤ pw'.eval x.length ∧
      (genNA x).L' ≤ pL'.eval x.length ∧
      (genNA x).selectGates.length + (genNA x).verifyGates.length ≤ pGates'.eval x.length) ∧
    (∀ x : List Bool, (genNA x).ValidDistinctQueriesNA) ∧
    (∀ x ∈ P.yes, ∃ ξ : DensityMatrix (QubitBasis (genNA x).M),
      c' x ≤ (genNA x).acceptProbNA ξ) ∧
    (∀ x ∈ P.no, ∀ ξ : DensityMatrix (QubitBasis (genNA x).M),
      (genNA x).acceptProbNA ξ ≤ s' x)

/-- **Witness-Preserving Strong Error Reduction for General Non-Adaptive Quantum PCPs**
(resolving Buhrman, Helsen, and Weggemans, *Quantum* **9**, 1791 (2025), `arXiv:2403.04841v3`,
Section 1.4, *"Strong error reduction"*, p. 9, for `QPCP_NA` and removing the near-perfect
completeness restriction `c = 1 - 2^{-Ω(n)}` of `Claim 1`, p. 14): for every query bound `1 ≤ q`,
every completeness/soundness pair `0 ≤ s < c ≤ 1`, every target completeness error `0 < ε_c < 1`
and target soundness error `0 < ε_s < 1`, every per-instance witness-length function
`M : List Bool → ℕ`, and every bitstring promise problem `P`, membership in
`UniformNonAdaptiveQPCP M q (fun _ => c) (fun _ => s) P` implies membership in
`UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s) P` with *unchanged* per-instance
witness length `M` and *linear-in-`q`* simultaneous query budget `q_max` exhibiting exponential
soundness decay in `q_max / q`. -/
def Claim.uniform_nonadaptive_qpcp_strong_error_reduction : Prop :=
  ∀ (q : ℕ) (c s ε_c ε_s : ℝ) (M : List Bool → ℕ) (P : PromiseProblem (List Bool)),
    1 ≤ q →
    0 ≤ s →
    s < c →
    c ≤ 1 →
    0 < ε_c →
    ε_c < 1 →
    0 < ε_s →
    ε_s < 1 →
    UniformNonAdaptiveQPCP M q (fun _ => c) (fun _ => s) P →
    ∃ q_max : ℕ,
      (q_max : ℝ) ≤
        (q : ℝ) *
          (256 / ((c - s) ^ 2 * ε_c) +
            32768 * (1 + Real.log (1 / ε_s)) / (c - s) ^ 3) ∧
      UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s) P

/-- **Witness-Preserving Strong Error Reduction and Single-Witness Non-Adaptive Simulation for
General Adaptive Quantum PCPs** (resolving Buhrman, Helsen, and Weggemans, *Quantum* **9**, 1791
(2025), `arXiv:2403.04841v3`, Section 1.4, *"Strong error reduction"*, p. 9, in the general
adaptive setting and strengthening `Theorem 3`, pp. 30–31, by preserving the exact per-instance
quantum proof length `M` without `R`-fold witness blowup, replacing `Algorithm 1`'s randomized
quantum reduction by deterministic polynomial-time `FinTM2` compilation, and boosting `(c, s)` to
arbitrary `(1 - ε_c, ε_s)`): for every query count `1 ≤ q`, every completeness/soundness pair
`0 ≤ s < c ≤ 1`, every target completeness error `0 < ε_c < 1` and target soundness error
`0 < ε_s < 1`, every per-instance witness-length function `M : List Bool → ℕ`, and every bitstring
promise problem `P`, membership in `UniformAdaptiveQPCP M q (fun _ => c) (fun _ => s) P` implies
membership in `UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s) P` with *unchanged*
per-instance witness length `M`. -/
def Claim.uniform_adaptive_qpcp_strong_error_reduction : Prop :=
  ∀ (q : ℕ) (c s ε_c ε_s : ℝ) (M : List Bool → ℕ) (P : PromiseProblem (List Bool)),
    1 ≤ q →
    0 ≤ s →
    s < c →
    c ≤ 1 →
    0 < ε_c →
    ε_c < 1 →
    0 < ε_s →
    ε_s < 1 →
    UniformAdaptiveQPCP M q (fun _ => c) (fun _ => s) P →
    ∃ q_max : ℕ,
      (q_max : ℝ) ≤
        (q : ℝ) *
          (256 * (4 : ℝ) ^ q / ((c - s) ^ 2 * ε_c) +
            32768 * (8 : ℝ) ^ q * (1 + Real.log (1 / ε_s)) / (c - s) ^ 3) ∧
      UniformNonAdaptiveQPCP M q_max (fun _ => 1 - ε_c) (fun _ => ε_s) P

end TruthMines.Results.StrongErrorReductionQPCP
end

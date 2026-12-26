/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import TruthMines.Core.InformationTheory.Quantum.TraceDistance
public import TruthMines.Core.LinearAlgebra.PauliOperators

/-!
# Unbounded-Ancilla Magic Convex Saturation, Sharp `(T H T)|+⟩` Thresholds, and Two-Way Reverse-Magic Separation

Formal specification for `TruthMines.Results.UnboundedAncillaMagicHamiltonians`.

In quantum circuit synthesis, magic-hierarchy lower bounds, and variational low-energy optimization
of Hermitian Hamiltonians with discarded ancillas:

* Selinger (*Phys. Rev. A* **87**, 042302, 2013, `arXiv:1210.0974`, Theorem 5.1) proved that the
  two-`T`-gate single-qubit operator `T H T` cannot be implemented *exactly* in `T`-depth `1` even
  with initialized and discarded ancillas, leaving open both the general ancilla-saturation law for
  variational Hamiltonian / projector optimization across arbitrary diagonal phase layers and the
  exact maximum state fidelity achievable with `|ψ₂⟩ = (T H T)|+⟩` under arbitrary discarded
  ancillas.
* Parham (*STOC 2026*, pp. 734–743, `arXiv:2504.19966v3`, Theorem 1.2 and Open Problems 4 and 6)
  introduced the magic hierarchy alternating unbounded-size global Clifford circuits with
  constant-depth non-Clifford circuits (`A₁CQ` vs. reverse magic `A₁QC`), proved ancilla-free
  non-containment `A₁CQ ⊈ A₁QC` and `A₁QC ⊈ A₁CQ`, and posed the problem of establishing circuit
  and state-preparation separations robust against ancillas and non-exact approximation.
* Wei, Han, Li, and Liu (`arXiv:2609.40220`, September 2026) established forward-magic `NLTM` via
  cup-product gauged sheaf codes whose ground states belong to the diagonal `1`-sandwich
  (`Clifford–IQP–Hypergraph`) class, while Al-Ghattas, Gamarnik, and Kiani (`arXiv:2610.02166v2`,
  November 2026, §4.4) analyzed single-qubit product-input global-Clifford reverse-magic circuits
  `C_top (⨂_i τ_i) C_top†` only with clean (non-discarded) ancillas or bounded width, leaving the
  regime of unbounded *discarded* ancillas (`A ∈ ℕ` traced out via `Tr_A`) open.

Let `W_{1, A}^{diag}(N)` (`OneSandwichDiagStates N A`) denote the class of `N`-qubit states
`Tr_A((C₁ Φ) |S₀⟩⟨S₀| (C₁ Φ)†)` prepared from an arbitrary `(N + A)`-qubit stabilizer state `|S₀⟩`
by an arbitrary `2^{N + A}`-phase diagonal unitary `Φ = diag(e^{i θ(x)})` (encompassing all
commuting-Pauli phase-polynomial, `IQP`, and arbitrary-degree `CCZ` / `C^k Z` hypergraph unitaries)
and an arbitrary `(N + A)`-qubit global Clifford unitary `C₁`, followed by partial trace over `A`
discarded ancilla qubits. Let `M_{inj, 1, A}(N)` (`SingleQubitMagicInjectedStates N A`) denote the
single-qubit product-input reverse-magic class of `N`-qubit states
`Tr_A(C_top (⨂_{i=0}^{N+A-1} τ_i) C_top†)` prepared by applying an arbitrary `(N + A)`-qubit global
Clifford unitary `C_top` to an arbitrary `(N + A)`-fold tensor product of single-qubit mixed or
pure quantum states `τ_i`, followed by partial trace over `A` discarded ancilla qubits.

This package specifies two unconditionally proved theorems:

1. `Claim.subspaceAncillaSaturationAndSharpThreshold`:
   * **Exact Convex-Hull Ancilla-Saturation (`A ∈ ℕ → A₀ ≤ m₀`)**: for every `m₀ ≥ 1`, every
     discarded-ancilla count `A ∈ ℕ`, and every `ρ ∈ W_{1, A}^{diag}(m₀)`, there exists an ancilla
     count `A₀ ≤ m₀` such that `ρ` decomposes as an exact finite convex combination of states in
     `W_{1, A₀}^{diag}(m₀)`.
   * **Universal Hermitian Hamiltonian & Observable Extremal Saturation**: for every `m₀ ≥ 1` and
     every `m₀`-qubit Hermitian Hamiltonian or observable `H`, adding arbitrarily or infinitely
     many discarded ancillas `A ∈ ℕ` neither lowers the minimum achievable energy `Tr(ρ H)` nor
     raises the maximum achievable overlap `Tr(ρ H)` beyond `A₀ ≤ m₀` (both pointwise by explicit
     witness states at `A₀ ≤ m₀` and as exact `sInf` and `sSup` equalities).
   * **Sharp Closed-Form Single-Qubit Thresholds on `|ψ₂⟩ = (T H T)|+⟩`**: ancilla-free (`A = 0`)
     states in `W_{1, 0}^{diag}(1)` satisfy `⟨ψ₂|ρ|ψ₂⟩ ≤ (2 + √3) / 4` with exact attainment at
     `A = 0`, whereas across all unbounded discarded ancillas `A ∈ ℕ`, states in
     `W_{1, A}^{diag}(1)` satisfy `⟨ψ₂|ρ|ψ₂⟩ ≤ (8 + 5√2) / 16` with exact attainment already at
     `A = 1` (quantifying the exact ancilla-assisted jump `(2 + √3) / 4 < (8 + 5√2) / 16 < 1`).
2. `Claim.unboundedAncillaMagicInjectionAndTwoWaySeparation`:
   * **Unbounded-Discarded-Ancilla Single-Qubit Product-Input Reverse-Magic Ceiling**: for
     `|φ_CCZ⟩ = CCZ|+++⟩ ∈ W_{1, 0}^{diag}(3)`, every discarded-ancilla count `A ∈ ℕ` and every
     `ρ ∈ M_{inj, 1, A}(3)` satisfy `⟨φ_CCZ|ρ|φ_CCZ⟩ ≤ 1 - (3^{3/4} - 2)² / (48 √3) < 1`.
   * **Uniform Two-Way Trace-Distance Non-Containment Under Unbounded Discarded Ancillas**: for
     every `N ≥ 3`, there exist ancilla-free pure states `σ_diag ∈ W_{1, 0}^{diag}(N)` and
     `σ_inj ∈ M_{inj, 1, 0}(N)` separated in trace distance by at least `(3^{3/4} - 2)² / (48 √3)`
     from `⋃_{A ∈ ℕ} M_{inj, 1, A}(N)` and by at least `(8 - 5√2) / 16` from
     `⋃_{A ∈ ℕ} W_{1, A}^{diag}(N)`, establishing mutual non-containment even in trace-distance
     closure (`W_{1, 0}^{diag}(N) ⊈ cl(M_{inj, 1, ∞}(N))` and
     `M_{inj, 1, 0}(N) ⊈ cl(W_{1, ∞}^{diag}(N))`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.UnboundedAncillaMagicHamiltonians

open Matrix
open scoped BigOperators ComplexOrder
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Multi-Qubit Registers, Ancilla Partial Trace, Clifford Group, and Magic State Classes -/

/-- Computational basis of an `N`-qubit register (`false = |0⟩`, `true = |1⟩`). -/
abbrev QubitBasis (N : ℕ) : Type := Fin N → Bool

/-- Canonical conversion of a computational-basis bit (`false = |0⟩`, `true = |1⟩`) to `Fin 2`. -/
def bitToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- All-zero computational basis configuration `|0^M⟩`. -/
def allZeroBasis (M : ℕ) : QubitBasis M := fun _ => false

/-- Rank-1 projector `|ψ⟩⟨ψ|` associated with a vector `ψ : ι → ℂ`. -/
def pureProjMat {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- Canonical bijection splitting an `(N + A)`-qubit basis into `N` system qubits and `A` ancilla
qubits. -/
def splitBasis (N A : ℕ) : QubitBasis N × QubitBasis A ≃ QubitBasis (N + A) where
  toFun p i :=
    if h : i.1 < N then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - N, by omega⟩
  invFun f :=
    (fun i => f ⟨i.1, by omega⟩, fun j => f ⟨N + j.1, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.2]
    · have h : ¬ (N + i.1 < N) := by omega
      simp [h]
  right_inv f := by
    ext i
    by_cases h : i.1 < N
    · simp [h]
    · have hEq : N + (i.1 - N) = i.1 := by omega
      simp [h, hEq]

/-- Partial trace over the `A`-qubit ancilla register of an `(N + A)`-qubit operator, expressed via
`TruthMines.Core.InformationTheory.Quantum.partialTraceRight`. -/
def partialTraceAncillaMat (N A : ℕ)
    (M : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ) :
    Matrix (QubitBasis N) (QubitBasis N) ℂ :=
  partialTraceRight (M.submatrix (splitBasis N A) (splitBasis N A))

/-- `M`-qubit Hermitian Pauli string `⨂_{i=0}^{M-1} σ_{p(i)}` built from
`TruthMines.Core.pauliMatrix` (`0 = I`, `1 = X`, `2 = Y`, `3 = Z`). -/
def pauliString {M : ℕ} (p : Fin M → Fin 4) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    ∏ i : Fin M, pauliMatrix (p i) (bitToFin2 (x i)) (bitToFin2 (y i))

/-- An `M`-qubit unitary `U` belongs to the `M`-qubit Clifford group if conjugation by `U` maps
every `M`-qubit Hermitian Pauli string to a signed `M`-qubit Hermitian Pauli string `± Q`. -/
def IsCliffordUnitary (M : ℕ) (U : Matrix (QubitBasis M) (QubitBasis M) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (QubitBasis M) ℂ ∧
    ∀ p : Fin M → Fin 4, ∃ (s : Bool) (q : Fin M → Fin 4),
      U * pauliString p * Uᴴ = (if s then (-1 : ℂ) else 1) • pauliString q

/-- Pure `M`-qubit stabilizer state vector `|S₀⟩ = C |0^M⟩` for some `C ∈ Clif(M)`. -/
def IsStabilizerVec (M : ℕ) (ψ : QubitBasis M → ℂ) : Prop :=
  ∃ C : Matrix (QubitBasis M) (QubitBasis M) ℂ,
    IsCliffordUnitary M C ∧ ψ = fun x => C x (allZeroBasis M)

/-- Arbitrary `2^M`-phase diagonal unitary `Φ = diag(e^{i θ(x)})_{x ∈ {0, 1}^M}`, encompassing all
commuting-Pauli phase-polynomial, `IQP`, and arbitrary-degree `CCZ` / `C^k Z` hypergraph unitaries.
-/
def IsDiagonalUnitary (M : ℕ) (Φ : Matrix (QubitBasis M) (QubitBasis M) ℂ) : Prop :=
  ∃ θ : QubitBasis M → ℝ,
    Φ = Matrix.diagonal fun x => Complex.exp ((θ x : ℂ) * Complex.I)

/-- `1`-sandwich (`Clifford–IQP–Hypergraph`) `N`-qubit states `W_{1, A}^{diag}(N)` prepared using
`A` discarded ancilla qubits: `Tr_A((C₁ Φ) |S₀⟩⟨S₀| (C₁ Φ)†)`. -/
def OneSandwichDiagStates (N A : ℕ) : Set (DensityMatrix (QubitBasis N)) :=
  { ρ | ∃ (S₀ : QubitBasis (N + A) → ℂ)
        (Φ C₁ : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ),
      IsStabilizerVec (N + A) S₀ ∧
      IsDiagonalUnitary (N + A) Φ ∧
      IsCliffordUnitary (N + A) C₁ ∧
      ρ.mat = partialTraceAncillaMat N A ((C₁ * Φ) * pureProjMat S₀ * (C₁ * Φ)ᴴ) }

/-- Tensor product `⨂_{i=0}^{M-1} τ_i` of `M` single-qubit density matrices. -/
def tensorProductSingleQubitMat {M : ℕ} (τ : Fin M → DensityMatrix (Fin 2)) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    ∏ i : Fin M, (τ i).mat (bitToFin2 (x i)) (bitToFin2 (y i))

/-- Single-qubit product-input reverse-magic (zero-postselection magic-state-injected
global-Clifford) `N`-qubit states `M_{inj, 1, A}(N)` prepared using `A` discarded ancilla qubits:
`Tr_A(C_top (⨂_{i=0}^{N+A-1} τ_i) C_top†)`. -/
def SingleQubitMagicInjectedStates (N A : ℕ) : Set (DensityMatrix (QubitBasis N)) :=
  { ρ | ∃ (τ : Fin (N + A) → DensityMatrix (Fin 2))
        (C_top : Matrix (QubitBasis (N + A)) (QubitBasis (N + A)) ℂ),
      IsCliffordUnitary (N + A) C_top ∧
      ρ.mat = partialTraceAncillaMat N A (C_top * tensorProductSingleQubitMat τ * C_topᴴ) }

/-! ## 2. Separating Magic Target States `(T H T)|+⟩` and `CCZ|+++⟩` -/

/-- Single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def singleQubitH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

/-- Single-qubit `T` gate `T = diag(1, (1 + i) / √2) = diag(1, e^{i π / 4})`. -/
noncomputable def singleQubitT : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, ((1 / Real.sqrt 2 : ℝ) : ℂ) * (1 + Complex.I)]

/-- Single-qubit `|+⟩ = (|0⟩ + |1⟩) / √2` state vector on `Fin 2`. -/
noncomputable def plusFin2 : Fin 2 → ℂ :=
  fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Two-`T`-gate single-qubit state vector `|ψ₂⟩ = (T H T)|+⟩` on `QubitBasis 1`. -/
noncomputable def psi2Vec : QubitBasis 1 → ℂ :=
  fun x => ((singleQubitT * singleQubitH * singleQubitT) *ᵥ plusFin2) (bitToFin2 (x 0))

/-- Three-qubit hypergraph magic state vector `|φ_CCZ⟩ = CCZ|+++⟩` on `QubitBasis 3`. -/
noncomputable def cczPlusVec : QubitBasis 3 → ℂ :=
  fun x => ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (if x 0 && x 1 && x 2 then -1 else 1)

/-! ## 3. Main Theorem Claims -/

/-- **Claim 1 (Exact Convex-Hull Ancilla-Saturation, Universal Hermitian Hamiltonian Extremal
Saturation, and Sharp Unbounded-Ancilla `(T H T)|+⟩` Thresholds)**:
1. **Exact Convex-Hull Saturation at `A₀ ≤ m₀`**: For every `m₀ ≥ 1`, every `A ∈ ℕ`, and every
   `ρ ∈ W_{1, A}^{diag}(m₀)`, there exist `A₀ ≤ m₀` and a finite convex combination of states
   `σ_j ∈ W_{1, A₀}^{diag}(m₀)` equal to `ρ`.
2. **Universal Hermitian Hamiltonian & Observable Extremal Saturation**: For every `m₀ ≥ 1` and
   every `m₀`-qubit Hermitian operator `H`, every expectation `Tr(ρ H)` achieved at arbitrary
   `A ∈ ℕ` is bracketed pointwise between states in `⋃_{A₀ ≤ m₀} W_{1, A₀}^{diag}(m₀)`, and both
   `sInf` (minimum energy) and `sSup` (maximum overlap) over `A ∈ ℕ` coincide with those over
   `A₀ ≤ m₀`.
3. **Sharp Single-Qubit Thresholds on `|ψ₂⟩ = (T H T)|+⟩`**: The ancilla-free (`A = 0`) maximum
   fidelity over `W_{1, 0}^{diag}(1)` is `(2 + √3) / 4` (attained at `A = 0`), while across all
   `A ∈ ℕ` the maximum fidelity over `W_{1, A}^{diag}(1)` is `(8 + 5√2) / 16` (attained already
   at `A = 1`, strictly exceeding `(2 + √3) / 4`). -/
def Claim.subspaceAncillaSaturationAndSharpThreshold : Prop :=
  (∀ (m₀ : ℕ), 0 < m₀ →
    ∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates m₀ A,
      ∃ A₀ ≤ m₀, ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → DensityMatrix (QubitBasis m₀)),
        (∀ j : Fin k, 0 ≤ w j) ∧
        (∑ j : Fin k, w j = 1) ∧
        (∀ j : Fin k, σ j ∈ OneSandwichDiagStates m₀ A₀) ∧
        ρ.mat = ∑ j : Fin k, (w j : ℂ) • (σ j).mat) ∧
  (∀ (m₀ : ℕ), 0 < m₀ →
    ∀ (H : Matrix (QubitBasis m₀) (QubitBasis m₀) ℂ), H.IsHermitian →
      (∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates m₀ A,
        (∃ A₀ ≤ m₀, ∃ σ_min ∈ OneSandwichDiagStates m₀ A₀,
          (σ_min.mat * H).trace.re ≤ (ρ.mat * H).trace.re) ∧
        (∃ A₀ ≤ m₀, ∃ σ_max ∈ OneSandwichDiagStates m₀ A₀,
          (ρ.mat * H).trace.re ≤ (σ_max.mat * H).trace.re)) ∧
      sInf { x : ℝ | ∃ (A : ℕ), ∃ ρ ∈ OneSandwichDiagStates m₀ A,
          x = (ρ.mat * H).trace.re } =
        sInf { x : ℝ | ∃ A₀ ≤ m₀, ∃ ρ ∈ OneSandwichDiagStates m₀ A₀,
          x = (ρ.mat * H).trace.re } ∧
      sSup { x : ℝ | ∃ (A : ℕ), ∃ ρ ∈ OneSandwichDiagStates m₀ A,
          x = (ρ.mat * H).trace.re } =
        sSup { x : ℝ | ∃ A₀ ≤ m₀, ∃ ρ ∈ OneSandwichDiagStates m₀ A₀,
          x = (ρ.mat * H).trace.re }) ∧
  ((2 + Real.sqrt 3) / 4 < (8 + 5 * Real.sqrt 2) / 16 ∧
    (∀ ρ ∈ OneSandwichDiagStates 1 0,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (2 + Real.sqrt 3) / 4) ∧
    (∃ ρ₀ ∈ OneSandwichDiagStates 1 0,
      (ρ₀.mat * pureProjMat psi2Vec).trace.re = (2 + Real.sqrt 3) / 4) ∧
    (∀ (A : ℕ), ∀ ρ ∈ OneSandwichDiagStates 1 A,
      (ρ.mat * pureProjMat psi2Vec).trace.re ≤ (8 + 5 * Real.sqrt 2) / 16) ∧
    (∃ ρ₁ ∈ OneSandwichDiagStates 1 1,
      (ρ₁.mat * pureProjMat psi2Vec).trace.re = (8 + 5 * Real.sqrt 2) / 16))

/-- **Claim 2 (Unbounded-Discarded-Ancilla Single-Qubit Reverse-Magic Ceiling on `CCZ|+++⟩` and
Uniform Two-Way Trace-Distance Non-Containment)**:
1. For `|φ_CCZ⟩ = CCZ|+++⟩ ∈ W_{1, 0}^{diag}(3)`, every discarded-ancilla count `A ∈ ℕ` and every
   single-qubit product-input global-Clifford state `ρ ∈ M_{inj, 1, A}(3)` satisfy
   `⟨φ_CCZ|ρ|φ_CCZ⟩ ≤ 1 - (3^{3/4} - 2)² / (48 √3) < 1`.
2. For every `N ≥ 3`, there exist ancilla-free states `σ_diag ∈ W_{1, 0}^{diag}(N)` and
   `σ_inj ∈ M_{inj, 1, 0}(N)` separated in trace distance by uniform positive constants from all
   unbounded-discarded-ancilla states in `⋃_{A ∈ ℕ} M_{inj, 1, A}(N)` and
   `⋃_{A ∈ ℕ} W_{1, A}^{diag}(N)`, respectively. -/
def Claim.unboundedAncillaMagicInjectionAndTwoWaySeparation : Prop :=
  let δ_ccz : ℝ := ((3 : ℝ) ^ ((3 : ℝ) / 4) - 2) ^ 2 / (48 * Real.sqrt 3)
  let δ_psi2 : ℝ := (8 - 5 * Real.sqrt 2) / 16
  0 < δ_ccz ∧ 0 < δ_psi2 ∧
  (∀ (A : ℕ), ∀ ρ ∈ SingleQubitMagicInjectedStates 3 A,
    (ρ.mat * pureProjMat cczPlusVec).trace.re ≤ 1 - δ_ccz) ∧
  (∀ (N : ℕ), 3 ≤ N →
    ∃ σ_diag ∈ OneSandwichDiagStates N 0,
    ∃ σ_inj ∈ SingleQubitMagicInjectedStates N 0,
      (∀ (A : ℕ), ∀ ρ_inj ∈ SingleQubitMagicInjectedStates N A,
        δ_ccz ≤ traceDistance σ_diag ρ_inj) ∧
      (∀ (A : ℕ), ∀ ρ_diag ∈ OneSandwichDiagStates N A,
        δ_psi2 ≤ traceDistance σ_inj ρ_diag))

end TruthMines.Results.UnboundedAncillaMagicHamiltonians

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators

/-!
# Two-Sided No Low-Energy Trivial Magic Against the Full First-Level Magic Hierarchy

Formal specification resolving Two-Sided `NLTM` at constant positive energy density on explicit
bounded-degree, bounded-locality, frustration-free rational commuting-projector qubit Hamiltonians
against the entire convex hull of Parham's first-level Magic Hierarchy
`MH₁ = conv(A₁^{CQ}(D) ∪ A₁^{QC}(D, A))`:

* Natalie Parham, *Quantum Circuit Lower Bounds in the Magic Hierarchy*, Proceedings of the 58th
  Annual ACM Symposium on Theory of Computing (STOC 2026), pp. 734–743, `arXiv:2504.19966`,
  Definition 1.1 and Open Problem 4 (positive-energy-density local Hamiltonian lower bounds against
  `MH₁`);
* Fuchuan Wei, Zhengyi Han, Zimu Li, and Zi-Wen Liu, *NLTM Hamiltonians from gauged sheaf quantum
  locally testable codes*, `arXiv:2609.40220v1` (2026), Definition 2 (establishing one-sided `NLTM`
  against forward-magic preparations `A₁^{CQ}(D)` only);
* Zhi Li, *Explicit States with Two-sided Long-Range Magic*, `arXiv:2603.25023v2` (2026)
  (establishing two-sided bounds only for exact ground states at `N^{-α}` tolerance without
  discarded ancillas);
* Omar Al-Ghattas, David Gamarnik, and Bobak T. Kiani, `arXiv:2610.02166v1` (2026), Section 1.8
  (establishing reverse-magic bounds only on dense all-to-all random Gaussian `p`-spin glasses with
  clean ancillas and posing bounded-degree positive-energy-density lower bounds as open).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.TwoSidedNLTM

open scoped BigOperators Matrix
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody

/-! ## 1. Multi-Qubit Pauli Words, Global Clifford Group, and Bounded-Depth Non-Clifford Circuits -/

/-- `M`-qubit tensor-product Pauli word indexed over `{I, X, Y, Z}^M` (`Fin M → Fin 4`). -/
abbrev PauliWord (M : ℕ) : Type := Fin M → Fin 4

/-- `2^M × 2^M` Hermitian unitary matrix of an `M`-qubit Pauli word `P`. -/
def evalPauliWord {M : ℕ} (P : PauliWord M) :
    Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ :=
  Matrix.of fun x y => ∏ i : Fin M, pauliMatrix (P i) (x i) (y i)

/-- Semantic characterization of the `M`-qubit global Clifford group `Clif(M)` (of unrestricted
circuit depth and connectivity): `C` is unitary and normalizes all `M`-qubit Hermitian Pauli words
up to sign `±1`. -/
def IsCliffordUnitary {M : ℕ}
    (C : Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ) : Prop :=
  C ∈ Matrix.unitaryGroup (Kitaev.Qubits (Fin M)) ℂ ∧
    ∀ P : PauliWord M, ∃ (neg : Bool) (Q : PauliWord M),
      C * evalPauliWord P * Cᴴ = (if neg then (-1 : ℂ) else 1) • evalPauliWord Q

/-- An arbitrary continuous single- or two-qubit unitary gate (`|support| ≤ 2`, arbitrary
all-to-all wire connectivity) acting on an `M`-qubit register. -/
structure TwoQubitGate (M : ℕ) where
  support : Finset (Fin M)
  card_le_two : support.card ≤ 2
  localUnitary : Matrix (Kitaev.On support) (Kitaev.On support) ℂ
  isUnitary : localUnitary ∈ Matrix.unitaryGroup (Kitaev.On support) ℂ

/-- Embed a `TwoQubitGate M` as a `2^M × 2^M` unitary matrix via `Kitaev.inflate`. -/
noncomputable def TwoQubitGate.toMatrix {M : ℕ} (g : TwoQubitGate M) :
    Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ :=
  Kitaev.inflate (Kitaev.splitSites g.support) g.localUnitary

/-- A single parallel depth-1 layer of arbitrary 1- and 2-qubit unitary gates on pairwise disjoint
supports across `M` wires. -/
def IsTwoQubitLayer {M : ℕ}
    (W : Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ) : Prop :=
  ∃ gates : List (TwoQubitGate M),
    gates.Pairwise (fun g₁ g₂ => Disjoint g₁.support g₂.support) ∧
    W = (gates.map TwoQubitGate.toMatrix).prod

/-- An `M`-qubit unitary `V` of all-to-all 2-qubit circuit depth at most `D`. -/
def IsTwoQubitDepthUnitary {M : ℕ} (D : ℕ)
    (V : Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ) : Prop :=
  ∃ layers : List (Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ),
    layers.length ≤ D ∧ (∀ W ∈ layers, IsTwoQubitLayer W) ∧ V = layers.prod

/-! ## 2. Ancilla Partial Trace and the Full First-Level Magic Hierarchy `MH₁` -/

/-- Canonical basis splitting `(Fin (N + A) → Fin 2) ≃ (Fin N → Fin 2) × (Fin A → Fin 2)` into the
first `N` retained system qubits and the last `A` discarded ancilla qubits. -/
def splitSystemAncilla (N A : ℕ) :
    Kitaev.Qubits (Fin (N + A)) ≃ Kitaev.Qubits (Fin N) × Kitaev.Qubits (Fin A) :=
  (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (Fin 2))).symm.trans
    (Equiv.sumArrowEquivProdArrow (Fin N) (Fin A) (Fin 2))

/-- All-zero initial pure-state projector `|0^M⟩⟨0^M|` on `M` qubits. -/
def zeroAllState (M : ℕ) :
    Matrix (Kitaev.Qubits (Fin M)) (Kitaev.Qubits (Fin M)) ℂ :=
  (DensityMatrix.pureBasis (fun _ : Fin M => (0 : Fin 2))).mat

/-- Partial trace `Tr_Anc` discarding the `A` ancilla qubits and retaining the `N` system qubits. -/
def discardAncillas (N A : ℕ)
    (M : Matrix (Kitaev.Qubits (Fin (N + A))) (Kitaev.Qubits (Fin (N + A))) ℂ) :
    Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ :=
  partialTraceRight (Matrix.reindex (splitSystemAncilla N A) (splitSystemAncilla N A) M)

/-- A single forward-magic circuit branch (`A₁^{CQ}(D)`): prepare an arbitrary `(N + A)`-qubit
stabilizer state `C |0^{N+A}⟩` (`A : ℕ` completely unbounded), apply an all-to-all 2-qubit circuit
`V` of depth at most `D`, and trace out the `A` ancilla qubits. -/
def IsForwardMagicBranch (N D : ℕ)
    (σ : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ) : Prop :=
  ∃ (A : ℕ) (C V : Matrix (Kitaev.Qubits (Fin (N + A))) (Kitaev.Qubits (Fin (N + A))) ℂ),
    IsCliffordUnitary C ∧
    IsTwoQubitDepthUnitary D V ∧
    σ = discardAncillas N A ((V * C) * zeroAllState (N + A) * (V * C)ᴴ)

/-- A single reverse-magic circuit branch (`A₁^{QC}(D, A_max)`): apply an all-to-all 2-qubit
circuit `V` of depth at most `D` to `|0^{N+A}⟩` (`A ≤ A_max`), apply an arbitrary unbounded-depth
global Clifford `C ∈ Clif(N + A)`, and trace out the `A` ancilla qubits. -/
def IsReverseMagicBranch (N D A_max : ℕ)
    (σ : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ) : Prop :=
  ∃ (A : ℕ) (V C : Matrix (Kitaev.Qubits (Fin (N + A))) (Kitaev.Qubits (Fin (N + A))) ℂ),
    A ≤ A_max ∧
    IsTwoQubitDepthUnitary D V ∧
    IsCliffordUnitary C ∧
    σ = discardAncillas N A ((C * V) * zeroAllState (N + A) * (C * V)ᴴ)

/-- Full first-level Magic Hierarchy `MH₁(N, D, A_max) = conv(A₁^{CQ}(D) ∪ A₁^{QC}(D, A_max))`:
arbitrary finite convex mixtures combining unbounded-ancilla forward-magic branches and
`A_max`-bounded-ancilla reverse-magic branches. -/
def InFirstLevelMagicHierarchy (N D A_max : ℕ)
    (ρ : DensityMatrix (Kitaev.Qubits (Fin N))) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ)
      (σ : Fin r → Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ),
    (∀ b : Fin r, 0 ≤ p b) ∧
    (∑ b : Fin r, p b = 1) ∧
    (∀ b : Fin r, IsForwardMagicBranch N D (σ b) ∨ IsReverseMagicBranch N D A_max (σ b)) ∧
    ρ.mat = ∑ b : Fin r, ((p b : ℂ) • σ b)

/-! ## 3. Bounded-Degree Frustration-Free Rational Projector Hamiltonians and Main Claim -/

/-- Syntactic local clause on `support ⊆ Fin N` with purely rational matrix entries over `ℚ`. -/
structure LocalProjectorClause (N : ℕ) where
  support : Finset (Fin N)
  localMat : Matrix (Kitaev.On support) (Kitaev.On support) ℚ

/-- Lift a rational `LocalProjectorClause N` to the full `N`-qubit Hilbert space over `ℂ`. -/
noncomputable def LocalProjectorClause.toMatrix {N : ℕ} (c : LocalProjectorClause N) :
    Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ :=
  Kitaev.inflate (Kitaev.splitSites c.support) (c.localMat.map fun q : ℚ => (q : ℂ))

/-- Orthogonal projector predicate (`Pᴴ = P` and `P² = P`, implying `0 ≼ P ≼ I`). -/
def IsOrthogonalProjector {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop :=
  Pᴴ = P ∧ P * P = P

/-- Qubit occurrence degree of wire `q` across `clauses`, counting repeated clause supports with
multiplicity. -/
def qubitDegree {N : ℕ} (clauses : List (LocalProjectorClause N)) (q : Fin N) : ℕ :=
  (clauses.filter fun c => q ∈ c.support).length

/-- Unnormalized `N`-qubit Hamiltonian `H = ∑_{c ∈ clauses} h_c`. -/
noncomputable def totalHamiltonian {N : ℕ} (clauses : List (LocalProjectorClause N)) :
    Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ :=
  (clauses.map LocalProjectorClause.toMatrix).sum

/-- Expected energy `Re Tr(H ρ)` of an `N`-qubit density matrix `ρ` under `H`. -/
noncomputable def expectedEnergy {N : ℕ}
    (H : Matrix (Kitaev.Qubits (Fin N)) (Kitaev.Qubits (Fin N)) ℂ)
    (ρ : DensityMatrix (Kitaev.Qubits (Fin N))) : ℝ :=
  (H * ρ.mat).trace.re

/-- **Two-Sided No Low-Energy Trivial Magic (`MH₁` Resolution of Parham STOC 2026 Open Problem 4)**:
There exists an infinite family of `N_j`-qubit (`N_0 < N_1 < ...`) frustration-free, pairwise
commuting, purely rational orthogonal-projector Hamiltonians `H_j` of uniformly bounded locality
`≤ k₀`, uniformly bounded qubit occurrence degree `≤ Δ₀`, and linear nonempty clause count
`Θ(N_j)`, together with uniform positive constants `ε_dens > 0` and `c_depth > 0`, such that for
every polynomial ancilla degree `deg : ℕ`, preparing any state `ρ` of energy at most
`ε_dens * N_j` (equivalently, constant normalized energy density `≤ ε_dens / C_clauses`) within the
full first-level Magic Hierarchy `InFirstLevelMagicHierarchy (N_j) D ((N_j)^deg)` requires
non-Clifford circuit depth `D ≥ c_depth * ln(N_j) = Ω(log N_j)`. -/
def Claim.twoSidedNLTM : Prop :=
  ∃ (k₀ Δ₀ C_clauses : ℕ) (ε_dens c_depth : ℝ)
      (N : ℕ → ℕ) (clauses : ∀ j : ℕ, List (LocalProjectorClause (N j))),
    1 ≤ k₀ ∧
    1 ≤ Δ₀ ∧
    1 ≤ C_clauses ∧
    0 < ε_dens ∧
    0 < c_depth ∧
    StrictMono N ∧
    (∀ j : ℕ, 2 ≤ N j) ∧
    (∀ j : ℕ, N j ≤ 3 * (clauses j).length ∧ (clauses j).length ≤ C_clauses * N j) ∧
    (∀ j : ℕ, ∀ c ∈ clauses j, c.support.Nonempty ∧ c.support.card ≤ k₀ ∧
      c.localMat ≠ 0 ∧ IsOrthogonalProjector c.toMatrix) ∧
    (∀ j : ℕ, ∀ q : Fin (N j), qubitDegree (clauses j) q ≤ Δ₀) ∧
    (∀ j : ℕ, ∀ c₁ ∈ clauses j, ∀ c₂ ∈ clauses j,
      c₁.toMatrix * c₂.toMatrix = c₂.toMatrix * c₁.toMatrix) ∧
    (∀ j : ℕ, ∃ ρ₀ : DensityMatrix (Kitaev.Qubits (Fin (N j))),
      expectedEnergy (totalHamiltonian (clauses j)) ρ₀ = 0) ∧
    (∀ deg : ℕ, ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j →
      ∀ (D : ℕ) (ρ : DensityMatrix (Kitaev.Qubits (Fin (N j)))),
        expectedEnergy (totalHamiltonian (clauses j)) ρ ≤ ε_dens * (N j : ℝ) →
        InFirstLevelMagicHierarchy (N j) D ((N j) ^ deg) ρ →
        c_depth * Real.log (N j : ℝ) ≤ (D : ℝ))

end TruthMines.Results.TwoSidedNLTM

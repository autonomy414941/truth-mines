/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import TruthMines.Core.LinearAlgebra.PauliOperators

/-!
# Native computational-basis Pauli and Clifford vocabulary

The existing qubit register, Hermitian Pauli string, Clifford and stabilizer predicates, and concrete Hadamard gate. The Pauli order and all matrix entries are unchanged.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.InformationTheory.Quantum

open Matrix
open scoped BigOperators ComplexOrder Kronecker
open TruthMines.Core
open TruthMines.Core.LinearAlgebra

/-- Computational basis of an `N`-qubit register (`false = |0⟩`, `true = |1⟩`). -/
abbrev QubitBasis (N : ℕ) : Type := Fin N → Bool

/-- Canonical conversion of a computational-basis bit (`false = |0⟩`, `true = |1⟩`) to `Fin 2`. -/
def bitToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

/-- All-zero computational basis configuration `|0^M⟩`. -/
def allZeroBasis (M : ℕ) : QubitBasis M := fun _ => false

/-- `M`-qubit Hermitian Pauli string `⨂_{i=0}^{M-1} σ_{p(i)}` built from
`TruthMines.Core.LinearAlgebra.pauliMatrix` (`0 = I`, `1 = X`, `2 = Y`, `3 = Z`). -/
def pauliString {M : ℕ} (p : Fin M → Fin 4) :
    Matrix (QubitBasis M) (QubitBasis M) ℂ :=
  Matrix.of fun x y =>
    ∏ i : Fin M, pauliMatrix (p i) (bitToFin2 (x i)) (bitToFin2 (y i))

/-- An `M`-qubit unitary `U` belongs to the `M`-qubit Clifford group if conjugation by `U` maps
every `M`-qubit Hermitian Pauli string to a signed `M`-qubit Hermitian Pauli string `± Q`.
The condition is unchanged by multiplying `U` by a global phase of modulus one. -/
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

/-- Single-qubit Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def singleQubitH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![(1 : ℂ), 1; 1, -1]

/-- Symplectic `𝔽₂²` coordinate `(x_bit, z_bit)` of `Fin 4` (`0 ↦ (0,0)`, `1 ↦ (1,0)`,
`2 ↦ (1,1)`, `3 ↦ (0,1)`). -/
def pauliSympPair (a : Fin 4) : ZMod 2 × ZMod 2 :=
  if a = 0 then (0, 0)
  else if a = 1 then (1, 0)
  else if a = 2 then (1, 1)
  else (0, 1)

/-- Inverse of `pauliSympPair`. -/
def sympPairToPauli (p : ZMod 2 × ZMod 2) : Fin 4 :=
  if p.1 = 0 then
    if p.2 = 0 then 0 else 3
  else
    if p.2 = 0 then 1 else 2

end TruthMines.Core.InformationTheory.Quantum

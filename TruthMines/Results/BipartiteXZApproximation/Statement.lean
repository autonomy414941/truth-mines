module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import TruthMines.Results.StabilizerEnergy.Statement

/-!
# Product-State and Commuting-`XZ` Variational Approximation Ratios for Bipartite `XX + ZZ` Spin Glasses

We formalize dimension-free product-state, explicit bounded-denominator rational `NP` product-witness,
and commuting-`XZ`/`ZX` variational circuit approximation ratios for traceless mixed-sign bipartite
two-body `XX + ZZ` qubit Hamiltonians

`S(A, B) = ∑_{i ∈ L} ∑_{j ∈ R} (A_{ij} Z_i Z'_j + B_{ij} X_i X'_j)`

acting on the full `2^(nL + nR)`-dimensional Hilbert space `Vec (nL + nR)` from
`TruthMines.Results.StabilizerEnergy.Statement`.

Unlike positive-semidefinite identity-shifted local Hamiltonians (Gharibian-Parekh 2019;
King 2023; Parekh-Thompson 2026) or general traceless `2`-local Hamiltonians covered by Lieb's
`1 / 9` product-state bound and the `1 / 6` two-sided norm bound of Bravyi-Gosset-Koenig-Temme
(2019, Theorem 2 and Eq. (5)), traceless mixed-sign bipartite `XX + ZZ` spin glasses combine
non-stoquastic sign frustration in both the `Z` and `X` sectors with pairwise `XZ` anticommutation
and zero identity offset.

We establish two existential and finite-witness variational approximation theorems:

1. `Claim.edge_disjoint_bipartite_xz_product_approximation` (edge-disjoint mixed-sign bipartite
   `XX + ZZ` spin glasses, `A_{ij} = 0 ∨ B_{ij} = 0`):
   - When every left vertex has `Z`-degree `≤ 1` or `X`-degree `≤ 1` (covering all mixed-sign
     edge-disjoint bipartite `XX + ZZ` spin glasses of left degree `≤ 3`, arbitrary real weights,
     and unrestricted right degree), pure product states achieve at least `1 / √2` of the quantum
     maximum.
   - When couplings lie in `{-1, 0, 1}` and every left vertex has total active degree `≤ 4`
     (unrestricted right degree), an explicit finite-alphabet Gaussian-rational pure product state
     of per-amplitude denominator `≤ 100000` (`O(nL + nR)`-bit polynomial-time verifiable `NP`
     witness) achieves at least `6383 / 10000` of the quantum maximum via independent per-qubit
     rational Pythagorean Bloch angles.
2. `Claim.bounded_degree_commuting_xz_approximation` (overlapping mixed-sign bounded-degree
   bipartite `XX + ZZ` spin glasses, `A_{ij} * B_{ij} ≠ 0` allowed, maximum active degree `≤ Δ`
   with `Δ ≥ 2`):
   - While pure product states cannot exceed `1 / 2` on overlapping `XX + ZZ` Bell dimers,
     states prepared by pairwise-commuting bipartite Pauli rotations `∏_{i, j} exp(i α_{ij} X_i Z'_j)`
     or their Hadamard dual `∏_{i, j} exp(i α_{ij} Z_i X'_j)` on product inputs achieve at least
     `1 / 2 + 1 / (20 * Δ)` of the quantum maximum across all dimensions `(nL, nR)` and all real
     coupling matrices `(A, B)` of maximum active degree `≤ Δ`.
-/

@[expose] public section

set_option autoImplicit false

open Finset TruthMines.Results.StabilizerEnergy
open scoped BigOperators

namespace TruthMines.Results.BipartiteXZApproximation
noncomputable section

/-- Index of left-register qubit `i : Fin nL` inside the combined `(nL + nR)`-qubit register. -/
def leftQubit {nL nR : ℕ} (i : Fin nL) : Fin (nL + nR) :=
  Fin.castAdd nR i

/-- Index of right-register qubit `j : Fin nR` inside the combined `(nL + nR)`-qubit register. -/
def rightQubit {nL nR : ℕ} (j : Fin nR) : Fin (nL + nR) :=
  Fin.natAdd nL j

/-- Single-qubit Pauli `Z_i` acting on left qubit `i ∈ L` of `Vec (nL + nR)`. -/
def leftZ {nL nR : ℕ} (i : Fin nL) : Op (nL + nR) :=
  pauli (0, Pi.single (leftQubit i) 1)

/-- Single-qubit Pauli `Z'_j` acting on right qubit `j ∈ R` of `Vec (nL + nR)`. -/
def rightZ {nL nR : ℕ} (j : Fin nR) : Op (nL + nR) :=
  pauli (0, Pi.single (rightQubit j) 1)

/-- Single-qubit Pauli `X_i` acting on left qubit `i ∈ L` of `Vec (nL + nR)`. -/
def leftX {nL nR : ℕ} (i : Fin nL) : Op (nL + nR) :=
  pauli (Pi.single (leftQubit i) 1, 0)

/-- Single-qubit Pauli `X'_j` acting on right qubit `j ∈ R` of `Vec (nL + nR)`. -/
def rightX {nL nR : ℕ} (j : Fin nR) : Op (nL + nR) :=
  pauli (Pi.single (rightQubit j) 1, 0)

/-- Traceless mixed-sign bipartite two-body `XX + ZZ` Hamiltonian
`S(A, B) = ∑_{i ∈ L} ∑_{j ∈ R} (A_{ij} Z_i Z'_j + B_{ij} X_i X'_j)` on `Vec (nL + nR)`. -/
def bipartiteXZHamiltonian {nL nR : ℕ}
    (A B : Matrix (Fin nL) (Fin nR) ℝ) : Op (nL + nR) :=
  ∑ i : Fin nL, ∑ j : Fin nR,
    ((A i j : ℂ) • (leftZ i * rightZ j) + (B i j : ℂ) • (leftX i * rightX j))

/-- Normalization predicate `|u(0)|^2 + |u(1)|^2 = 1` for a single-qubit state `u : ZMod 2 → ℂ`. -/
def IsUnitQubitWavefunction (u : ZMod 2 → ℂ) : Prop :=
  ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1

/-- Tensor-product state vector `⨂_{q : Fin n} |ψ_q⟩` in the computational basis of `Vec n`. -/
def productVec {n : ℕ} (ψ : Fin n → ZMod 2 → ℂ) : Vec n :=
  WithLp.toLp 2 fun x => ∏ q : Fin n, ψ q (x q)

/-- Arbitrary `n`-qubit pure product state `|ψ_0⟩ ⊗ ⋯ ⊗ |ψ_{n-1}⟩` with normalized complex
single-qubit factors. -/
def IsProductState {n : ℕ} (v : Vec n) : Prop :=
  ∃ ψ : Fin n → ZMod 2 → ℂ,
    (∀ q : Fin n, IsUnitQubitWavefunction (ψ q)) ∧ v = productVec ψ

/-- Gaussian-rational complex amplitude `(a + i b) / d` with positive integer denominator `d ≤ B`
and numerators `|a|, |b| ≤ d`. -/
def IsBoundedGaussianRational (B : ℕ) (z : ℂ) : Prop :=
  ∃ (a b : ℤ) (d : ℕ), 1 ≤ d ∧ d ≤ B ∧
    a.natAbs ≤ d ∧ b.natAbs ≤ d ∧
    z = ((a : ℂ) + Complex.I * (b : ℂ)) / (d : ℂ)

/-- Pure `n`-qubit product state whose single-qubit factors are exact unit Gaussian-rational
wavefunctions with denominator bounded by `B` (an explicit `O(n log B)`-bit `NP` witness). -/
def IsBoundedRationalProductState (B : ℕ) {n : ℕ} (v : Vec n) : Prop :=
  ∃ ψ : Fin n → ZMod 2 → ℂ,
    (∀ q : Fin n,
      IsUnitQubitWavefunction (ψ q) ∧
      IsBoundedGaussianRational B (ψ q 0) ∧
      IsBoundedGaussianRational B (ψ q 1)) ∧
    v = productVec ψ

/-- Edge-disjoint bipartite `XX + ZZ` spin-glass pattern where every left vertex is incident to at
most one `Z`-edge or at most one `X`-edge (including all edge-disjoint bipartite `XX + ZZ` graphs
of left maximum degree `≤ 3`, with arbitrary real weights and unrestricted right vertex degrees). -/
def IsOneAxisSimpleLeft {nL nR : ℕ}
    (A B : Matrix (Fin nL) (Fin nR) ℝ) : Prop :=
  (∀ (i : Fin nL) (j : Fin nR), A i j = 0 ∨ B i j = 0) ∧
  (∀ i : Fin nL,
    (Finset.univ.filter fun j : Fin nR => A i j ≠ 0).card ≤ 1 ∨
    (Finset.univ.filter fun j : Fin nR => B i j ≠ 0).card ≤ 1)

/-- Unit-weight (`{-1, 0, 1}`) edge-disjoint bipartite `XX + ZZ` spin-glass pattern where every
left vertex has total active degree `≤ 4` (with unrestricted right vertex degrees). -/
def IsUnitWeightDegreeFourLeft {nL nR : ℕ}
    (A B : Matrix (Fin nL) (Fin nR) ℝ) : Prop :=
  (∀ (i : Fin nL) (j : Fin nR),
    (A i j = -1 ∨ A i j = 0 ∨ A i j = 1) ∧
    (B i j = -1 ∨ B i j = 0 ∨ B i j = 1)) ∧
  (∀ (i : Fin nL) (j : Fin nR), A i j = 0 ∨ B i j = 0) ∧
  (∀ i : Fin nL,
    (Finset.univ.filter fun j : Fin nR => A i j ≠ 0 ∨ B i j ≠ 0).card ≤ 4)

/-- Elementary two-qubit unitary Pauli rotation
`exp(i θ X_i Z'_j) = cos(θ) I + i sin(θ) X_i Z'_j` across `(i, j) ∈ L × R`. -/
def gateXZ {nL nR : ℕ} (θ : ℝ) (i : Fin nL) (j : Fin nR) : Op (nL + nR) :=
  (Real.cos θ : ℂ) • LinearMap.id +
    (Complex.I * (Real.sin θ : ℂ)) • (leftX i * rightZ j)

/-- Hadamard-dual elementary two-qubit unitary Pauli rotation
`exp(i θ Z_i X'_j) = cos(θ) I + i sin(θ) Z_i X'_j` across `(i, j) ∈ L × R`. -/
def gateZX {nL nR : ℕ} (θ : ℝ) (i : Fin nL) (j : Fin nR) : Op (nL + nR) :=
  (Real.cos θ : ℂ) • LinearMap.id +
    (Complex.I * (Real.sin θ : ℂ)) • (leftZ i * rightX j)

/-- Pairwise-commuting bipartite `XZ` entangling circuit `∏_{i ∈ L, j ∈ R} exp(i α_{ij} X_i Z'_j)`. -/
def commutingXZCircuit {nL nR : ℕ}
    (α : Matrix (Fin nL) (Fin nR) ℝ) : Op (nL + nR) :=
  ((List.finRange nL).flatMap fun i =>
    (List.finRange nR).map fun j => gateXZ (α i j) i j).prod

/-- Hadamard-dual pairwise-commuting bipartite `ZX` entangling circuit
`∏_{i ∈ L, j ∈ R} exp(i α_{ij} Z_i X'_j)`. -/
def commutingZXCircuit {nL nR : ℕ}
    (α : Matrix (Fin nL) (Fin nR) ℝ) : Op (nL + nR) :=
  ((List.finRange nL).flatMap fun i =>
    (List.finRange nR).map fun j => gateZX (α i j) i j).prod

/-- State prepared by applying a commuting bipartite `XZ` circuit to a pure product state. -/
def IsCommutingXZState (nL nR : ℕ) (v : Vec (nL + nR)) : Prop :=
  ∃ (α : Matrix (Fin nL) (Fin nR) ℝ) (ψ : Fin (nL + nR) → ZMod 2 → ℂ),
    (∀ q : Fin (nL + nR), IsUnitQubitWavefunction (ψ q)) ∧
    v = commutingXZCircuit α (productVec ψ)

/-- State prepared by applying a Hadamard-dual commuting bipartite `ZX` circuit to a pure
product state. -/
def IsCommutingZXState (nL nR : ℕ) (v : Vec (nL + nR)) : Prop :=
  ∃ (α : Matrix (Fin nL) (Fin nR) ℝ) (ψ : Fin (nL + nR) → ZMod 2 → ℂ),
    (∀ q : Fin (nL + nR), IsUnitQubitWavefunction (ψ q)) ∧
    v = commutingZXCircuit α (productVec ψ)

/-- Bounded-degree bipartite `XX + ZZ` interaction pattern: every left and right vertex is
incident to at most `Δ` active edges `(i, j)` with `A_{ij} ≠ 0 ∨ B_{ij} ≠ 0`, allowing
simultaneous `Z` and `X` couplings (`A_{ij} * B_{ij} ≠ 0`) on the same edge and arbitrary
two-sector real sign frustration. -/
def IsBoundedDegreeBipartiteXZ {nL nR : ℕ} (Δ : ℕ)
    (A B : Matrix (Fin nL) (Fin nR) ℝ) : Prop :=
  (∀ i : Fin nL,
    (Finset.univ.filter fun j : Fin nR => A i j ≠ 0 ∨ B i j ≠ 0).card ≤ Δ) ∧
  (∀ j : Fin nR,
    (Finset.univ.filter fun i : Fin nL => A i j ≠ 0 ∨ B i j ≠ 0).card ≤ Δ)

/-- Product-state and explicit finite-alphabet Gaussian-rational `NP` product-witness approximation
guarantees for edge-disjoint mixed-sign bipartite `XX + ZZ` spin glasses:
1. For every one-axis-simple-left edge-disjoint bipartite `XX + ZZ` instance `(A, B)` of any
   dimensions `(nL, nR)` with arbitrary real weights (covering all edge-disjoint bipartite
   `XX + ZZ` graphs of left maximum degree `≤ 3` and unrestricted right degree), there exists a
   pure product state achieving at least `1 / √2` of every unit state's energy.
2. For every unit-weight (`{-1, 0, 1}`) edge-disjoint bipartite `XX + ZZ` instance `(A, B)` of
   any dimensions `(nL, nR)` where every left vertex has total active degree `≤ 4` (with
   unrestricted right degree), there exists an explicit bounded-denominator (`≤ 100000`)
   Gaussian-rational pure product state achieving at least `6383 / 10000` of every unit state's
   energy. -/
def Claim.edge_disjoint_bipartite_xz_product_approximation : Prop :=
  (∀ (nL nR : ℕ) (A B : Matrix (Fin nL) (Fin nR) ℝ),
    IsOneAxisSimpleLeft A B →
      ∃ v : Vec (nL + nR), IsProductState v ∧
        ∀ u : Vec (nL + nR), ‖u‖ = 1 →
          (1 / Real.sqrt 2) * energy (bipartiteXZHamiltonian A B) u ≤
            energy (bipartiteXZHamiltonian A B) v) ∧
  (∀ (nL nR : ℕ) (A B : Matrix (Fin nL) (Fin nR) ℝ),
    IsUnitWeightDegreeFourLeft A B →
      ∃ v : Vec (nL + nR), IsBoundedRationalProductState 100000 v ∧
        ∀ u : Vec (nL + nR), ‖u‖ = 1 →
          ((6383 : ℝ) / 10000) * energy (bipartiteXZHamiltonian A B) u ≤
            energy (bipartiteXZHamiltonian A B) v)

/-- Universal `1 / 2 + 1 / (20 * Δ)` variational approximation ratio for the commuting-`XZ`/`ZX`
entangled circuit family across all arbitrary-size bounded-degree (`≤ Δ`, `Δ ≥ 2`) overlapping
mixed-sign bipartite `XX + ZZ` spin glasses `(A, B)`. -/
def Claim.bounded_degree_commuting_xz_approximation : Prop :=
  ∀ (nL nR Δ : ℕ) (A B : Matrix (Fin nL) (Fin nR) ℝ),
    2 ≤ Δ → IsBoundedDegreeBipartiteXZ Δ A B →
      ∃ v : Vec (nL + nR),
        (IsCommutingXZState nL nR v ∨ IsCommutingZXState nL nR v) ∧
        ∀ u : Vec (nL + nR), ‖u‖ = 1 →
          ((1 : ℝ) / 2 + 1 / (20 * (Δ : ℝ))) * energy (bipartiteXZHamiltonian A B) u ≤
            energy (bipartiteXZHamiltonian A B) v

end
end TruthMines.Results.BipartiteXZApproximation

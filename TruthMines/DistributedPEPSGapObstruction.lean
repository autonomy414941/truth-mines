module

public import TruthMines.DistributedPEPSGapObstruction.BellTeleportation
public import TruthMines.DistributedPEPSGapObstruction.LiteralBoundaryObstruction
public import TruthMines.DistributedPEPSGapObstruction.SpectralCollapseAndConservation
public import TruthMines.DistributedPEPSGapObstruction.ConcreteCliqueSeparation

/-!
# Structural Spectral Impossibility of Distributed HDX/qLTC/PEPS Constant-Gap Amplification

Root entry point for `TruthMines.DistributedPEPSGapObstruction`, negatively resolving the general
quantum spectral soundness question posed by Bafna, Nguyen, and Zhang (*Gap Amplification for Local
Hamiltonians with Combinatorial Soundness*, FOCS 2026, `arXiv:2610.04952`, Section 2.6, *"Towards
Quantum Soundness"*, and Remark 9.4) for 2-local distributed teleportation-PEPS parent + output
Hamiltonians `H = H_TN + 𝔼_v h_{out,v}` formulated on `TruthMines.Core` (`pauliMatrix` and
`SpinSupport.SpinOp`):

* **`bnz_literal_claim81_boundary_violation`**: proves that the literal Claim 8.1 tensor-network
  parent checks fail boundary commutativity (`[Q_e(α_e), Π_{v,0}] ≠ 0` and
  `(1 - Π_{v,0}) Q_e(α_e) |Φ_0⟩ ≠ 0` for `α_e ≠ 1`), and establishes frustration-free completeness
  of the 2-local vertex-internal boundary repair (`spinLift_mulVec_eq_zero_of_local_ker`).
* **`bnz_separable_vacuum_exponential_collapse` (Main Theorem A)**: proves that for every 1- and
  2-locally consistent 2-local distributed teleportation-PEPS Hamiltonian `H` (covering both the
  commuting `A_η = I` construction and Remark 9.4's non-commuting friendly postselection `A_η` on
  up to `M_max` measurement ancillas per vertex with minimum outgoing communication EPR count
  `k_min ≥ 1`), the unentangled Bell-vacuum product state `Ψ_vac` achieves zero output energy and
  `⟨Ψ_vac, H Ψ_vac⟩ ≤ (1 / 2)^k_min · (η⁻¹)^(2 M_max) · ((3 / 2) δ² + (8 / 9) δ⁴)`.
* **`universal_bell_diagonal_fault_soundness_conservation` (Main Theorem B)**: proves that for
  arbitrary nowhere-vanishing (possibly non-uniform, correlated, complex-weighted) Bell-diagonal
  deformations on any `D`-regular interaction graph with vertex gray-box fault probabilities
  `p_box(v)`, `⟨Ψ_vac, H Ψ_vac⟩ ≤ (3 / 2) · ((∑_v p_box(v)) / |V|)`.
* **`bnz_clique_combinatorial_vs_quantum_gap_collapse` (Main Theorem C)**: constructs an explicit
  infinite family of exact orthogonal-projector `BNZ26` Hamiltonians on `K_d` for all `d ≥ 3` and
  `δ > 0` where **every** nonzero quantum state `Ψ ≠ 0` violates at least `1 / 3` of all edge
  constraints (uniform combinatorial energy `≥ 1 / 6` under `H_TN` and `≥ 1 / 12` under normalized
  `H`, with strict quantum positivity `0 < ⟨Ψ, H Ψ⟩`), while the true quantum ground-state energy
  collapses exponentially as `0 < ⟨Ψ_vac, H Ψ_vac⟩ ≤ (1 / 2)^(d - 1) · ((3 / 2) δ² + (8 / 9) δ⁴)`.
-/

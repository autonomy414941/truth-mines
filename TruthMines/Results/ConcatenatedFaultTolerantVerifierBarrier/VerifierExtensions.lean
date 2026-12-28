module
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.Statement

/-! Auxiliary decision observables and code-state vocabulary. -/
@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Tensor-product embedding `⨂_{b : Fin R} |ψ_b⟩_{dataWire b} ⊗ |0⟩_{rest}` of `R` `m`-qubit states
onto pairwise-disjoint wire blocks inside an `n`-qubit register `ABNOut n`. -/
def embedBlockProductState {n R m : ℕ} (dataWire : Fin R → Fin m → Fin n)
    (blockVec : Fin R → (Qubits (Fin m) → ℂ)) : ABNOut n → ℂ :=
  fun x =>
    if ∀ w : Fin n, (∀ (b : Fin R) (i : Fin m), w ≠ dataWire b i) → x w = 0 then
      ∏ b : Fin R, blockVec b (fun i => x (dataWire b i))
    else 0


/-- Real quantum expectation `Re Tr(H ρ)` of an observable `H` in a mixed state `ρ`. -/
def matExpVal {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) (ρ : DensityMatrix ι) : ℝ :=
  (Matrix.trace (H * ρ.mat)).re

/-- Output-column `1`-local classical rejection Hamiltonian
`H_out^{(1),out} = (1 / R) ∑_{b : Fin R} |0⟩⟨0|_{accWire b}` (`ABN24` §4.6 p. 25 & §6.2 p. 36,
penalizing classical reject outcome `0` and accepting `1`). -/
def abnOutSingleBitReject {n R : ℕ} (accWire : Fin R → Fin n) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  Matrix.diagonal fun x =>
    (((1 / (R : ℝ)) : ℝ) : ℂ) *
      ∑ b : Fin R, if x (accWire b) = 0 then (1 : ℂ) else 0

/-- Full tensor-network lift `I_bulk ⊗ H_out^{(1),out}` on `ABNSystem n D`. -/
def abnHOutSingleBit {n D R : ℕ} (accWire : Fin R → Fin n) : ABNMat n D :=
  Matrix.diagonal fun x =>
    (((1 / (R : ℝ)) : ℝ) : ℂ) *
      ∑ b : Fin R, if x.2 (accWire b) = 0 then (1 : ℂ) else 0

/-- Output-column block-decoded classical majority rejection Hamiltonian
`H_out^{dec,out} = (1 / R) ∑_{b : Fin R} 1_{[2 · wt(x|_{repWire b}) < r]}`: each block `b` rejects
iff a strict majority of its `r` decoded readout wires output `0`. -/
def abnOutBlockMajReject {n R r : ℕ} (repWire : Fin R → Fin r → Fin n) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  Matrix.diagonal fun x =>
    (((1 / (R : ℝ)) : ℝ) : ℂ) *
      ∑ b : Fin R,
        if 2 * hammingWeight (fun i : Fin r => x (repWire b i)) < r then (1 : ℂ) else 0

/-- Full tensor-network lift `I_bulk ⊗ H_out^{dec,out}` on `ABNSystem n D`. -/
def abnHOutBlockMaj {n D R r : ℕ} (repWire : Fin R → Fin r → Fin n) : ABNMat n D :=
  Matrix.diagonal fun x =>
    (((1 / (R : ℝ)) : ℝ) : ℂ) *
      ∑ b : Fin R,
        if 2 * hammingWeight (fun i : Fin r => x.2 (repWire b i)) < r then (1 : ℂ) else 0

/-- Coherent per-block space-time adversarial subspace across all `D + 1` timesteps and arbitrary
entangled quantum witnesses `ABNInitValid a ξ`: linear span of all noisy executions
`E_D W_{D-1} ... E_1 W_0 E_0 (|0^a⟩ ⊗ |ξ_wit⟩)` where an adversary injects up to `t_blk` arbitrary
Pauli faults **inside every block `b : Fin R` simultaneously** across `0 ≤ ℓ ≤ D`. -/
def ABN24PerBlockAdvSubspace {n D R M : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (a : ℕ) (blockWire : Fin R → Fin M → Fin n) (t_blk : ℕ) :
    Submodule ℂ (ABNOut n → ℂ) :=
  Submodule.span ℂ
    {v : ABNOut n → ℂ |
      ∃ (E : Fin (D + 1) → (Fin n → SinglePauli)) (ξ : ABNOut n → ℂ),
        (∀ b : Fin R,
          (∑ ℓ : Fin (D + 1),
            (Finset.univ.filter fun w : Fin M => E ℓ (blockWire b w) ≠ SinglePauli.I).card) ≤
              t_blk) ∧
        ABNInitValid a ξ ∧
        v = abnNoisyCircuitApply D layers E ξ}


end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

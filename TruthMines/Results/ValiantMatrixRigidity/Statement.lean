module

public import Mathlib.Algebra.Field.ZMod
public import TruthMines.Results.ValiantMatrixRigidity.Statement.Defs

/-!
# Statement: Valiant's Matrix Rigidity and Ternary Walsh–Hadamard Rigidity

Public specification of the six headline results on Valiant's matrix rigidity reduction,
Alman–Williams sublinear non-rigidity, improved subcritical and supercritical quadratic-logarithmic
Walsh–Hadamard rigidity over `𝔽₃`, and the critical phase-transition collapse of unprojected
signed-column phase probes at `δ_* = (2 - √3) / 3`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace TruthMines.Results.ValiantMatrixRigidity

namespace Claim

/-- **Supercritical Ternary Walsh–Hadamard Quadratic-Logarithmic Rigidity**. -/
def walshHadamardSupercriticalTernaryQuadraticRigidity : Prop :=
  ∃ (δ c : ℝ) (N_min : ℕ),
    (2 - Real.sqrt 3) / 3 < δ ∧ δ < 2 / 3 ∧ 0 < c ∧
    ∀ n : ℕ, N_min ≤ n →
      δ * (2 : ℝ) ^ (2 * n) <
        (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ)

/-- **Supercritical Row-Pruned Walsh–Fourier Shell Rigidity Bounds over `𝔽₃`**. -/
def supercriticalShellWalshHadamardTernaryQuadraticRigidity : Prop :=
  (∀ n : ℕ, 876 ≤ n →
    2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 24)) ∧
  (∀ n : ℕ, 588 ≤ n →
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 36)) ∧
  (∀ n : ℕ, 120 ≤ n →
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 135)) ∧
  (∀ n : ℕ, 1056 ≤ n →
    2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 48)) ∧
  (∀ n : ℕ, 456 ≤ n →
    2 ^ (2 * n) / 10 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 60)) ∧
  (∀ n : ℕ, 2600 ≤ n →
    2 ^ (2 * n) / 8 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 80)) ∧
  (∀ n : ℕ, 9724 ≤ n →
    (3 * 2 ^ (2 * n)) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 600)) ∧
  (∀ δ : ℝ, 0 < δ → δ < (2 * Real.sqrt 3 - 3) / 3 →
    ∃ (c : ℝ) (N_min : ℕ), 0 < c ∧
      ∀ n : ℕ, N_min ≤ n →
        δ * (2 : ℝ) ^ (2 * n) <
          (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ))

/-- **Valiant's Bit-Projection Linear-Circuit Wire-Cut Rigidity Reduction (MFCS 1977)**. -/
def valiantLinearCircuitRigidityReduction : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F]
    (inDim outDim gateDim Δ L k r : ℕ)
    (M : Matrix (Fin outDim) (Fin inDim) F)
    (C : AcyclicLinearCircuit F inDim outDim gateDim)
    (level : Fin gateDim → ℕ),
    1 ≤ Δ → 1 ≤ L → k ≤ L →
    C.circuitMatrix = M →
    C.HasFanInLe Δ →
    C.HasDepthLabeling (2 ^ L) level →
    matrixRigidity M ((k * C.wireCount) / L) ≤ outDim * Δ ^ (2 ^ (L - k)) ∧
    (outDim * Δ ^ (2 ^ (L - k)) < matrixRigidity M r → r < (k * C.wireCount) / L)

/-- **Alman–Williams Universal Sublinear-Rank Non-Rigidity of Walsh–Hadamard (STOC 2017)**. -/
def almanWilliamsWalshHadamardSublinearNonRigidity : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (q : ℕ), 1 ≤ q →
    ∃ (m : ℕ) (ρ C : ℝ),
      1 ≤ m ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ n : ℕ, ∃ (r s : ℕ) (L : Matrix (BoolCube n) (BoolCube n) F),
        L.rank ≤ r ∧
        HasRowSparsityLe s (walshHadamard F n - L) ∧
        matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s ∧
        (r : ℝ) ^ m ≤ C * ρ ^ n * ((2 : ℝ) ^ n) ^ m ∧
        (s : ℝ) ^ q ≤ C * (2 : ℝ) ^ n

/-- **Improved Quadratic-Logarithmic Walsh–Hadamard Rigidity Bounds over `𝔽₃`**. -/
def improvedWalshHadamardTernaryQuadraticRigidity : Prop :=
  (∀ n : ℕ, 14 ≤ n →
    2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 16)) ∧
  (∀ n : ℕ, 22 ≤ n →
    2 ^ (2 * n) / 100 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 15)) ∧
  (∀ n : ℕ, 23 ≤ n →
    2 ^ (2 * n) / 20 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 32)) ∧
  (∀ n : ℕ, 527 ≤ n →
    (2 * 2 ^ (2 * n)) / 25 < matrixRigidity (walshHadamard (ZMod 3) n) ((n ^ 2) / 135)) ∧
  (∀ δ : ℝ, 0 < δ → δ < (2 - Real.sqrt 3) / 3 →
    ∃ (c : ℝ) (N_min : ℕ), 0 < c ∧
      ∀ n : ℕ, N_min ≤ n →
        δ * (2 : ℝ) ^ (2 * n) <
          (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ))

/-- **Exact Phase-Transition Collapse of Alman's Signed-Column Phase Method at `δ_* = (2 - √3) / 3`**. -/
def signedColumnPhaseMethodCriticalCollapse : Prop :=
  (∀ (ψ : ZMod 3 → ℂ),
    ψ 0 = 1 → (∀ a b : ZMod 3, ψ (a + b) = ψ a * ψ b) → ψ 1 ≠ 1 →
    (ψ 1).re = -(1 : ℝ) / 2 ∧
    (ψ (-1)).re = -(1 : ℝ) / 2 ∧
    ((ψ 1).im) ^ (2 : ℕ) = (3 : ℝ) / 4 ∧
    ((ψ (-1)).im) ^ (2 : ℕ) = (3 : ℝ) / 4 ∧
    cSq (ψ 1) = 1) ∧
  (∀ (n k s : ℕ) (α : (Fin k → BoolCube n) × BoolCube k),
    1 ≤ k → k ≤ n → α ∈ probeDomain n k →
    (((3 : ℝ) / 4) ^ (k * s)) / ((2 : ℝ) ^ n - 1) ≤
      (∑ β ∈ probeDomain n k,
        (Real.sqrt (cSq (cInner
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec α.1 α.2)))
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec β.1 β.2)))))) ^ s) /
        ((probeDomain n k).card : ℝ)) ∧
  (∀ (n k s : ℕ) (α : (Fin k → BoolCube n) × BoolCube k) (δ : ℝ),
    1 ≤ k → k ≤ n → α ∈ probeDomain n k →
    (2 - Real.sqrt 3) / 3 ≤ δ → δ ≤ 2 / 3 →
    ((1 - ((3 : ℝ) / 2) * δ) ^ (2 * k * s)) /
      ((∑ β ∈ probeDomain n k,
        (Real.sqrt (cSq (cInner
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec α.1 α.2)))
          (phaseEncode ((walshHadamard (ZMod 3) n).mulVec (probeVec β.1 β.2)))))) ^ s) /
        ((probeDomain n k).card : ℝ)) <
      (2 : ℝ) ^ n)

end Claim

end TruthMines.Results.ValiantMatrixRigidity

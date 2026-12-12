import TruthMines.Frontier
import TruthMines.ValiantMatrixRigidity.SuperlogRigidityRecordAndBarrier

/-!
# Named Questions and Frontier for Valiant's Matrix Rigidity Problem

This module registers the formally settled circuit-to-rigidity separator reduction, universal
Alman–Williams sublinear-rank non-rigidity theorem, improved world-record quadratic-logarithmic
Walsh–Hadamard rigidity lower bounds over `𝔽₃`, and exact critical phase-transition obstruction at
`δ_* = (2 - √3) / 3`, together with the open frontier questions on Valiant's 1977 matrix rigidity
conjecture and superquadratic-logarithmic Walsh–Hadamard rigidity:

* **Settled questions**:
  - `ValiantLinearCircuitRigidityReduction`: formalizes Valiant's MFCS 1977 bit-projection DAG
    wire-cut separator bound `R_M((k * W) / L) ≤ outDim * Δ ^ (2 ^ (L - k))` and its contrapositive
    circuit size-depth lower bound (`valiant_linearCircuit_rigidity_bound`,
    `valiant_circuit_lower_bound_of_matrixRigidity`).
  - `AlmanWilliamsWalshHadamardSublinearNonRigidity`: formalizes Theorem 1.1 of Alman and Williams
    (STOC 2017, `arXiv:1611.05558`) over **every** field `F`, proving that modifying at most
    `O_q(N ^ (1 / q))` entries per row drops the rank of the `N × N` (`N = 2 ^ n`) Walsh–Hadamard
    matrix `H_n` to `O_q(N ^ (1 - c_q))` and ruling out Valiant's `(Ω(N / log log N), N ^ (1 + ε))`
    rigidity regime for `H_n` over every field.
  - `ImprovedWalshHadamardTernaryQuadraticRigidity`: improves Theorem 1 of Alman (`arXiv:2608.06592`,
    August 2026: `R_{H_n}^{𝔽₃}(⌊n² / 80⌋) > 2 ^ (2 * n) / 100` for `n ≥ 2000`) to
    `⌊n² / 16⌋` at `1%` corruption for all `n ≥ 14`, `⌊n² / 15⌋` at `1%` corruption for all
    `n ≥ 22`, `⌊n² / 32⌋` at `5%` corruption for all `n ≥ 23`, `⌊n² / 135⌋` at `8%` corruption for
    all `n ≥ 527`, and `⌊c(δ) * n²⌋` across the entire subcritical regime
    `δ ∈ (0, (2 - √3) / 3)`.
  - `SignedColumnPhaseMethodCriticalCollapse`: proves that every nontrivial additive character
    `ψ : ZMod 3 → ℂ` is algebraically locked to `Re ψ(±1) = -1 / 2` and `(Im ψ(±1))² = 3 / 4`, that
    the unrelaxed overlap moments satisfy
    `𝔼_{β ∈ Ω} |⟨p_α, p_β⟩| ^ s ≥ (3 / 4) ^ (k * s) / (2 ^ n - 1)` for all `1 ≤ k ≤ n` and all
    `s : ℕ` (both odd and even), and that the unrelaxed Lemma 2 `TT*` bound collapses strictly
    below `2 ^ n` (`r < (log₃ 2) * n = O(log N)`) for every `δ ∈ [(2 - √3) / 3, 2 / 3]` and every
    choice of `(k, s)`.
* **Open next questions**:
  - `ValiantMatrixRigidityConjectureOverTernaryField`: existence of a family of `2 ^ n × 2 ^ n`
    matrices over `𝔽₃` achieving Valiant's circuit-lower-bound rigidity threshold
    `R_{M_n}^{𝔽₃}(r) > N ^ (1 + 1 / q)` at rank `r = Ω(N / log N)`.
  - `WalshHadamardSuperquadraticLogRankRigidity`: superquadratic-logarithmic rigidity
    `R_{H_n}^{𝔽₃}(ω(n²)) > δ * 2 ^ (2 * n)` for the Walsh–Hadamard transform over `𝔽₃` at constant
    error fraction `δ > 0` (Alman, `arXiv:2608.06592`, Section 1).
  - `WalshHadamardSupercriticalTernaryQuadraticRigidity`: quadratic-logarithmic rigidity
    `R_{H_n}^{𝔽₃}(⌊c * n²⌋) > δ * 2 ^ (2 * n)` above the signed-column phase-transition barrier
    `(2 - √3) / 3 < δ < 2 / 3`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.ValiantMatrixRigidity

/-! ## Open frontier questions -/

/-- **Valiant's Matrix Rigidity Conjecture over `𝔽₃` (MFCS 1977):**
Do there exist an integer exponent parameter `q ≥ 1`, a positive rank constant `c > 0`, a dimension
threshold `N_min : ℕ`, and a family of `2 ^ n × 2 ^ n` matrices `M_n` over `𝔽₃ = ZMod 3` such that
for all `n ≥ N_min` and every target rank `r` with `(r : ℝ) * (n : ℝ) ≤ c * (2 : ℝ) ^ n`, at least
`N ^ (1 + 1 / q)` entries (`N = 2 ^ n`) must be modified to drop the rank of `M_n` to `r`? -/
@[open_question, search_keys "Valiant matrix rigidity" "superlinear circuit lower bound" "logarithmic depth linear circuit" "matrix rigidity F3"]
def ValiantMatrixRigidityConjectureOverTernaryField : Prop :=
  ∃ (q : ℕ) (c : ℝ) (N_min : ℕ) (M : ∀ n : ℕ, Matrix (BoolCube n) (BoolCube n) (ZMod 3)),
    1 ≤ q ∧ 0 < c ∧
    ∀ n : ℕ, N_min ≤ n →
      ∀ r : ℕ, (r : ℝ) * (n : ℝ) ≤ c * (2 : ℝ) ^ n →
        ((2 : ℝ) ^ ((q + 1) * n)) < ((matrixRigidity (M n) r : ℝ) ^ q)

/-- **Superquadratic-Logarithmic Walsh–Hadamard Rigidity Question over `𝔽₃` (Alman 2026):**
Does there exist a constant error fraction `δ > 0` such that for every quadratic multiplier
`K : ℕ`, `R_{H_n}^{𝔽₃}(K * n²) > δ * 2 ^ (2 * n)` for all sufficiently large `n` (i.e., `H_n`
over `𝔽₃` remains rigid against `δ`-fraction corruption at rank `ω((log N)²)` where `N = 2 ^ n`)? -/
@[open_question, search_keys "Walsh-Hadamard matrix rigidity" "superlogarithmic rank matrix rigidity" "2608.06592" "superquadratic log rank"]
def WalshHadamardSuperquadraticLogRankRigidity : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ K : ℕ, ∃ N_min : ℕ,
      ∀ n : ℕ, N_min ≤ n →
        δ * (2 : ℝ) ^ (2 * n) <
          (matrixRigidity (walshHadamard (ZMod 3) n) (K * (n ^ (2 : ℕ))) : ℝ)

/-- **Supercritical Ternary Walsh–Hadamard Quadratic-Logarithmic Rigidity Question:**
Do there exist an error fraction `δ ∈ ((2 - √3) / 3, 2 / 3)`, a quadratic rank coefficient `c > 0`,
and a threshold `N_min : ℕ` such that `R_{H_n}^{𝔽₃}(⌊c * n²⌋) > δ * 2 ^ (2 * n)` for all
`n ≥ N_min`, extending quadratic-logarithmic rigidity of `H_n` past the signed-column phase
transition `δ_* = (2 - √3) / 3 ≈ 0.0893`? -/
@[open_question, search_keys "Walsh-Hadamard matrix rigidity" "2608.06592" "high error matrix rigidity" "ternary Hadamard rigidity"]
def WalshHadamardSupercriticalTernaryQuadraticRigidity : Prop :=
  ∃ (δ c : ℝ) (N_min : ℕ),
    (2 - Real.sqrt 3) / 3 < δ ∧ δ < 2 / 3 ∧ 0 < c ∧
    ∀ n : ℕ, N_min ≤ n →
      δ * (2 : ℝ) ^ (2 * n) <
        (matrixRigidity (walshHadamard (ZMod 3) n) (Nat.floor (c * ((n : ℝ) ^ (2 : ℕ)))) : ℝ)

/-! ## Settled questions -/

/-- **Valiant's Bit-Projection Linear-Circuit Wire-Cut Rigidity Reduction (MFCS 1977):**
For every field `F`, every fan-in-`Δ` (`1 ≤ Δ`), depth-`2 ^ L` (`1 ≤ L`) acyclic linear circuit
`C` computing `M : Matrix (Fin outDim) (Fin inDim) F`, and every cut parameter `k ≤ L`,
`matrixRigidity M ((k * C.wireCount) / L) ≤ outDim * Δ ^ (2 ^ (L - k))`; contrapositively,
`outDim * Δ ^ (2 ^ (L - k)) < matrixRigidity M r` implies `r < (k * C.wireCount) / L`. -/
@[open_question, search_keys "Valiant matrix rigidity" "Graph-theoretic arguments in low-level complexity" "linear circuit wire cut" "MFCS 1977"]
def ValiantLinearCircuitRigidityReduction : Prop :=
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

/-- Unconditional pure-kernel proof of `ValiantLinearCircuitRigidityReduction`. -/
theorem valiantLinearCircuitRigidityReduction_proved :
    ValiantLinearCircuitRigidityReduction := by
  intro F _ _ inDim outDim gateDim Δ L k r M C level hΔpos hL hk hmat hΔ hdepth
  refine ⟨?_, ?_⟩
  · rw [← hmat]
    exact valiant_linearCircuit_rigidity_bound C hΔpos hΔ hL hk hdepth
  · intro hrig
    exact valiant_circuit_lower_bound_of_matrixRigidity M hΔpos hL hk hrig C hmat hΔ hdepth

/-- **Alman–Williams Universal Sublinear-Rank Non-Rigidity of Walsh–Hadamard (STOC 2017):**
For every field `F` (characteristic zero or arbitrary prime characteristic) and every exponent
precision `q ≥ 1`, there exist `m ≥ 1`, `0 < ρ < 1`, and `C > 0` such that for every `n : ℕ`,
`walshHadamard F n` admits a rank-`r` approximation `L` with row sparsity `s` satisfying
`matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s`, `r ^ m ≤ C * ρ ^ n * (2 ^ n) ^ m`, and
`s ^ q ≤ C * 2 ^ n`. -/
@[open_question, search_keys "Probabilistic rank and matrix rigidity" "Alman Williams Walsh-Hadamard" "1611.05558" "Hadamard not rigid"]
def AlmanWilliamsWalshHadamardSublinearNonRigidity : Prop :=
  ∀ (F : Type) [Field F] [DecidableEq F] (q : ℕ), 1 ≤ q →
    ∃ (m : ℕ) (ρ C : ℝ),
      1 ≤ m ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧
      ∀ n : ℕ, ∃ (r s : ℕ) (L : Matrix (BoolCube n) (BoolCube n) F),
        L.rank ≤ r ∧
        HasRowSparsityLe s (walshHadamard F n - L) ∧
        matrixRigidity (walshHadamard F n) r ≤ 2 ^ n * s ∧
        (r : ℝ) ^ m ≤ C * ρ ^ n * ((2 : ℝ) ^ n) ^ m ∧
        (s : ℝ) ^ q ≤ C * (2 : ℝ) ^ n

/-- Unconditional pure-kernel proof of `AlmanWilliamsWalshHadamardSublinearNonRigidity`. -/
theorem almanWilliamsWalshHadamardSublinearNonRigidity_proved :
    AlmanWilliamsWalshHadamardSublinearNonRigidity :=
  fun F _ _ q hq => almanWilliams_walshHadamard_sublinear_nonrigidity F q hq

/-- **Improved Quadratic-Logarithmic Walsh–Hadamard Rigidity Bounds over `𝔽₃`:**
Over `𝔽₃ = ZMod 3`, the `2 ^ n × 2 ^ n` Walsh–Hadamard matrix `H_n` satisfies:
1. `2 ^ (2 * n) / 100 < R_{H_n}^{𝔽₃}(⌊n² / 16⌋)` for all `n ≥ 14`;
2. `2 ^ (2 * n) / 100 < R_{H_n}^{𝔽₃}(⌊n² / 15⌋)` for all `n ≥ 22`;
3. `2 ^ (2 * n) / 20 < R_{H_n}^{𝔽₃}(⌊n² / 32⌋)` for all `n ≥ 23`;
4. `(2 * 2 ^ (2 * n)) / 25 < R_{H_n}^{𝔽₃}(⌊n² / 135⌋)` for all `n ≥ 527`;
5. for every `δ ∈ (0, (2 - √3) / 3)`, `δ * 2 ^ (2 * n) < R_{H_n}^{𝔽₃}(⌊c * n²⌋)` for some `c > 0`
   and all sufficiently large `n`
(strictly improving Alman, `arXiv:2608.06592`, August 2026: `⌊n² / 80⌋` at `1%` for `n ≥ 2000`). -/
@[open_question, search_keys "Superlogarithmic-Rank Matrix Rigidity for the Walsh-Hadamard Transform" "2608.06592" "Josh Alman Walsh-Hadamard F3" "quadratic logarithmic rigidity"]
def ImprovedWalshHadamardTernaryQuadraticRigidity : Prop :=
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

/-- Unconditional pure-kernel proof of `ImprovedWalshHadamardTernaryQuadraticRigidity`. -/
theorem improvedWalshHadamardTernaryQuadraticRigidity_proved :
    ImprovedWalshHadamardTernaryQuadraticRigidity :=
  ⟨fun _ hn => walshHadamard_ternary_rigidity_onePercent_div_sixteen hn,
   fun _ hn => walshHadamard_ternary_rigidity_onePercent_div_fifteen hn,
   fun _ hn => walshHadamard_ternary_rigidity_fivePercent_div_thirtyTwo hn,
   fun _ hn => walshHadamard_ternary_rigidity_eightPercent_div_hundredThirtyFive hn,
   fun _ hpos hlt => walshHadamard_ternary_quadratic_rigidity_below_critical_threshold hpos hlt⟩

/-- **Exact Phase-Transition Collapse of Alman's Signed-Column Phase Method at `δ_* = (2 - √3) / 3`:**
Every nontrivial additive character `ψ : ZMod 3 → ℂ` satisfies `Re ψ(±1) = -1 / 2` and
`(Im ψ(±1))² = 3 / 4`; for every `n`, every probe sparsity `1 ≤ k ≤ n`, every moment exponent
`s : ℕ` (odd or even), and every `α ∈ probeDomain n k`, the unrelaxed overlap moment satisfies
`((3 / 4) ^ (k * s)) / (2 ^ n - 1) ≤ 𝔼_{β ∈ probeDomain n k} [|⟨p_α, p_β⟩| ^ s]`; and consequently
for every `δ ∈ [(2 - √3) / 3, 2 / 3]`, the unrelaxed Lemma 2 `TT*` bound satisfies
`((1 - (3 / 2) * δ) ^ (2 * k * s)) / 𝔼_β [|⟨p_α, p_β⟩| ^ s] < 2 ^ n` (`r < (log₃ 2) * n`). -/
@[open_question, search_keys "Walsh-Hadamard matrix rigidity" "2608.06592" "signed column phase method barrier" "ternary character phase transition"]
def SignedColumnPhaseMethodCriticalCollapse : Prop :=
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

/-- Unconditional pure-kernel proof of `SignedColumnPhaseMethodCriticalCollapse`. -/
theorem signedColumnPhaseMethodCriticalCollapse_proved :
    SignedColumnPhaseMethodCriticalCollapse :=
  ⟨fun ψ hz hadd hne => nontrivial_ternary_character_re_im_locked ψ hz hadd hne,
   fun _ _ s _ hk hkn hα => diagonal_fourier_overlap_moment_ge hk hkn s hα,
   fun _ _ s _ _ hk hkn hα hge hle =>
     signed_column_phase_method_collapses_at_critical_threshold hk hkn s hα hge hle⟩

end TruthMines.ValiantMatrixRigidity

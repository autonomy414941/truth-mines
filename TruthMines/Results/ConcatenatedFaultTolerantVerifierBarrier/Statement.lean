module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement

/-!
# Quantitative Spectral-Gap and Decision-Soundness Barrier for Encoded `ABN24` CSS Verifiers

This file specifies a unified, concatenation-level-parameterized barrier theorem for the
shifted-EPR injective-PEPS circuit-to-Hamiltonian mapping of Anshu, Breuckmann, and Nguyen
(`ABN24`, STOC 2024, `arXiv:2309.16475v2`) on an explicit shared-skeleton family of `1`-locally
initialized `2`-qubit unitary concatenated-CSS circuits with classical output decision observables
and per-check kernel-exact norm-`1` local check rescalings.

## External Problem Context & Exact Regime Calibration

1. **`ABN24` Theorems 4.3 & 4.16 and Open Question 1 (`arXiv:2309.16475v2` §§1, 2.5, 4, 6, 8):**
   - `ABN24` Theorem 4.3 (p. 13) proves that for depth `D = O(log n)` and `δ = O(D^{-0.51})`, any
     state with parent energy density `≤ δ^{200 D} / (D + 1)` is `(1/10)`-close
     in trace distance on the output column to a `(400 δ^2 D)`-noisy mixed state
     (`adv_{400 δ^2 D}(W)`, `Definition 4.2`), and Theorem 4.16 (p. 24) proves an unnormalized
     parent spectral-gap lower bound `γ ≥ δ^{16(D + 1)} / poly(n D)` for `2`-qubit circuits
     (giving `γ ≥ exp(-O(κ D log D))` under a two-sided polynomial injectivity schedule
     `c₀ D^{-κ} ≤ δ(D) ≤ C₀ D^{-κ}`).
   - `ABN24` Section 1 (pp. 2–3, Table 1) and Section 8, Open Question 1 (pp. 38–39), pose for
     general depth-`D` circuits whether states with **energy density `1 / poly(D)`** (optionally
     augmented with the Section 8 bulk high-Pauli-weight penalty `H^low`) encode adversarially
     noisy executions at rate `1 / poly(D)`.
2. **Comparison with `ABN24SuperpolynomialBarrier` (`#1786`), `BNZ26`, `BGV26`, and `GJ26`:**
   - `TruthMines.Results.ABN24SuperpolynomialBarrier` (`#1786`) constructed witness-free (`a = 2^D`)
     unencoded GHZ fan-out trees (`X`-distance `1`, no CSS error correction, no classical output
     decision Hamiltonian `H_out`, and no norm-`1` check rescaling).
   - Here we construct an explicit shared-skeleton YES/NO family of `1`-locally initialized
     intra-block `2`-qubit unitary circuits on `n = 2^D` wires parameterized by **any** admissible
     concatenation schedule `L : ℕ → ℕ` (`1 ≤ L(D)`, `29 · L(D) + 6 < D`), using concatenated
     `[[9, 1, 3]]` Shor CSS codes `macroShorCode (L D)` of **exact** two-sided minimum distance
     `dCode(D) = 3^{L(D)}`, block width `M(D) = 2^{6 L(D) + 4}`, transversal non-Clifford
     controlled magic-reflection witness coupling (`¬ IsTwoQubitClifford`, which distinguishes
     orthogonal magic eigenstates on `YES` and cancels via `U^2 = I` across two consecutive layers
     on `NO`, so this explicit circuit family does not cover general `ABN24` §6 witness verifiers
     with non-cancelling NO checks or mid-circuit syndrome extraction), and zero-ancilla `MAJ_3`
     coherent decoding onto two normalized classical output rejection Hamiltonians: the `1`-local
     wire average `abnOutSingleBitReject` (`(1 / R) ∑_b |0⟩⟨0|_{accWire b}`) and the `3^{L(D)}`-local
     block-majority average `abnOutBlockMajReject`.
   - `IsKernelNormOneRescaled` (`0 ≤ Hresc ≤ I` and `ker(Hresc) = ker(H)`) models replacing each
     individual ungrouped `ABN24` check `H` by any kernel-preserving positive contraction—bounded
     above by its norm-`1` orthogonal support projector `Proj(Im(H))`, removing `ABN24`'s `O(δ^8)`
     prefactor. Note that Bafna–Nguyen–Zhang (`BNZ26`, FOCS 2026, `arXiv:2610.04952`, §8.2
     Eqs. 109–113, pp. 98–99) additionally group tensor-network checks by graph vertices and edges
     and replace the product perturbation by grouped `Q_v, Q_e`, which is not covered by per-check
     `ABN24` rescaling alone.
   - Breuckmann–Golowich–Vazirani (`BGV26`, FOCS 2026, `arXiv:2608.16857v2`, Theorem 1.1) achieve
     cumulative adversarial fault tolerance at rate `2^{-O(√(log N))}` via jointly encoded
     high-rate subsystem product codes, and Gay–Granha Jeronimo (`GJ26`, `arXiv:2612.29299v1`,
     Dec 2026, §1.4) achieve constant-fraction **per-layer** adversarial tolerance at space
     overhead `1 + ε` assuming encoded inputs, ideal final decoding, uncharged noiseless classical
     computation, and sequential depth `ε^{-O(1)}(L + t)`; both step outside `O(log n)`-depth
     `1`-locally initialized block-decomposed pure `2`-qubit unitary circuits.
3. **Separation of Matched-Rate Output-Soundness vs. Macroscopic Spectral-Gap Regimes:**
   - **Matched-rate polylog-overhead output-soundness regime (`L(D) = ⌈(α / 6) log₂ D⌉` with
     `0 < α < 2κ - 1`, e.g. `δ(D) = D^{-1}` and `0 < α < 1`):** `M(D) = Θ(D^α) = polylog(n)`
     satisfies `400 δ(D)^2 D ≤ c_FT / M(D)` for all `D ≥ D_α`, so the guaranteed adversarial
     rejection covers `ABN24` Theorem 4.3's exact `(400 δ(D)^2 D)`-noisy mixed-state budget
     (`> 9 / 10` on both `accWire` and `repWire`, `traceDistance > 9 / 10`), while `Ψ_no(D)` flips
     `abnHOutSingleBit < 1 / 20` and `abnHOutBlockMaj ≤ exp(-c_exp · 3^{L(D)} · log D)` at parent
     and rescaled-parent energy density `≤ exp(-c_exp · L(D) · log D) = exp(-Ω(α (log D)^2))`.
     (If additionally `δ(D) ≥ c₀ D^{-κ}` for a fixed `c₀ > 0`, then `α > 2κ - 1` permits
     flipping all `R(D)` output `accWire`s at the final timestep. No such converse follows
     merely from the one-sided upper bound on `δ(D)`.)
   - **Sub-polynomial and macroscopic spectral-gap regimes (`L(D) = ⌊D / (32 √(log₂ D))⌋` and
     `L(D) = ⌊D / 32⌋`):** These schedules do not guarantee the matched `ABN24` `400 δ^2 D` global noise
     rate under the one-sided hypothesis, but drive the **unnormalized** parent and rescaled-parent Rayleigh quotients on
     `Ψ_no(D) ⊥ ker(abnHParent false)` (with an explicit orthonormal family of `2^{R(D) · 27^{L(D)}}` NO ground states) down to `exp(-Ω(D √(log D)))` and
     `exp(-Ω(D log D))` respectively—matching `ABN24` Theorem 4.16's `exp(-O(κ D log D))` lower
     bound up to exponent constants whenever `c₀ D^{-κ} ≤ δ(D) ≤ C₀ D^{-κ}` (`c₀ > 0`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Symplectic CSS Codes Encoding One Logical Qubit -/

/-- Binary modulo-2 inner product `u · v ∈ Fin 2` of two bitstrings on `ι`. -/
def mod2Dot {ι : Type*} [Fintype ι] (u v : Qubits ι) : Fin 2 :=
  ∑ i : ι, u i * v i

/-- Hamming weight `|{i : u i ≠ 0}|` of a bitstring `u : Qubits ι`. -/
def hammingWeight {ι : Type*} [Fintype ι] (u : Qubits ι) : ℕ :=
  (Finset.univ.filter fun i : ι => u i ≠ 0).card

/-- A `[[m, 1]]` Calderbank–Shor–Steane (CSS) quantum error-correcting code specified by its
`X`-stabilizer subspace `CXperp ⊆ 𝔽₂^m`, `Z`-stabilizer subspace `CZperp ⊆ 𝔽₂^m`, and anticommuting
logical representatives `xBar, zBar ∈ 𝔽₂^m` (`ABN24` §3.2.1, p. 12). -/
structure CSSOneLogicalCode (m : ℕ) where
  CXperp : Finset (Qubits (Fin m))
  CZperp : Finset (Qubits (Fin m))
  hZeroX : (0 : Qubits (Fin m)) ∈ CXperp
  hAddX : ∀ u ∈ CXperp, ∀ v ∈ CXperp, u + v ∈ CXperp
  hZeroZ : (0 : Qubits (Fin m)) ∈ CZperp
  hAddZ : ∀ u ∈ CZperp, ∀ v ∈ CZperp, u + v ∈ CZperp
  hOrtho : ∀ u ∈ CXperp, ∀ v ∈ CZperp, mod2Dot u v = 0
  xBar : Qubits (Fin m)
  zBar : Qubits (Fin m)
  hxBar_in_CZ : ∀ v ∈ CZperp, mod2Dot xBar v = 0
  hxBar_not_CXperp : xBar ∉ CXperp
  hzBar_in_CX : ∀ u ∈ CXperp, mod2Dot u zBar = 0
  hzBar_not_CZperp : zBar ∉ CZperp
  hAnticomm : mod2Dot xBar zBar = 1
  hOneLogical : ∀ c : Qubits (Fin m),
    (∀ v ∈ CZperp, mod2Dot c v = 0) → (c ∈ CXperp ∨ c + xBar ∈ CXperp)

/-- Exact two-sided CSS code distance `d` (`min(d_X, d_Z) ≥ d`):
every non-trivial `X`-logical operator `c ∈ C_Z \ C_X^⊥` has Hamming weight `≥ d`, and every
non-trivial `Z`-logical operator `w ∈ C_X \ C_Z^⊥` has Hamming weight `≥ d`. -/
def HasTwoSidedCSSDistance {m : ℕ} (C : CSSOneLogicalCode m) (d : ℕ) : Prop :=
  (∀ c : Qubits (Fin m),
    (∀ v ∈ C.CZperp, mod2Dot c v = 0) → c ∉ C.CXperp → d ≤ hammingWeight c) ∧
  (∀ w : Qubits (Fin m),
    (∀ u ∈ C.CXperp, mod2Dot u w = 0) → w ∉ C.CZperp → d ≤ hammingWeight w)

/-- Normalized CSS logical `|0_L⟩ = |C_X^⊥|^{-1/2} ∑_{y ∈ C_X^⊥} |y⟩`. -/
def cssLogicalZero {m : ℕ} (C : CSSOneLogicalCode m) : Qubits (Fin m) → ℂ :=
  fun y => if y ∈ C.CXperp then (((Real.sqrt (C.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Normalized CSS logical `|1_L⟩ = |C_X^⊥|^{-1/2} ∑_{y + x̄_L ∈ C_X^⊥} |y⟩`. -/
def cssLogicalOne {m : ℕ} (C : CSSOneLogicalCode m) : Qubits (Fin m) → ℂ :=
  fun y => if y + C.xBar ∈ C.CXperp then (((Real.sqrt (C.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) else 0

/-- Dual-basis CSS logical states `|+_L⟩ = (|0_L⟩ + |1_L⟩)/√2` (`b = 0`) and
`|-_L⟩ = (|0_L⟩ - |1_L⟩)/√2` (`b = 1`). -/
def cssLogicalPhase {m : ℕ} (C : CSSOneLogicalCode m) (b : Fin 2) : Qubits (Fin m) → ℂ :=
  fun y =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (cssLogicalZero C y + (if b = 0 then (1 : ℂ) else (-1 : ℂ)) * cssLogicalOne C y)

/-! ## 2. Block-Encoded Circuit Slices, Non-Clifford Gate Predicate, and Check Rescalings -/

/-- Tensor-product embedding `⨂_{b : Fin R} |ψ_b⟩_{dataWire b} ⊗ |0⟩_{rest}` of `R` `m`-qubit states
onto pairwise-disjoint wire blocks inside an `n`-qubit register `ABNOut n`. -/
def embedBlockProductState {n R m : ℕ} (dataWire : Fin R → Fin m → Fin n)
    (blockVec : Fin R → (Qubits (Fin m) → ℂ)) : ABNOut n → ℂ :=
  fun x =>
    if ∀ w : Fin n, (∀ (b : Fin R) (i : Fin m), w ≠ dataWire b i) → x w = 0 then
      ∏ b : Fin R, blockVec b (fun i => x (dataWire b i))
    else 0

/-- Joint tensor-product embedding `⨂_b |ψ_b⟩_{dataWire b} ⊗ ⨂_b |ω_b⟩_{witWire b} ⊗ |0⟩_{anc}`
embedding `R` `m`-qubit CSS pointer states and `R` `m`-qubit quantum witness states with all
remaining ancilla wires initialized to `|0⟩`. -/
def embedBlockDataWitnessState {n R m : ℕ}
    (dataWire witWire : Fin R → Fin m → Fin n)
    (dataVec witVec : Fin R → (Qubits (Fin m) → ℂ)) : ABNOut n → ℂ :=
  fun x =>
    if ∀ w : Fin n,
        (∀ (b : Fin R) (i : Fin m), w ≠ dataWire b i ∧ w ≠ witWire b i) → x w = 0 then
      (∏ b : Fin R, dataVec b (fun i => x (dataWire b i))) *
        (∏ b : Fin R, witVec b (fun i => x (witWire b i)))
    else 0

/-- Computational basis ket `|y⟩` on `ABNOut n`. -/
def abnBasisKet {n : ℕ} (y : ABNOut n) : ABNOut n → ℂ :=
  fun x => if x = y then 1 else 0

/-- Two-qubit Pauli tensor matrix `p₁ ⊗ p₂` on `Fin 2 × Fin 2`. -/
def twoQubitPauliMat (p₁ p₂ : SinglePauli) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => (p₁.mat a.1 b.1) * (p₂.mat a.2 b.2)

/-- Standard `2`-qubit Clifford group membership predicate: conjugation by `U` maps every `2`-qubit
Pauli `p₁ ⊗ p₂` into `U(1) · (q₁ ⊗ q₂)`. -/
def IsTwoQubitClifford (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  ∀ p₁ p₂ : SinglePauli,
    ∃ (q₁ q₂ : SinglePauli) (c : ℂ),
      ‖c‖ = 1 ∧ U * twoQubitPauliMat p₁ p₂ * Uᴴ = c • twoQubitPauliMat q₁ q₂

/-- Unitary matrix of a single `n`-qubit layer `L` of `2`-qubit gates. -/
def abnLayerUnitary {n : ℕ} (L : List (ABNTwoQubitGate n)) :
    Matrix (ABNOut n) (ABNOut n) ℂ :=
  (L.map abnGateUnitary).prod

/-- Noiseless unitary evolution across `len` consecutive circuit layers starting at layer `s`. -/
def abnCircuitRangeApply {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n)) :
    ℕ → ℕ → (ABNOut n → ℂ) → (ABNOut n → ℂ)
  | _, 0, ξ => ξ
  | s, len + 1, ξ =>
      let prev := abnCircuitRangeApply layers s len ξ
      if h : s + len < D then
        abnLayerUnitary (layers ⟨s + len, h⟩) *ᵥ prev
      else prev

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

/-- Single-wire `|1⟩⟨1|` initialization penalty `Λ_{0, j} (|1⟩⟨1|_{A_{0, j}} ⊗ I) Λ_{0, j}` inside
`abnHIn` (`ABN24` Definition 2.2, p. 7). -/
def abnSingleInTerm {n D : ℕ} (hD : 0 < D) (j : Fin n) (δ : ℝ) : ABNMat n D :=
  let ℓ0 : Fin D := ⟨0, hD⟩
  let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
  abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ

/-- Per-check kernel-exact norm-`1` Hermitian PSD rescaling (`0 ≤ Hresc ≤ I` and
`ker(Hresc) = ker(H)`): models replacing each individual ungrouped `ABN24` check `H` of
`abnHParent` by any kernel-preserving positive contraction—bounded above by its orthogonal range
projector `Proj(Im(H))`—removing `ABN24`'s `O(δ^8)` prefactor while preserving the exact
frustration-free ground-space kernel `ker(Hresc) = ker(H)` and excluding trivial zero checks
(distinct from `BNZ26` §8.2 Eqs. 109–113, which additionally group checks and perturbations by
graph vertices and edges). -/
def IsKernelNormOneRescaled {ι : Type} [Fintype ι]
    (H Hresc : Matrix ι ι ℂ) : Prop :=
  Hrescᴴ = Hresc ∧
  (∀ Φ : ι → ℂ, 0 ≤ expVal Hresc Φ ∧ expVal Hresc Φ ≤ ∑ x : ι, ‖Φ x‖ ^ 2) ∧
  (∀ Φ : ι → ℂ, H *ᵥ Φ = 0 ↔ Hresc *ᵥ Φ = 0)

/-- Total parent Hamiltonian assembled from arbitrary kernel-exact norm-`1` rescaled initialization
and gate-propagation checks. -/
def abnRescaledHParent {n D : ℕ} (a : ℕ) (layers : Fin D → List (ABNTwoQubitGate n))
    (hInResc : Fin n → ABNMat n D)
    (hGateResc : Fin D → ABNTwoQubitGate n → ABNMat n D) : ABNMat n D :=
  (∑ j : Fin n, if j.1 < a then hInResc j else 0) +
    ∑ ℓ : Fin D, ((layers ℓ).map fun g => hGateResc ℓ g).sum

/-! ## 3. Main Theorem Statement -/

/-- **Unified Quantitative Energy-Density and Spectral-Gap Barrier for Encoded `ABN24` CSS
Circuits Across All Concatenation Schedules `L(D)` (Including Matched-Rate `0 < α < 2κ - 1`):**

For every `C₀ > 0`, every `κ > 1 / 2`, and every injectivity schedule `0 < δ(D) ≤ C₀ · D^{-κ}`
(`D ≥ 1`), there exist constants `c_FT > 0`, `c_exp > 0`, and a depth cutoff `D₁ ≥ 2` such that:
- **(Matched-Rate Polylog Schedule Witness):** for every `0 < α < 2κ - 1` (e.g. `δ(D) = D^{-1}` and
  `0 < α < 1`), there exists an admissible schedule `L_α : ℕ → ℕ` and cutoff `D_α ≥ D₁` with
  `D^α ≤ 2^{6 L_α(D)}` and `400 δ(D)^2 D ≤ c_FT / 2^{6 L_α(D) + 4}` for all `D ≥ D_α`; and
- **(Uniform Level-Parameterized Barrier):** for **every** schedule `L : ℕ → ℕ` satisfying
  `1 ≤ L(D)` and `29 · L(D) + 6 < D` (`D ≥ D₁`), there exist ancilla counts `a D < 2 ^ D`, block
  counts `R D` and widths `M D = 2 ^ (6 * L D + 4)` (`R D * M D = 2 ^ D`), CSS code lengths
  `m D = 27 ^ (L D)`, exact two-sided CSS distances `dCode D = r D = 3 ^ (L D)` (with an explicit
  minimum-weight logical representative `xMin`), a shared-skeleton YES/NO `2`-qubit unitary CSS
  circuit family `verifierLayers`, `[[m D, 1, dCode D]]` CSS codes `code D`, disjoint wire
  embeddings `(blockWire D, dataWire D, witWire D, repWire D, accWire D)`, orthogonal YES ground
  states `(Ψgs_yes_acc D, Ψgs_yes_rej D)`, a `2^{R D · m D}`-indexed orthonormal NO ground-state
  family `Ψgs_no D`, and normalized NO excited states `Ψ_no D` satisfying for all `D ≥ D₁`:
1. **Exact Two-Sided Distance `3^{L(D)}`, Exact Term Count, and Populated-Witness Circuit Action:**
   `HasTwoSidedCSSDistance (code D) (3 ^ (L D))` together with a weight-`3^{L(D)}` logical
   representative `xMin`, `abnTermCount = a D + D * 2^(D - 1)`, wire-partitioning intra-block
   `2`-qubit unitaries identical on `true` and `false` outside `ℓMem + 2` (`ℓMem = 6 * L D + 1`),
   transversal non-Clifford (`¬ IsTwoQubitClifford`) witness coupling at `ℓMem + 1`, exact prefix
   `|+_L⟩` preparation (`0 .. ℓMem`), and exact suffix `|±_L(z_b)⟩` coherent decoding onto
   `accWire` and `repWire` across all populated witness basis states (`ℓMem + 3 .. D`).
2. **Orthogonal YES Magic States, `2^{R D · m D}`-Dimensional Orthonormal NO Ground Space, and
   Matched-Rate `(400 δ(D)^2 D)` / `(c_FT / M(D))` Adversarial NO Rejection:**
   - `Ψgs_yes_acc D` and `Ψgs_yes_rej D` are orthogonal zero-energy ground states of
     `abnHParent true`; `Ψgs_yes_acc D` is accepted (`< 1/20` on `accWire`,
     `≤ exp(-c_exp · 3^{L(D)} · log D)` on `repWire`) and `Ψgs_yes_rej D` is rejected (`> 9/10`).
   - On `inst = false`, `Ψgs_no D` provides `2^{R D · m D}` pairwise-orthogonal unit zero-energy
     ground states of `abnHParent false`; every unit vector in `ker(abnHParent false)` is rejected
     (`> 9/10`), **every** `(c_FT / M(D))`-noisy mixed state—and, whenever
     `400 δ(D)^2 D ≤ c_FT / M(D)`, **every** `(400 δ(D)^2 D)`-noisy mixed state matching `ABN24`
     Theorem 4.3—is rejected (`> 9/10` on both `accWire` and `repWire`, `traceDistance > 9/10`),
     and every unit vector in `ABN24PerBlockAdvSubspace` (`≤ (dCode D - 1) / 2` spacetime faults
     per block across arbitrary entangled witnesses) has exact rejection expectation `1`.
3. **Strict Kernel Orthogonality, Bulk Bell Law, and Quantitative Unnormalized & Term-Normalized
   `exp(-c_exp · L(D) · log D)` Collapse Under Both `abnHParent` and Per-Check Norm-`1` Rescalings:**
   `Ψ_no D` is strictly orthogonal to `ker(abnHParent false)` (and to `ker(abnRescaledHParent)`),
   obeys the exact i.i.d. bulk Bell distribution (`abnHLow ≤ (8 / 9)^τ` whenever
   `6 δ(D)^2 |A| ≤ τ`), flips `abnHOutSingleBit < 1/20` and
   `abnHOutBlockMaj ≤ exp(-c_exp · 3^{L(D)} · log D)`, and bounds both the unnormalized expectation
   (`≤ abnTermCount · exp(-c_exp · L(D) · log D)`) and the term-normalized energy density
   (`≤ exp(-c_exp · L(D) · log D)`) of `abnHParent false` and of every `IsKernelNormOneRescaled`
   parent Hamiltonian `abnRescaledHParent`. -/
def Claim.abn24_fault_tolerant_verifier_soundness_barrier : Prop :=
  ∀ (C₀ κ : ℝ), 0 < C₀ → (1 / 2 : ℝ) < κ →
    ∀ (δ : ℕ → ℝ),
      (∀ D : ℕ, 1 ≤ D → 0 < δ D ∧ δ D ≤ C₀ * (D : ℝ) ^ (-κ)) →
      ∃ (c_FT c_exp : ℝ) (D₁ : ℕ),
        0 < c_FT ∧ 0 < c_exp ∧ 2 ≤ D₁ ∧
        (∀ α : ℝ, 0 < α → α < 2 * κ - 1 →
          ∃ (L_α : ℕ → ℕ) (D_α : ℕ),
            D₁ ≤ D_α ∧
            ∀ D : ℕ, D_α ≤ D →
              1 ≤ L_α D ∧
              29 * L_α D + 6 < D ∧
              (D : ℝ) ^ α ≤ ((2 ^ (6 * L_α D) : ℕ) : ℝ) ∧
              400 * (δ D) ^ 2 * (D : ℝ) ≤ c_FT / ((2 ^ (6 * L_α D + 4) : ℕ) : ℝ)) ∧
        ∀ (L : ℕ → ℕ),
          (∀ D : ℕ, D₁ ≤ D → 1 ≤ L D ∧ 29 * L D + 6 < D) →
          ∃ (a R M m r dCode : ℕ → ℕ)
            (verifierLayers : Bool → ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)))
            (code : ∀ D : ℕ, CSSOneLogicalCode (m D))
            (blockWire : ∀ D : ℕ, Fin (R D) → Fin (M D) → Fin (2 ^ D))
            (dataWire witWire : ∀ D : ℕ, Fin (R D) → Fin (m D) → Fin (2 ^ D))
            (repWire : ∀ D : ℕ, Fin (R D) → Fin (r D) → Fin (2 ^ D))
            (accWire : ∀ D : ℕ, Fin (R D) → Fin (2 ^ D))
            (Ψgs_yes_acc Ψgs_yes_rej Ψ_no : ∀ D : ℕ, ABNVec (2 ^ D) D)
            (Ψgs_no : ∀ D : ℕ, (Fin (R D) → Qubits (Fin (m D))) → ABNVec (2 ^ D) D),
            ∀ D : ℕ, D₁ ≤ D →
              ∃ (hD : 0 < D) (hℓMem : (6 * L D + 1) + 3 < D) (hΨ_no : IsUnitVec (Ψ_no D)),
                let ℓMem : Fin D :=
                  ⟨6 * L D + 1, Nat.lt_trans (Nat.lt_add_of_pos_right (by decide)) hℓMem⟩
                M D = 2 ^ (6 * L D + 4) ∧
                R D * M D = 2 ^ D ∧
                0 < R D ∧
                m D = 27 ^ (L D) ∧
                r D = 3 ^ (L D) ∧
                dCode D = 3 ^ (L D) ∧
                a D < 2 ^ D ∧
                2 ^ D - a D = R D * m D ∧
                abnTermCount (a D) (verifierLayers false D) = a D + D * 2 ^ (D - 1) ∧
                HasTwoSidedCSSDistance (code D) (dCode D) ∧
                (∃ xMin : Qubits (Fin (m D)),
                  (∀ v ∈ (code D).CZperp, mod2Dot xMin v = 0) ∧
                  xMin ∉ (code D).CXperp ∧
                  hammingWeight xMin = dCode D) ∧
                Function.Bijective (Function.uncurry (blockWire D)) ∧
                Function.Injective (Function.uncurry (dataWire D)) ∧
                Function.Injective (Function.uncurry (witWire D)) ∧
                Function.Injective (Function.uncurry (repWire D)) ∧
                Function.Injective (accWire D) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  (dataWire D b i).1 < a D ∧ ∃ w : Fin (M D), dataWire D b i = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  a D ≤ (witWire D b i).1 ∧ ∃ w : Fin (M D), witWire D b i = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (r D)),
                  (repWire D b i).1 < a D ∧ ∃ w : Fin (M D), repWire D b i = blockWire D b w) ∧
                (∀ b : Fin (R D),
                  (accWire D b).1 < a D ∧ ∃ w : Fin (M D), accWire D b = blockWire D b w) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)) (j : Fin (r D)),
                  dataWire D b i ≠ repWire D b j) ∧
                (∀ (inst : Bool) (ℓ : Fin D), IsWirePartitionLayer (verifierLayers inst D ℓ)) ∧
                (∀ (inst : Bool) (ℓ : Fin D),
                  ∀ g ∈ verifierLayers inst D ℓ,
                    ∃ (b : Fin (R D)) (w₁ w₂ : Fin (M D)),
                      g.j₁ = blockWire D b w₁ ∧ g.j₂ = blockWire D b w₂) ∧
                (∀ ℓ : Fin D, ℓ.1 ≠ ℓMem.1 + 2 →
                  verifierLayers true D ℓ = verifierLayers false D ℓ) ∧
                (∀ g ∈ verifierLayers false D ℓMem, g.U = 1) ∧
                (∀ (inst : Bool),
                  ∀ g ∈ verifierLayers inst D ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1) ∧
                (∀ (b : Fin (R D)) (i : Fin (m D)),
                  ∃ g ∈ verifierLayers false D
                      ⟨ℓMem.1 + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hℓMem)⟩,
                    ((g.j₁ = dataWire D b i ∧ g.j₂ = witWire D b i) ∨
                     (g.j₁ = witWire D b i ∧ g.j₂ = dataWire D b i)) ∧
                    ¬ IsTwoQubitClifford g.U) ∧
                (∀ witVec : Fin (R D) → (Qubits (Fin (m D)) → ℂ),
                  abnCircuitRangeApply (verifierLayers false D) 0 ℓMem.1
                      (embedBlockDataWitnessState (dataWire D) (witWire D)
                        (fun _ => abnBasisKet 0) witVec) =
                    embedBlockDataWitnessState (dataWire D) (witWire D)
                      (fun _ => cssLogicalPhase (code D) 0) witVec) ∧
                (∀ (z : Fin (R D) → Fin 2) (witBasis : Fin (R D) → Qubits (Fin (m D))),
                  ∃ y : ABNOut (2 ^ D),
                    abnCircuitRangeApply (verifierLayers false D) (ℓMem.1 + 3) (D - (ℓMem.1 + 3))
                        (embedBlockDataWitnessState (dataWire D) (witWire D)
                          (fun b => cssLogicalPhase (code D) (z b))
                          (fun b w => if w = witBasis b then 1 else 0)) =
                      abnBasisKet y ∧
                    (∀ b : Fin (R D), y (accWire D b) = z b) ∧
                    (∀ (b : Fin (R D)) (i : Fin (r D)), y (repWire D b i) = z b) ∧
                    (∀ (b : Fin (R D)) (i : Fin (m D)), y (witWire D b i) = witBasis b i)) ∧
                (∀ inst : Bool,
                  (abnHParent hD (a D) (verifierLayers inst D) (δ D))ᴴ =
                    abnHParent hD (a D) (verifierLayers inst D) (δ D) ∧
                  ∀ Φ : ABNVec (2 ^ D) D,
                    0 ≤ expVal (abnHParent hD (a D) (verifierLayers inst D) (δ D)) Φ) ∧
                IsUnitVec (Ψgs_yes_acc D) ∧
                IsUnitVec (Ψgs_yes_rej D) ∧
                star (Ψgs_yes_acc D) ⬝ᵥ (Ψgs_yes_rej D) = 0 ∧
                expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
                  (Ψgs_yes_acc D) = 0 ∧
                expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
                  (Ψgs_yes_rej D) = 0 ∧
                expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_acc D) < (1 / 20 : ℝ) ∧
                expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_acc D) ≤
                  Real.exp (-c_exp * ((3 ^ (L D) : ℕ) : ℝ) * Real.log (D : ℝ)) ∧
                (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_rej D) ∧
                (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_rej D) ∧
                (∀ w : Fin (R D) → Qubits (Fin (m D)),
                  IsUnitVec (Ψgs_no D w) ∧
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψgs_no D w) = 0) ∧
                (∀ w₁ w₂ : Fin (R D) → Qubits (Fin (m D)),
                  w₁ ≠ w₂ → star (Ψgs_no D w₁) ⬝ᵥ (Ψgs_no D w₂) = 0) ∧
                (∀ Φ : ABNVec (2 ^ D) D,
                  IsUnitVec Φ →
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) Φ = 0 →
                  (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) Φ ∧
                  (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) Φ) ∧
                (∀ Φ : ABNVec (2 ^ D) D,
                  expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) Φ = 0 →
                  star Φ ⬝ᵥ Ψ_no D = 0) ∧
                (∀ (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel),
                  expVal (abnRegionBellProj A P) (Ψ_no D) =
                    ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                      (1 + 3 * (δ D) ^ 2) ^ A.card ∧
                  expVal (abnRegionBellProj A P) (Ψgs_yes_acc D) =
                    ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                      (1 + 3 * (δ D) ^ 2) ^ A.card) ∧
                (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                  expVal (abnHLow regions τ) (Ψ_no D) =
                    expVal (abnHLow regions τ) (Ψgs_yes_acc D) ∧
                  ((∀ A ∈ regions, 6 * (δ D) ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
                    0 ≤ expVal (abnHLow regions τ) (Ψ_no D) ∧
                    expVal (abnHLow regions τ) (Ψ_no D) ≤ (8 / 9 : ℝ) ^ τ)) ∧
                (∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
                  IsABN24NoisyMixed (verifierLayers false D) (a D)
                    (c_FT / (M D : ℝ)) ρ →
                  (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
                  (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
                  (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ_no) ρ) ∧
                (400 * (δ D) ^ 2 * (D : ℝ) ≤ c_FT / (M D : ℝ) →
                  ∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
                    IsABN24NoisyMixed (verifierLayers false D) (a D)
                      (400 * (δ D) ^ 2 * (D : ℝ)) ρ →
                    (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
                    (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
                    (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ_no) ρ) ∧
                (∀ v : ABNOut (2 ^ D) → ℂ,
                  IsUnitVec v →
                  v ∈ ABN24PerBlockAdvSubspace (verifierLayers false D) (a D) (blockWire D)
                    ((dCode D - 1) / 2) →
                  expVal (abnOutBlockMajReject (repWire D)) v = 1) ∧
                expVal (abnHOutSingleBit (accWire D)) (Ψ_no D) < (1 / 20 : ℝ) ∧
                expVal (abnHOutBlockMaj (repWire D)) (Ψ_no D) ≤
                  Real.exp (-c_exp * ((3 ^ (L D) : ℕ) : ℝ) * Real.log (D : ℝ)) ∧
                expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψ_no D) ≤
                  (abnTermCount (a D) (verifierLayers false D) : ℝ) *
                    Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψ_no D) /
                  (abnTermCount (a D) (verifierLayers false D) : ℝ) ≤
                  Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                (∀ (hInResc : Fin (2 ^ D) → ABNMat (2 ^ D) D)
                   (hGateResc : Fin D → ABNTwoQubitGate (2 ^ D) → ABNMat (2 ^ D) D),
                  (∀ j : Fin (2 ^ D), j.1 < a D →
                    IsKernelNormOneRescaled (abnSingleInTerm hD j (δ D)) (hInResc j)) →
                  (∀ (ℓ : Fin D) (g : ABNTwoQubitGate (2 ^ D)),
                    g ∈ verifierLayers false D ℓ →
                    IsKernelNormOneRescaled (abnGatePropTerm ℓ g (δ D)) (hGateResc ℓ g)) →
                  (∀ Φ : ABNVec (2 ^ D) D,
                    expVal
                      (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc) Φ = 0 →
                    star Φ ⬝ᵥ Ψ_no D = 0) ∧
                  0 ≤ expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) ∧
                  expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) ≤
                    (abnTermCount (a D) (verifierLayers false D) : ℝ) *
                      Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)) ∧
                  expVal
                    (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                    (Ψ_no D) /
                    (abnTermCount (a D) (verifierLayers false D) : ℝ) ≤
                    Real.exp (-c_exp * (L D : ℝ) * Real.log (D : ℝ)))

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

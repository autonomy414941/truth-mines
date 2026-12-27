module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement

/-!
# Asymptotically Tight Spectral-Gap and Decision-Soundness Collapse for Fault-Tolerant `ABN24` Verifiers

This package resolves in the negative both the `1 / poly(D)` spectral-soundness conjecture of
Anurag Anshu, Nikolas P. Breuckmann, and Quynh T. Nguyen, *Circuit-to-Hamiltonian from tensor
networks and fault tolerance* (STOC 2024, `arXiv:2309.16475v2`, Section 1 Table 1 & pp. 2–3,
Theorems 4.3 & 4.16, Section 6.1–6.2 Eqs. 53, 56 & Claim 6.1, and Section 8 Open Question 1
pp. 38–39) and the `1 / N^{o(1)}` adversarial-fault-tolerance quantum-PCP soundness program of
Nikolas P. Breuckmann, Louis Golowich, and Umesh Vazirani, *Fault-Tolerant Quantum Computation with
Adversarial Errors* (FOCS 2026, `arXiv:2608.16857v2`, Section 1.2 pp. 5–6) for fault-tolerantly
compiled CSS verifier circuits prepared from `1`-local `|0⟩` ancilla initializations.

Whereas `TruthMines.Results.ABN24SuperpolynomialBarrier` (`#1786`) established a circuit-independent
output-marginal barrier on witness-free (`a = 2^D`) unencoded GHZ fan-out trees (`X`-distance `1`,
block size `poly(D) = polylog(n)`, zero error correction, no classical acceptance readout, and
energy decay `2^{-Θ((log D)^2)} = 1 / N^{o(1)}` that remained compatible with `BGV26`'s
`≥ 1 / N^{o(1)}` target), this package constructs a shared-skeleton YES/NO family of genuine
non-Clifford quantum-witness-verifying fault-tolerant CSS circuits `verifierLayers : Bool → ...`
built exclusively from intra-block wire-partitioning `2`-qubit unitary gates (`IsWirePartitionLayer`,
zero non-local classical oracle gates) over `a(D) < 2^D` ancilla `|0⟩` wires and
`n_w(D) = 2^D - a(D)` unconstrained quantum witness wires that:

1. Encode `R(D)` parallel Hadamard-test pointer blocks at an intermediate memory slice `ℓMem` into
   macroscopic `[[m(D), 1, dCode(D)]]` concatenated `[[9, 1, 3]]` Shor CSS codes with **both**
   `X`-distance and `Z`-distance growing **exponentially in circuit depth / polynomially in system
   width** (`dCode(D) ≥ c_dist · (2^D)^{β₀}`), couple every CSS pointer wire transversally at layer
   `ℓMem + 1` to its dedicated quantum witness wire via an explicit non-Clifford `2`-qubit gate
   (`¬ IsTwoQubitClifford g.U`), and coherently decode `|+_L⟩ ↦ |0⟩` (reject) and `|-_L⟩ ↦ |1⟩`
   (accept) onto both `1`-local physical decision wires (`accWire`) and `r(D)`-wire decoded
   repetition blocks (`repWire`, `ABN24` §6.2 Eq. 56);
2. On the YES instance (`inst = true`), accept a valid non-Clifford magic quantum witness ground
   state `Ψgs_yes_acc D` (`< 1 / 20` on `accWire` and `< c₁ · (2^D)^{-c}` on `repWire`) while
   rejecting an orthogonal witness ground state `Ψgs_yes_rej D` (`> 9 / 10`);
3. On the NO instance (`inst = false`, identical to `true` at every layer `ℓ ≠ ℓMem + 2`), reject
   **every** unit state across the entire `2^{n_w(D)}`-dimensional parent ground space
   `ker(abnHParent false)` (`> 9 / 10`), reject **every** global `(c_FT · (2^D)^{-α₀})`-noisy mixed
   state (`0 < α₀ < 1`, tolerating `Ω((2^D)^{1 - α₀})` global adversarial corruptions across
   arbitrary entangled witnesses), and deterministically reject (`expVal = 1`) **every** per-block
   `< dCode(D) / 2` coherent space-time Pauli fault superposition across all `D + 1` timesteps; yet
4. Admit an explicit normalized mid-circuit coset-decoded cut-sign excited state `Ψ_no D` **strictly
   orthogonal to the entire `2^{n_w(D)}`-dimensional NO ground space `ker(abnHParent false)`** that
   preserves the **exact** full-spacetime i.i.d. bulk Bell distribution across all regions `A`
   (yielding exact `H^low` equality), flips all `R(D)` classical decisions from reject (`> 9 / 10`)
   to accept (`< 1 / 20` on `accWire` and `< c₁ · (2^D)^{-c}` on `repWire`), and collapses **even
   the unnormalized parent energy** `⟨Ψ_no D | abnHParent false | Ψ_no D⟩ < c₁ · (2^D)^{-c}` faster
   than every inverse polynomial in the exponential system size `2^D` — matching `ABN24` Theorems
   4.3 and 4.16 (`e^{-Ω(D log D)}`) up to constants in the exponent.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.FaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Binary `[[m, 1, d]]` CSS Quantum Error-Correcting Codes with Two-Sided Distance -/

/-- Hamming weight `|{i : x_i ≠ 0}|` of an `m`-bit binary word `x : Qubits (Fin m)`. -/
def hammingWeight {m : ℕ} (x : Qubits (Fin m)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => x i ≠ 0).card

/-- Symplectic / `𝔽₂` inner product `∑ᵢ xᵢ yᵢ ∈ Fin 2` of two `m`-bit words. -/
def mod2Dot {m : ℕ} (x y : Qubits (Fin m)) : Fin 2 :=
  ∑ i : Fin m, x i * y i

/-- Faithful binary `[[m, 1]]` Calderbank–Shor–Steane (CSS) code specification (`ABN24` §3.2 & §6.2;
`BGV26` §2.1.2, p. 8): two mutually orthogonal `𝔽₂`-linear stabilizer subspaces
`CXperp, CZperp ⊆ 𝔽₂^m` together with anticommuting logical operators `xBar ∈ C_Z \ C_X^⊥` and
`zBar ∈ C_X \ C_Z^⊥` spanning the unique logical qubit (`C_Z = C_X^⊥ ⊔ (C_X^⊥ + xBar)`). -/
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
    (∀ v ∈ CZperp, mod2Dot c v = 0) → c ∈ CXperp ∨ c + xBar ∈ CXperp

/-- Exact two-sided CSS quantum distance predicate `min(d_X, d_Z) ≥ d` (`BGV26` §2.1.2, p. 8):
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

/-! ## 2. Block-Encoded Circuit Slices, Non-Clifford Gate Predicate, and Fault Subspaces -/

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
`H_out^{(1),out} = (1 / R) ∑_{b : Fin R} |0⟩⟨0|_{accWire b}` (`ABN24` §6.1 Eq. 53 & §6.2 p. 35,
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
`H_out^{dec,out} = (1 / R) ∑_{b : Fin R} 1_{[2 · wt(x|_{repWire b}) < r]}` (`ABN24` §6.2 Eq. 56,
p. 34: each block `b` rejects iff a strict majority of its `r` decoded readout wires output `0`). -/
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

/-- Kernel-preserving norm-`1` Hermitian PSD check rescaling (`BNZ26` §8.2 Eqs. 15–19):
subsumes replacing each deformed local check `H` of `abnHParent` by the exact norm-`1` orthogonal
projector `Proj(Im(H))` onto its range (removing `ABN24`'s `O(δ^8)` prefactor while preserving the
frustration-free ground-space kernel `ker(H) ⊆ ker(Hresc)`). -/
def IsKernelNormOneRescaled {ι : Type} [Fintype ι]
    (H Hresc : Matrix ι ι ℂ) : Prop :=
  Hrescᴴ = Hresc ∧
  (∀ Φ : ι → ℂ, 0 ≤ expVal Hresc Φ ∧ expVal Hresc Φ ≤ ∑ x : ι, ‖Φ x‖ ^ 2) ∧
  (∀ Φ : ι → ℂ, H *ᵥ Φ = 0 → Hresc *ᵥ Φ = 0)

/-- Total unnormalized parent Hamiltonian assembled from arbitrary rescaled initialization and
gate-propagation checks (`BNZ26` §8.2 Eqs. 15–19). -/
def abnRescaledHParent {n D : ℕ} (a : ℕ) (layers : Fin D → List (ABNTwoQubitGate n))
    (hInResc : Fin n → ABNMat n D)
    (hGateResc : Fin D → ABNTwoQubitGate n → ABNMat n D) : ABNMat n D :=
  (∑ j : Fin n, if j.1 < a then hInResc j else 0) +
    ∑ ℓ : Fin D, ((layers ℓ).map fun g => hGateResc ℓ g).sum

/-! ## 3. Main Theorem Statement -/

/-- **Asymptotically Tight Spectral-Gap and Decision-Soundness Collapse for Fault-Tolerant `ABN24`
Verifiers:**
For every `C₀ > 0`, every `κ > 1 / 2`, and every injectivity schedule `0 < δ(D) ≤ C₀ · D^{-κ}`
(`D ≥ 1`), there exist exponents `0 < α₀ < 1` and `β₀ > 0`, constants `c_FT, c_dist > 0`, a depth
cutoff `D₁`, ancilla counts `a D < 2 ^ D` leaving `2 ^ D - a D = R D * m D` unconstrained quantum
witness wires, a shared-skeleton YES/NO family of intra-block wire-partitioning `2`-qubit unitary
verifier circuits `verifierLayers : Bool → ∀ D, Fin D → List (ABNTwoQubitGate (2 ^ D))`,
macroscopic `[[m D, 1, dCode D]]` CSS quantum error-correcting codes `code D` with two-sided
distance `dCode D ≥ c_dist · (2^D)^{β₀}` (polynomial in `n = 2^D`), intermediate memory slices
`ℓMem`, disjoint intra-block wire embeddings `(dataWire D, witWire D, repWire D, accWire D)`, YES
witness ground states `(Ψgs_yes_acc D, Ψgs_yes_rej D)`, and normalized NO mid-circuit excited
states `Ψ_no D` such that for all `D ≥ D₁`:
1. **Polynomial-in-`2^D` Two-Sided CSS Distance, Shared Non-Clifford Hadamard-Test Skeleton, and
   Coherent `2`-Qubit Unitary Decoding:**
   - `HasTwoSidedCSSDistance (code D) (dCode D)` with `c_dist * ((2 : ℝ) ^ D) ^ β₀ ≤ (dCode D : ℝ)`
     and odd repetition readout width `r D ≥ dCode D`;
   - `verifierLayers true D` and `verifierLayers false D` consist exclusively of intra-block
     wire-partitioning `2`-qubit gates, coincide on every layer `ℓ ≠ ℓMem + 2`, have identity gates
     at `ℓMem` and `D - 1`, and apply an explicit transversal non-Clifford `2`-qubit gate
     (`¬ IsTwoQubitClifford g.U`) coupling `(dataWire D b i, witWire D b i)` for every `(b, i)` at
     layer `ℓMem + 1`;
   - Prefix `0 .. ℓMem` prepares `|+_L⟩^{⊗ R D}` on `dataWire D` while preserving arbitrary witness
     product states on `witWire D`, and suffix `(ℓMem + 3) .. D` coherently decodes
     `⨂_b |±_L(z_b)⟩` onto both `accWire D b` and all `repWire D b i`;
2. **Global Parent PSD, Non-Clifford YES Witness Discrimination, and Full-Kernel NO Rejection:**
   - `abnHParent` is Hermitian and positive-semidefinite across the entire `(2D + 1) · 2^D`-qubit
     space for both `inst : Bool`;
   - On `inst = true` (YES), `Ψgs_yes_acc D` and `Ψgs_yes_rej D` lie in `ker(abnHParent true)`, with
     `Ψgs_yes_acc D` accepted (`< 1 / 20` on `accWire`, `< c₁ · (2^D)^{-c}` on `repWire`) and
     `Ψgs_yes_rej D` rejected (`> 9 / 10`);
   - On `inst = false` (NO), **every** unit vector `Φ ∈ ker(abnHParent false)` (across all
     `2^{R D * m D}` entangled quantum witnesses) is rejected (`> 9 / 10` on both `accWire` and
     `repWire`) and is **strictly orthogonal** to `Ψ_no D` (`star Φ ⬝ᵥ Ψ_no D = 0`);
   - Both `Ψ_no D` and `Ψgs_yes_acc D` obey the exact full-spacetime `ABN24` i.i.d. bulk Bell law
     on every region `A ⊆ Fin D × Fin (2^D)`, yielding exact `abnHLow` equality;
3. **Almost-Linear (`Ω((2^D)^{1 - α₀})`) Global & `< dCode / 2` Per-Block Fault Tolerance vs.
   Classical Decision Flip:**
   - Every `(c_FT · (2^D)^{-α₀})`-noisy mixed state `ρ` (`0 < α₀ < 1`) over arbitrary entangled
     witnesses is rejected (`> 9 / 10`) on both classical checks and has
     `traceDistance (abnOutputState hΨ_no) ρ > 9 / 10`;
   - Every unit vector in `ABN24PerBlockAdvSubspace` with `< dCode(D) / 2` space-time faults per
     block across `0 .. D` over arbitrary entangled witnesses has exact rejection expectation `1` on
     `abnOutBlockMajReject`;
   - `Ψ_no D` flips `abnHOutSingleBit` below `1 / 20`; and
4. **Asymptotically Tight Super-Inverse-Polynomial-in-`2^D` Collapse
   (`∀ c₁ > 0, ∀ c > 0, ∃ D₀ ≥ D₁, ∀ D ≥ D₀`):**
   - **Unnormalized** NO parent energy
     `expVal (abnHParent hD (2^D) (a D) (verifierLayers false D) (δ D)) (Ψ_no D) < c₁ * (2^D)^{-c}`,
   - NO block-decoded classical rejection energy
     `expVal (abnHOutBlockMaj (repWire D)) (Ψ_no D) < c₁ * (2^D)^{-c}`,
   - YES honest magic-witness block-decoded rejection defect
     `expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_acc D) < c₁ * (2^D)^{-c}`, and
   - `ABN24` §8 bulk penalty `0 ≤ expVal (abnHLow regions τ) (Ψ_no D) < c₁ * D^{-c}`
     (`6 δ(D)^2 |A| ≤ τ`, `D ≤ τ`). -/
def Claim.abn24_fault_tolerant_verifier_soundness_barrier : Prop :=
  ∀ (C₀ κ : ℝ), 0 < C₀ → (1 / 2 : ℝ) < κ →
    ∀ (δ : ℕ → ℝ),
      (∀ D : ℕ, 1 ≤ D → 0 < δ D ∧ δ D ≤ C₀ * (D : ℝ) ^ (-κ)) →
      ∃ (α₀ β₀ c_FT c_dist : ℝ) (D₁ : ℕ)
        (a R M m r dCode : ℕ → ℕ)
        (verifierLayers : Bool → ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)))
        (code : ∀ D : ℕ, CSSOneLogicalCode (m D))
        (blockWire : ∀ D : ℕ, Fin (R D) → Fin (M D) → Fin (2 ^ D))
        (dataWire witWire : ∀ D : ℕ, Fin (R D) → Fin (m D) → Fin (2 ^ D))
        (repWire : ∀ D : ℕ, Fin (R D) → Fin (r D) → Fin (2 ^ D))
        (accWire : ∀ D : ℕ, Fin (R D) → Fin (2 ^ D))
        (Ψgs_yes_acc Ψgs_yes_rej Ψ_no : ∀ D : ℕ, ABNVec (2 ^ D) D),
        0 < α₀ ∧ α₀ < 1 ∧ 0 < β₀ ∧ 0 < c_FT ∧ 0 < c_dist ∧
        (∀ D : ℕ, D₁ ≤ D →
          ∃ (hD : 0 < D) (ℓMem : Fin D) (hℓMem : ℓMem.1 + 3 < D) (hΨ_no : IsUnitVec (Ψ_no D)),
            a D < 2 ^ D ∧ 2 ^ D - a D = R D * m D ∧
            1 ≤ R D ∧ Odd (r D) ∧ dCode D ≤ r D ∧
            c_dist * ((2 : ℝ) ^ D) ^ β₀ ≤ (dCode D : ℝ) ∧
            HasTwoSidedCSSDistance (code D) (dCode D) ∧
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
            0 < ℓMem.1 ∧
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
              ∃ g ∈ verifierLayers false D ⟨ℓMem.1 + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hℓMem)⟩,
                ((g.j₁ = dataWire D b i ∧ g.j₂ = witWire D b i) ∨
                 (g.j₁ = witWire D b i ∧ g.j₂ = dataWire D b i)) ∧
                ¬ IsTwoQubitClifford g.U) ∧
            (∀ witVec : Fin (R D) → (Qubits (Fin (m D)) → ℂ),
              abnCircuitRangeApply (verifierLayers false D) 0 ℓMem.1
                  (embedBlockDataWitnessState (dataWire D) (witWire D)
                    (fun _ => abnBasisKet 0) witVec) =
                embedBlockDataWitnessState (dataWire D) (witWire D)
                  (fun _ => cssLogicalPhase (code D) 0) witVec) ∧
            (∀ z : Fin (R D) → Fin 2,
              ∃ y : ABNOut (2 ^ D),
                abnCircuitRangeApply (verifierLayers false D) (ℓMem.1 + 3) (D - (ℓMem.1 + 3))
                    (embedBlockProductState (dataWire D)
                      (fun b => cssLogicalPhase (code D) (z b))) =
                  abnBasisKet y ∧
                (∀ b : Fin (R D), y (accWire D b) = z b) ∧
                (∀ (b : Fin (R D)) (i : Fin (r D)), y (repWire D b i) = z b)) ∧
            (∀ inst : Bool,
              (abnHParent hD (a D) (verifierLayers inst D) (δ D))ᴴ =
                abnHParent hD (a D) (verifierLayers inst D) (δ D) ∧
              ∀ Φ : ABNVec (2 ^ D) D,
                0 ≤ expVal (abnHParent hD (a D) (verifierLayers inst D) (δ D)) Φ) ∧
            IsUnitVec (Ψgs_yes_acc D) ∧
            IsUnitVec (Ψgs_yes_rej D) ∧
            expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
              (Ψgs_yes_acc D) = 0 ∧
            expVal (abnHParent hD (a D) (verifierLayers true D) (δ D))
              (Ψgs_yes_rej D) = 0 ∧
            expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_acc D) < (1 / 20 : ℝ) ∧
            (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) (Ψgs_yes_rej D) ∧
            (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_rej D) ∧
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
                expVal (abnHLow regions τ) (Ψgs_yes_acc D)) ∧
            (∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
              IsABN24NoisyMixed (verifierLayers false D) (a D)
                (c_FT * ((2 : ℝ) ^ D) ^ (-α₀)) ρ →
              (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
              (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
              (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ_no) ρ) ∧
            (∀ v : ABNOut (2 ^ D) → ℂ,
              IsUnitVec v →
              v ∈ ABN24PerBlockAdvSubspace (verifierLayers false D) (a D) (blockWire D)
                ((dCode D - 1) / 2) →
              expVal (abnOutBlockMajReject (repWire D)) v = 1) ∧
            expVal (abnHOutSingleBit (accWire D)) (Ψ_no D) < (1 / 20 : ℝ)) ∧
        (∀ (c₁ c : ℝ), 0 < c₁ → 0 < c →
          ∃ D₀ : ℕ, D₁ ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
            ∀ hD : 0 < D,
              expVal (abnHParent hD (a D) (verifierLayers false D) (δ D)) (Ψ_no D) <
                c₁ * ((2 : ℝ) ^ D) ^ (-c) ∧
              (∀ (hInResc : Fin (2 ^ D) → ABNMat (2 ^ D) D)
                 (hGateResc : Fin D → ABNTwoQubitGate (2 ^ D) → ABNMat (2 ^ D) D),
                (∀ j : Fin (2 ^ D), j.1 < a D →
                  IsKernelNormOneRescaled (abnSingleInTerm hD j (δ D)) (hInResc j)) →
                (∀ (ℓ : Fin D) (g : ABNTwoQubitGate (2 ^ D)),
                  g ∈ verifierLayers false D ℓ →
                  IsKernelNormOneRescaled (abnGatePropTerm ℓ g (δ D)) (hGateResc ℓ g)) →
                0 ≤ expVal
                  (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                  (Ψ_no D) ∧
                expVal
                  (abnRescaledHParent (a D) (verifierLayers false D) hInResc hGateResc)
                  (Ψ_no D) < c₁ * ((2 : ℝ) ^ D) ^ (-c)) ∧
              expVal (abnHOutBlockMaj (repWire D)) (Ψ_no D) <
                c₁ * ((2 : ℝ) ^ D) ^ (-c) ∧
              expVal (abnHOutBlockMaj (repWire D)) (Ψgs_yes_acc D) <
                c₁ * ((2 : ℝ) ^ D) ^ (-c) ∧
              (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                (∀ A ∈ regions, 6 * (δ D) ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
                (D : ℝ) ≤ (τ : ℝ) →
                0 ≤ expVal (abnHLow regions τ) (Ψ_no D) ∧
                expVal (abnHLow regions τ) (Ψ_no D) < c₁ * (D : ℝ) ^ (-c)))

end

end TruthMines.Results.FaultTolerantVerifierBarrier

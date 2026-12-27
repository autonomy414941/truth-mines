module

public import Mathlib.InformationTheory.Hamming
public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement

/-!
# Super-Polynomial Energy-Density and Decision-Soundness Barrier for Fault-Tolerant `ABN24` Verifiers

This package gives a counterexample to a circuit-uniform `1 / poly(D)` energy-density to
output-soundness implication for the specified class of fault-tolerantly compiled CSS verifier circuits in the shifted-EPR tensor-network
circuit-to-Hamiltonian framework of Anurag Anshu, Nikolas P. Breuckmann, and Quynh T. Nguyen,
*Circuit-to-Hamiltonian from tensor networks and fault tolerance* (STOC 2024, `arXiv:2309.16475v2`,
Section 1 pp. 2–3, Theorem 4.16 p. 25, Section 6.1–6.2 Claim 6.1 & Theorem 6.6 pp. 30–34, and
Section 8 Open Question 1 pp. 38–39; highlighted as the central missing ingredient toward
super-inverse-polynomial quantum PCP promise gaps via adversarial fault tolerance in Nikolas P.
Breuckmann, Louis Golowich, and Umesh Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, FOCS 2026, `arXiv:2608.16857v2`, Section 1.2 pp. 5–6).

Whereas `TruthMines.Results.ABN24SuperpolynomialBarrier` (`#1786`) established a circuit-independent
output-marginal barrier using unencoded GHZ fan-out trees (`Z`-distance `1`, no error-correction or
classical decision readout, and no bound on the term-normalized parent spectral gap above `ker(H_parent)`), this
package constructs genuine fault-tolerantly compiled CSS verifier circuits `W_FT` built exclusively
from wire-partitioning `2`-qubit unitary gates (`IsWirePartitionLayer`) and `1`-local `|0⟩`
initializations (`a = 2^D`, zero non-local classical oracle gates) that:

1. Encode `R(D)` parallel verifier blocks at an intermediate memory slice `ℓ_mem(D)` into genuine
   `[[m(D), 1, d_code(D)]]` binary CSS quantum error-correcting codes with **both** `X`-distance and
   `Z`-distance growing polynomially in circuit depth (`d_code(D) ≥ c_dist · D^{β₀} → ∞`), and
   coherently decode logical `|+_L⟩ ↦ |0⟩` (reject) and `|-_L⟩ ↦ |1⟩` (accept) onto both `1`-local
   physical decision wires (via pure `2`-qubit unitary concatenated `MAJ_3` trees) and odd-length
   repetition-decoded classical readout blocks;
2. Reject the unique honest `H_parent` ground state `Ψgs D`, **every** global `(c_FT · D^{-α₀})`-noisy
   mixed state in `ABN24` Definition 4.2 (`c_FT · D^{-α₀} = 1 / polylog(n)` at `n = 2^D`), and
   **every** per-block `< d_code(D) / 2` coherent space-time Pauli fault superposition across all
   `D + 1` circuit timesteps; yet
3. Admit an explicit normalized mid-circuit coset cut-sign excited state `Ψ D` **strictly orthogonal
   to the entire ground space `ker(H_parent)`** (`∀ Φ, ⟨Φ | H_parent | Φ⟩ = 0 → ⟨Φ | Ψ D⟩ = 0`) that
   preserves the **exact** joint bulk Bell law across all `D` layers simultaneously (including
   regions straddling `ℓ_mem(D)`), flips the `1`-local classical decision wires from reject (`> 9/10`)
   to accept (`< 1/20`), and simultaneously collapses the term-normalized parent Rayleigh quotient
   `⟨Ψ D | H_parent | Ψ D⟩ / m_terms`, the Section 8 bulk penalty `⟨Ψ D | H^low | Ψ D⟩`, and the
   Section 6 block-decoded classical rejection penalty `⟨Ψ D | H_out^dec | Ψ D⟩` faster than every
   inverse power `c₁ · D^{-c}`.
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

/-- Mathlib Hamming norm `|{i : x_i ≠ 0}|` of an `m`-bit binary word `x : Qubits (Fin m)`. -/
def hammingWeight {m : ℕ} (x : Qubits (Fin m)) : ℕ :=
  hammingNorm x

/-- Mathlib `𝔽₂` dot product `∑ᵢ xᵢ yᵢ ∈ Fin 2` of two `m`-bit words. -/
def mod2Dot {m : ℕ} (x y : Qubits (Fin m)) : Fin 2 :=
  dotProduct x y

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

/-! ## 2. Block-Encoded Circuit Slices, Classical Output Checks, and Per-Block Fault Subspaces -/

/-- Tensor-product embedding `⨂_{b : Fin R} |ψ_b⟩_{dataWire b} ⊗ |0⟩_{anc}` of `R` `m`-qubit states
onto pairwise-disjoint wire blocks inside an `n`-qubit register `ABNOut n`. -/
def embedBlockProductState {n R m : ℕ} (dataWire : Fin R → Fin m → Fin n)
    (blockVec : Fin R → (Qubits (Fin m) → ℂ)) : ABNOut n → ℂ :=
  fun x =>
    if ∀ w : Fin n, (∀ (b : Fin R) (i : Fin m), w ≠ dataWire b i) → x w = 0 then
      ∏ b : Fin R, blockVec b (fun i => x (dataWire b i))
    else 0

/-- Computational basis ket `|y⟩` on `ABNOut n`. -/
def abnBasisKet {n : ℕ} (y : ABNOut n) : ABNOut n → ℂ :=
  fun x => if x = y then 1 else 0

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
`H_out^{dec,out} = (1 / R) ∑_{b : Fin R} 1_{[2 · wt(x|_{repWire b}) < r]}` (a decoded classical archive observable, not the encoded-error projector of `ABN24` §6.2;
each block `b` rejects iff a strict majority of its `r` decoded readout wires output `0`). -/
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

/-- Project-defined coherent per-block space-time adversarial subspace across all `D + 1` timesteps: linear span of
all noisy executions `E_D W_{D-1} ... E_1 W_0 E_0 |0^n⟩` where an adversary injects up to `t_blk`
arbitrary Pauli faults **inside every block `b : Fin R` simultaneously** across `0 ≤ ℓ ≤ D`. -/
def ABN24PerBlockAdvSubspace {n D R M : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (blockWire : Fin R → Fin M → Fin n) (t_blk : ℕ) :
    Submodule ℂ (ABNOut n → ℂ) :=
  Submodule.span ℂ
    {v : ABNOut n → ℂ |
      ∃ (E : Fin (D + 1) → (Fin n → SinglePauli)) (ξ : ABNOut n → ℂ),
        (∀ b : Fin R,
          (∑ ℓ : Fin (D + 1),
            (Finset.univ.filter fun w : Fin M => E ℓ (blockWire b w) ≠ SinglePauli.I).card) ≤
              t_blk) ∧
        ABNInitValid n ξ ∧
        v = abnNoisyCircuitApply D layers E ξ}

/-- Project-defined coherent per-block preparation-and-memory adversarial subspace: linear span of all executions
where an adversary injects up to `t_mem` arbitrary Pauli faults (`X`, `Y`, `Z`) **inside every
block `b : Fin R` simultaneously** at any timesteps `0 ≤ ℓ ≤ ℓMem + 1` through preparation and
storage across the encoded memory slice, followed by coherent unitary decoding onto `accWire`. -/
def ABN24MemoryPerBlockAdvSubspace {n D R M : ℕ} (layers : Fin D → List (ABNTwoQubitGate n))
    (blockWire : Fin R → Fin M → Fin n) (ℓMem : ℕ) (t_mem : ℕ) :
    Submodule ℂ (ABNOut n → ℂ) :=
  Submodule.span ℂ
    {v : ABNOut n → ℂ |
      ∃ (E : Fin (D + 1) → (Fin n → SinglePauli)) (ξ : ABNOut n → ℂ),
        (∀ (ℓ : Fin (D + 1)) (w : Fin n), ℓMem + 1 < ℓ.1 → E ℓ w = SinglePauli.I) ∧
        (∀ b : Fin R,
          (∑ ℓ : Fin (D + 1),
            (Finset.univ.filter fun w : Fin M => E ℓ (blockWire b w) ≠ SinglePauli.I).card) ≤
              t_mem) ∧
        ABNInitValid n ξ ∧
        v = abnNoisyCircuitApply D layers E ξ}

/-! ## 3. Main Theorem Statement -/

/-- **Super-Polynomial Energy-Density and Decision-Soundness Barrier for Fault-Tolerant `ABN24`
Verifiers:**
For every `C₀ > 0`, every `κ > 1 / 2`, and every injectivity schedule `0 < δ(D) ≤ C₀ · D^{-κ}`
(`D ≥ 1`), there exist positive exponents and constants `α₀, β₀, c_FT, c_dist > 0`, a depth cutoff
`D₁`, and a single family of wire-partitioning `2`-qubit unitary verifier circuits `layers D` on
`n = 2^D` wires (`a = 2^D` inputs initialized to `|0⟩`), block partitions `blockWire D` into
`R D ≥ 1` blocks of width `M D`, binary `[[m D, 1, dCode D]]` CSS quantum error-correcting codes
`code D` with two-sided distance `dCode D ≥ c_dist · D^{β₀}`, intermediate memory slices `ℓMem D`,
CSS data / repetition-archive / `1`-local decision wire embeddings (the decision wire may reuse a data leader)
`(dataWire D, repWire D, accWire D)`, unique shifted-EPR ground states `Ψgs D`, and normalized
mid-circuit excited states `Ψ D` such that for all `D ≥ D₁`:
1. **Genuine Two-Sided CSS Encoding & Coherent `2`-Qubit Unitary Decoding:**
   - `code D` satisfies `HasTwoSidedCSSDistance (code D) (dCode D)` with
     `c_dist * (D : ℝ) ^ β₀ ≤ (dCode D : ℝ)` and odd repetition width `r D ≥ dCode D`;
   - Every layer `ℓ : Fin D` satisfies `IsWirePartitionLayer (layers D ℓ)`, and both the memory
     slice `ℓMem D` (`0 < (ℓMem D).1`, `(ℓMem D).1 + 1 < D`) and final layer `D - 1` consist of
     identity gates (`g.U = 1`);
   - Prefix evolution `0 .. ℓMem D` from `|0^{2^D}⟩` prepares `|+_L⟩^{⊗ R D} ⊗ |0⟩_{anc}` on
     `dataWire D`, and suffix evolution `(ℓMem D + 1) .. D` coherently decodes
     `⨂_b |±_L(z_b)⟩_{dataWire D b} ⊗ |0⟩_{anc}` for every `z : Fin (R D) → Fin 2` to a pure
     computational basis state `|y(z)⟩` with `y(z) (accWire D b) = z b` and
     `∀ i : Fin (r D), y(z) (repWire D b i) = z b`;
2. **Unique Ground Space, Exact Ground-Space Orthogonality, and Full-Spacetime Bulk Bell Law:**
   - `⟨Ψgs D | H_parent | Ψgs D⟩ = 0`, `0 ≤ ⟨Ψ D | H_parent | Ψ D⟩`, and **every** zero-energy
     vector `Φ` of `H_parent` lies in `ℂ · Ψgs D` and is **strictly orthogonal** to `Ψ D`
     (`star Φ ⬝ᵥ Ψ D = 0`);
   - Across **every** shifted-EPR region `A ⊆ Fin D × Fin (2^D)` (including regions straddling
     `ℓMem D`), both `Ψ D` and `Ψgs D` obey the exact `ABN24` i.i.d. labelled Bell distribution
     `δ(D)^{2 |P|} / (1 + 3 δ(D)^2)^{|A|}`, yielding exact `H^low` equality for all `(regions, τ)`;
3. **`1 / poly(D)` Global & Per-Block Fault-Tolerant Rejection vs. Classical Decision Flip:**
   - `Ψgs D` and **every** `(c_FT · D^{-α₀})`-noisy mixed state `ρ` in `ABN24` Definition 4.2 are
     rejected on both `1`-local (`> 9/10`) and block-majority (`> 9/10`) classical output checks
     and satisfy `traceDistance (abnOutputState hΨ) ρ > 9/10`;
   - Every unit vector in the per-block `< dCode(D) / 2` space-time Pauli fault subspace
     `ABN24PerBlockAdvSubspace` across all `D + 1` timesteps is rejected with exact expectation `1`
     on `abnOutBlockMajReject`;
   - `Ψ D` flips the `1`-local classical rejection expectation below `1 / 20`; and
4. **Simultaneous Super-Polynomial Collapse (`∀ c₁ > 0, ∀ c > 0, ∃ D₀ ≥ D₁, ∀ D ≥ D₀`):**
   - The term-normalized parent spectral-gap witness `⟨Ψ D | H_parent | Ψ D⟩ / abnTermCount`,
   - The `ABN24` §6.2 block-decoded classical rejection energy `⟨Ψ D | H_out^{dec} | Ψ D⟩`, and
   - Every `ABN24` §8 bulk penalty `⟨Ψ D | H^low | Ψ D⟩` (`6 δ(D)^2 |A| ≤ τ`, `D ≤ τ`)
   all collapse strictly below `c₁ · D^{-c}`. -/
def Claim.abn24_fault_tolerant_verifier_soundness_barrier : Prop :=
  ∀ (C₀ κ : ℝ), 0 < C₀ → (1 / 2 : ℝ) < κ →
    ∀ (δ : ℕ → ℝ),
      (∀ D : ℕ, 1 ≤ D → 0 < δ D ∧ δ D ≤ C₀ * (D : ℝ) ^ (-κ)) →
      ∃ (α₀ β₀ c_FT c_dist : ℝ) (D₁ : ℕ)
        (R M m r dCode dDec : ℕ → ℕ)
        (layers : ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)))
        (code : ∀ D : ℕ, CSSOneLogicalCode (m D))
        (blockWire : ∀ D : ℕ, Fin (R D) → Fin (M D) → Fin (2 ^ D))
        (dataWire : ∀ D : ℕ, Fin (R D) → Fin (m D) → Fin (2 ^ D))
        (repWire : ∀ D : ℕ, Fin (R D) → Fin (r D) → Fin (2 ^ D))
        (accWire : ∀ D : ℕ, Fin (R D) → Fin (2 ^ D))
        (Ψgs Ψ : ∀ D : ℕ, ABNVec (2 ^ D) D),
        0 < α₀ ∧ 0 < β₀ ∧ 0 < c_FT ∧ 0 < c_dist ∧
        (∀ D : ℕ, D₁ ≤ D →
          ∃ (hD : 0 < D) (ℓMem : Fin D) (hΨ : IsUnitVec (Ψ D)),
            1 ≤ R D ∧ Odd (r D) ∧ dCode D ≤ r D ∧
            c_dist * (D : ℝ) ^ β₀ ≤ (dCode D : ℝ) ∧
            c_dist * (D : ℝ) ^ β₀ ≤ (dDec D : ℝ) ∧
            HasTwoSidedCSSDistance (code D) (dCode D) ∧
            Function.Bijective (Function.uncurry (blockWire D)) ∧
            Function.Injective (Function.uncurry (dataWire D)) ∧
            Function.Injective (Function.uncurry (repWire D)) ∧
            Function.Injective (accWire D) ∧
            0 < ℓMem.1 ∧ ℓMem.1 + 1 < D ∧
            (∀ ℓ : Fin D, IsWirePartitionLayer (layers D ℓ)) ∧
            (∀ g ∈ layers D ℓMem, g.U = 1) ∧
            (∀ g ∈ layers D ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1) ∧
            abnCircuitRangeApply (layers D) 0 ℓMem.1 (abnBasisKet 0) =
              embedBlockProductState (dataWire D) (fun _ => cssLogicalPhase (code D) 0) ∧
            (∀ z : Fin (R D) → Fin 2,
              ∃ y : ABNOut (2 ^ D),
                abnCircuitRangeApply (layers D) (ℓMem.1 + 1) (D - (ℓMem.1 + 1))
                    (embedBlockProductState (dataWire D)
                      (fun b => cssLogicalPhase (code D) (z b))) =
                  abnBasisKet y ∧
                (∀ b : Fin (R D), y (accWire D b) = z b) ∧
                (∀ (b : Fin (R D)) (i : Fin (r D)), y (repWire D b i) = z b)) ∧
            IsUnitVec (Ψgs D) ∧
            expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψgs D) = 0 ∧
            0 ≤ expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψ D) ∧
            (∀ Φ : ABNVec (2 ^ D) D,
              expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) Φ = 0 →
              (∃ α : ℂ, Φ = α • Ψgs D) ∧ (star Φ ⬝ᵥ Ψ D = 0)) ∧
            (∀ (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel),
              expVal (abnRegionBellProj A P) (Ψ D) =
                ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                  (1 + 3 * (δ D) ^ 2) ^ A.card ∧
              expVal (abnRegionBellProj A P) (Ψgs D) =
                ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                  (1 + 3 * (δ D) ^ 2) ^ A.card) ∧
            (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
              expVal (abnHLow regions τ) (Ψ D) = expVal (abnHLow regions τ) (Ψgs D)) ∧
            (9 / 10 : ℝ) < expVal (abnHOutSingleBit (accWire D)) (Ψgs D) ∧
            (9 / 10 : ℝ) < expVal (abnHOutBlockMaj (repWire D)) (Ψgs D) ∧
            (∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
              IsABN24NoisyMixed (layers D) (2 ^ D) (c_FT * (D : ℝ) ^ (-α₀)) ρ →
              (9 / 10 : ℝ) < matExpVal (abnOutSingleBitReject (accWire D)) ρ ∧
              (9 / 10 : ℝ) < matExpVal (abnOutBlockMajReject (repWire D)) ρ ∧
              (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ) ρ) ∧
            (∀ v : ABNOut (2 ^ D) → ℂ,
              IsUnitVec v →
              v ∈ ABN24PerBlockAdvSubspace (layers D) (blockWire D) ((dCode D - 1) / 2) →
              expVal (abnOutBlockMajReject (repWire D)) v = 1) ∧
            (∀ v : ABNOut (2 ^ D) → ℂ,
              IsUnitVec v →
              v ∈ ABN24MemoryPerBlockAdvSubspace (layers D) (blockWire D) ℓMem.1 (dDec D) →
              expVal (abnOutSingleBitReject (accWire D)) v = 1) ∧
            expVal (abnHOutSingleBit (accWire D)) (Ψ D) < (1 / 20 : ℝ)) ∧
        (∀ (c₁ c : ℝ), 0 < c₁ → 0 < c →
          ∃ D₀ : ℕ, D₁ ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
            ∀ hD : 0 < D,
              expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψ D) /
                (abnTermCount (2 ^ D) (layers D) : ℝ) < c₁ * (D : ℝ) ^ (-c) ∧
              expVal (abnHOutBlockMaj (repWire D)) (Ψ D) < c₁ * (D : ℝ) ^ (-c) ∧
              (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                (∀ A ∈ regions, 6 * (δ D) ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
                (D : ℝ) ≤ (τ : ℝ) →
                0 ≤ expVal (abnHLow regions τ) (Ψ D) ∧
                expVal (abnHLow regions τ) (Ψ D) < c₁ * (D : ℝ) ^ (-c)))

end

end TruthMines.Results.FaultTolerantVerifierBarrier

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import TruthMines.Core.InformationTheory.Quantum.TraceDistance
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators

/-!
# Super-Polynomial Energy-Density Barrier for Circuit-Independent `ABN24` Soundness

This package proves an unconditional super-polynomial energy-density barrier for universal
(circuit-independent) spectral soundness of the shifted-EPR tensor-network circuit-to-Hamiltonian
construction `H_parent` (and its Section 8 low-Pauli-weight augmentation `H_parent + H^low`) of
Anurag Anshu, Nikolas P. Breuckmann, and Quynh T. Nguyen, *Circuit-to-Hamiltonian from tensor
networks and fault tolerance* (STOC 2024, `arXiv:2309.16475v2`, Section 2.5, Theorems 4.3–4.4, and Section 8,
bullet 1, pp. 38–39; see also Nikolas P. Breuckmann, Louis Golowich, and Umesh Vazirani,
*Fault-Tolerant Quantum Computation with Adversarial Errors*, FOCS 2026, `arXiv:2608.16857v2`,
Introduction / Section 1.2, pp. 5–6).

For every injectivity schedule with the one-sided bound `0 < δ(D) ≤ C₀ · D^{-κ}` with `κ > 1/2`
(including `ABN24` Theorem 4.3's `δ(D) = O(D^{-0.51})`) and **every** vanishing adversarial noise
schedule `ε : ℕ → ℝ` with `ε(D) → 0` as `D → ∞` (simultaneously subsuming Theorem 4.3's
`ε(D) = O(δ(D)^2 · D)` and Theorem 4.4's combinatorial-state noise rate `ε(D) = O(δ(D) · √D)`), we
construct a single family of wire-partitioning depth-`D` 2-qubit unitary circuits `layers D`
on `n = 2^D` wires (`D = log₂ n`, `a = n`, final layer `W_{D-1} = I` per `ABN24` Remark 4.9), the
canonical `ABN24` shifted-EPR ground states `Ψgs D`, and explicit normalized low-energy states
`Ψ D` such that:

1. `H_parent` is frustration-free (`⟨Ψgs D | H_parent | Ψgs D⟩ = 0`), while the term-normalized
   energy density `⟨Ψ D | H_parent | Ψ D⟩ / m_terms` decays **super-polynomially** (`< c₁ · D^{-c}`
   eventually for every `c₁ > 0, c > 0`). Section 2.5 already discusses CAT-state local
   indistinguishability; it does not give this all-inverse-powers conclusion;
2. Both `Ψ D` and `Ψgs D` induce the exact `ABN24` i.i.d. labelled bulk Bell-error distribution
   `δ(D)^{2 |P|} / (1 + 3 δ(D)^2)^{|A|}` on every shifted-EPR region `A`, achieving exact equality
   `⟨Ψ D | H^low | Ψ D⟩ = ⟨Ψgs D | H^low | Ψgs D⟩` for all `(regions, τ)` and super-polynomial
   decay `< c₁ · D^{-c}` across the `ABN24` Section 8 parameter regime (`6 δ(D)^2 |A| ≤ τ`,
   `D ≤ τ`); and
3. The output marginal `ψ_out = Tr_bulk(|Ψ D⟩⟨Ψ D|)` maintains trace distance `> 9/10` from every
   `ε(D)`-noisy mixed state in the exact Definition 4.2 coherent-superposition adversarial hull
   `adv_{ε(D)}(W_D)`.

Scope: the counterexample is an unencoded GHZ fan-out family for full quantum output marginals.
The averaged bulk penalty is bounded separately from the term-normalized parent expectation.
The proof explicitly constructs the honest ground state; the public claim does not assert its
uniqueness. The family may depend on the schedules, but not on the inverse-power target.
Neither the small-energy theorem of ABN24 (4.3) nor its combinatorial-state theorem (4.4) is
contradicted. The fault-tolerant compiled-verifier setting, control of a classical acceptance bit,
and the Quantum PCP conjecture are not settled.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

/-! ## 1. Multi-qubit registers, expectations, and Pauli error strings -/

/-- Bulk shifted-EPR basis of `ABN24` (`D` layers of `n` two-qubit shifted EPR locations). -/
abbrev ABNBulk (n D : ℕ) := Qubits (Fin D × Fin n × Fin 2)

/-- Output-column `n`-qubit computational basis of `ABN24`. -/
abbrev ABNOut (n : ℕ) := Qubits (Fin n)

/-- Full `(2D + 1)n`-qubit basis `ABNBulk n D × ABNOut n` of `ABN24`, compatible with
`TruthMines.Core`'s `partialTraceLeft` onto the output column `ABNOut n`. -/
abbrev ABNSystem (n D : ℕ) := ABNBulk n D × ABNOut n

/-- Matrix operator on the `(2D + 1)n`-qubit `ABN24` tensor network. -/
abbrev ABNMat (n D : ℕ) := Matrix (ABNSystem n D) (ABNSystem n D) ℂ

/-- Pure state vector on the `(2D + 1)n`-qubit `ABN24` tensor network. -/
abbrev ABNVec (n D : ℕ) := ABNSystem n D → ℂ

/-- Euclidean unit-norm predicate `∑ x, ‖ψ x‖^2 = 1`, matching `DensityMatrix.pureVec`. -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ x : ι, ‖ψ x‖ ^ 2 = 1

/-- Real quantum expectation value `Re ⟨ψ | H | ψ⟩`. -/
def expVal {ι : Type} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- Single-qubit Pauli basis `{I, X, Y, Z}` for Definition 4.1–4.2 circuit faults. -/
inductive SinglePauli : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- Explicit `2 × 2` complex matrix of a single-qubit Pauli operator. -/
def SinglePauli.mat : SinglePauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- Tensor-product Pauli string operator on `ABNOut n`. -/
def pauliStringOp {n : ℕ} (P : Fin n → SinglePauli) : Matrix (ABNOut n) (ABNOut n) ℂ :=
  Matrix.of fun x y => ∏ w : Fin n, (P w).mat (x w) (y w)

/-- Non-identity wire support `loc(E)` of an `n`-qubit Pauli error string (`ABN24` Def. 4.1). -/
def pauliSupport {n : ℕ} (P : Fin n → SinglePauli) : Finset (Fin n) :=
  Finset.univ.filter fun w => P w ≠ SinglePauli.I

/-! ## 2. Exact `ABN24` Shifted-EPR Parent Hamiltonian, Wire-Partition Circuits, and `H^low` -/

/-- The four real Bell labels `P = {I, X, XZ, Z}` of `ABN24` Section 2.1 (p. 5). -/
inductive ABNBellLabel : Type
  | bI | bX | bXZ | bZ
  deriving DecidableEq

instance : Fintype ABNBellLabel where
  elems := {.bI, .bX, .bXZ, .bZ}
  complete x := by cases x <;> simp

/-- Explicit 2-qubit Bell vector `|Φ_p⟩` (`p ∈ {I, X, XZ, Z}`). -/
def ABNBellLabel.vec (p : ABNBellLabel) (ab : Fin 2 × Fin 2) : ℂ :=
  let s : ℝ := ((Real.sqrt 2)⁻¹ : ℝ)
  match p, ab.1.1, ab.2.1 with
  | .bI,  0, 0 => (s : ℂ)
  | .bI,  1, 1 => (s : ℂ)
  | .bX,  0, 1 => (s : ℂ)
  | .bX,  1, 0 => (s : ℂ)
  | .bXZ, 0, 1 => -(s : ℂ)
  | .bXZ, 1, 0 => (s : ℂ)
  | .bZ,  0, 0 => (s : ℂ)
  | .bZ,  1, 1 => -(s : ℂ)
  | _,    _, _ => 0

/-- Projector `|Φ_p⟩⟨Φ_p|` acting on shifted EPR location `(ℓ, j)` in `ABNSystem n D`. -/
def abnBellProj {n D : ℕ} (ℓ : Fin D) (j : Fin n) (p : ABNBellLabel) : ABNMat n D :=
  Matrix.of fun x y =>
    if x.2 = y.2 ∧
       (∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2), (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h))
    then p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))
    else 0

/-- Local inverse deformation `Λ = δ |Φ_I⟩⟨Φ_I| + ∑_{p ≠ I} |Φ_p⟩⟨Φ_p|` at shifted EPR `(ℓ, j)`
(`ABN24` Definition 2.2, p. 7 & Eq. 11, p. 14). -/
def abnLambda {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) : ABNMat n D :=
  (δ : ℂ) • abnBellProj ℓ j .bI +
    (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ)

/-- Initialization penalty `H_in = ∑_{j < a} Λ_{0,j} (|1⟩⟨1|_{A_{0,j}} ⊗ I) Λ_{0,j}`
(`ABN24` Definition 2.2, p. 7). -/
def abnHIn {n D : ℕ} (hD : 0 < D) (a : ℕ) (δ : ℝ) : ABNMat n D :=
  let ℓ0 : Fin D := ⟨0, hD⟩
  ∑ j : Fin n,
    if j.1 < a then
      let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
      abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ
    else 0

/-- Two-qubit gate specification acting on distinct wires `(j₁, j₂)` in an `n`-qubit circuit layer
(`ABN24` Definition 2.2, p. 7 & Figure 4, p. 8). -/
structure ABNTwoQubitGate (n : ℕ) where
  j₁ : Fin n
  j₂ : Fin n
  hne : j₁ ≠ j₂
  U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- Non-degenerate wire-partition layer predicate: every gate in `L` is unitary, and every wire
`w : Fin n` is covered by **exactly one** 2-qubit gate in `L` (forbidding overlapping gates,
empty layers, and unrepresented idle wires; `ABN24` Figure 4). -/
def IsWirePartitionLayer {n : ℕ} (L : List (ABNTwoQubitGate n)) : Prop :=
  (∀ g ∈ L, g.U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) ∧
  (∀ w : Fin n, (L.filter fun g => w = g.j₁ ∨ w = g.j₂).length = 1)

/-- Logical `n`-qubit operator induced on `ABNOut n` by a 2-qubit gate `g`. -/
def abnGateUnitary {n : ℕ} (g : ABNTwoQubitGate n) : Matrix (ABNOut n) (ABNOut n) ℂ :=
  Matrix.of fun x y =>
    if ∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x w = y w
    then g.U (x g.j₁, x g.j₂) (y g.j₁, y g.j₂) else 0

/-- Propagation term `h_U` for 2-qubit gate `g` in layer `ℓ : Fin D` (`ABN24` Definition 2.2,
p. 7 & Figure 4, p. 8: 8-qubit `Λ^⊗4 (I - |Φ_U⟩⟨Φ_U|) Λ^⊗4` in bulk layers `ℓ + 1 < D`, and
6-qubit `(Λ^⊗2 ⊗ I_out)(I - |Φ_U⟩⟨Φ_U|)(Λ^⊗2 ⊗ I_out)` coupling layer `D - 1` to the output
column). -/
def abnGatePropTerm {n D : ℕ} (ℓ : Fin D) (g : ABNTwoQubitGate n) (δ : ℝ) : ABNMat n D :=
  if hlt : ℓ.1 + 1 < D then
    let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
    let Pchoi : ABNMat n D := Matrix.of fun x y =>
      if x.2 = y.2 ∧
         (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
           (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
           (l, w, h) ≠ (ℓ', g.j₁, 0) → (l, w, h) ≠ (ℓ', g.j₂, 0) →
           x.1 (l, w, h) = y.1 (l, w, h))
      then (4⁻¹ : ℂ) *
           g.U (x.1 (ℓ', g.j₁, 0), x.1 (ℓ', g.j₂, 0)) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
           star (g.U (y.1 (ℓ', g.j₁, 0), y.1 (ℓ', g.j₂, 0)) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
      else 0
    let Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ * abnLambda ℓ' g.j₁ δ * abnLambda ℓ' g.j₂ δ
    Λ * (1 - Pchoi) * Λ
  else
    let Pchoi : ABNMat n D := Matrix.of fun x y =>
      if (∀ w : Fin n, w ≠ g.j₁ → w ≠ g.j₂ → x.2 w = y.2 w) ∧
         (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
           (l, w, h) ≠ (ℓ, g.j₁, 1) → (l, w, h) ≠ (ℓ, g.j₂, 1) →
           x.1 (l, w, h) = y.1 (l, w, h))
      then (4⁻¹ : ℂ) *
           g.U (x.2 g.j₁, x.2 g.j₂) (x.1 (ℓ, g.j₁, 1), x.1 (ℓ, g.j₂, 1)) *
           star (g.U (y.2 g.j₁, y.2 g.j₂) (y.1 (ℓ, g.j₁, 1), y.1 (ℓ, g.j₂, 1)))
      else 0
    let Λ := abnLambda ℓ g.j₁ δ * abnLambda ℓ g.j₂ δ
    Λ * (1 - Pchoi) * Λ

/-- Total parent Hamiltonian `H_parent = H_in + H_prop` (`ABN24` Definition 2.2, p. 7). -/
def abnHParent {n D : ℕ} (hD : 0 < D) (a : ℕ) (layers : Fin D → List (ABNTwoQubitGate n))
    (δ : ℝ) : ABNMat n D :=
  abnHIn hD a δ + ∑ ℓ : Fin D, ((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum

/-- Exact total number of local terms in `abnHParent` (`min a n` initialization terms plus all gate
propagation terms across the `D` layers). -/
def abnTermCount {n D : ℕ} (a : ℕ) (layers : Fin D → List (ABNTwoQubitGate n)) : ℕ :=
  min a n + ∑ ℓ : Fin D, (layers ℓ).length

/-- Joint Bell-configuration projector `|Φ_P⟩⟨Φ_P|` on shifted-EPR region `A ⊆ Fin D × Fin n`
for a labelled assignment `P : A → ABNBellLabel` (`ABN24` Section 2.1 & Section 8). -/
def abnRegionBellProj {n D : ℕ} (A : Finset (Fin D × Fin n)) (P : A → ABNBellLabel) :
    ABNMat n D :=
  Matrix.of fun x y =>
    if x.2 = y.2 ∧
       (∀ (ℓ : Fin D) (j : Fin n) (h : Fin 2),
         (ℓ, j) ∉ A → x.1 (ℓ, j, h) = y.1 (ℓ, j, h))
    then ∏ loc : A,
      (P loc).vec (x.1 (loc.1.1, loc.1.2, 0), x.1 (loc.1.1, loc.1.2, 1)) *
        star ((P loc).vec (y.1 (loc.1.1, loc.1.2, 0), y.1 (loc.1.1, loc.1.2, 1)))
    else 0

/-- High-Pauli-weight projector `h_A^low = ∑_{P⃗ ∈ P^A : |P⃗| ≥ τ} |Φ_{P⃗}⟩⟨Φ_{P⃗}|` on shifted-EPR
region `A ⊆ Fin D × Fin n` with threshold `τ` (`ABN24` Section 8, p. 39). -/
def abnRegionHighWeightProj {n D : ℕ} (A : Finset (Fin D × Fin n)) (τ : ℕ) : ABNMat n D :=
  ∑ P : A → ABNBellLabel,
    if τ ≤ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card then
      abnRegionBellProj A P
    else 0

/-- Section 8 low-Pauli-weight penalty `H^low = (1/m) ∑_i h_{A_i}^low` (`ABN24` p. 39). -/
def abnHLow {n D : ℕ} (regions : List (Finset (Fin D × Fin n))) (τ : ℕ) : ABNMat n D :=
  if regions.length = 0 then 0
  else (((1 / (regions.length : ℝ)) : ℝ) : ℂ) •
    (regions.map fun A => abnRegionHighWeightProj A τ).sum

/-! ## 3. Output Marginal and Exact Definition 4.2 Adversarial Noisy Executions `adv_ε(W)` -/

/-- Reduced density matrix `ψ_out = Tr_bulk(|Ψ⟩⟨Ψ|)` on the output column (`ABN24` Theorem 4.3). -/
def abnOutputState {n D : ℕ} {Ψ : ABNVec n D} (hΨ : IsUnitVec Ψ) :
    DensityMatrix (ABNOut n) where
  mat := partialTraceLeft (DensityMatrix.pureVec hΨ).mat
  posSemidef := posSemidef_partialTraceLeft (DensityMatrix.pureVec hΨ).posSemidef
  trace_one := by
    rw [trace_partialTraceLeft]
    exact (DensityMatrix.pureVec hΨ).trace_one

/-- Initial state validity `|0^a⟩ ⊗ |ξ⟩` on `n` wires (`ABN24` Section 4.1, p. 13). -/
def ABNInitValid {n : ℕ} (a : ℕ) (ξ : ABNOut n → ℂ) : Prop :=
  ∀ x : ABNOut n, (∃ j : Fin n, j.1 < a ∧ x j ≠ 0) → ξ x = 0

/-- Sequential noisy circuit execution `E_D W_{D-1} ... E_1 W_0 E_0 |ξ⟩` (`ABN24` Def. 4.2). -/
def abnNoisyCircuitApply {n : ℕ} :
    ∀ (d : ℕ), (Fin d → List (ABNTwoQubitGate n)) → (Fin (d + 1) → (Fin n → SinglePauli)) →
      (ABNOut n → ℂ) → (ABNOut n → ℂ)
  | 0, _, E, ξ => pauliStringOp (E 0) *ᵥ ξ
  | d + 1, layers, E, ξ =>
      let prev := abnNoisyCircuitApply d (fun i => layers i.castSucc)
        (fun i => E i.castSucc) ξ
      let Wlast := ((layers (Fin.last d)).map abnGateUnitary).prod
      pauliStringOp (E (Fin.last (d + 1))) *ᵥ (Wlast *ᵥ prev)

/-- Exact Definition 4.2 adversarial computation subspace `adv_ε(W)` (`ABN24` p. 13):
linear span of all coherent Pauli-error superpositions `E_D W_{D-1} ... E_1 W_0 E_0 (|0^a⟩|ξ⟩)`
over all fault location sets `S_0, ..., S_D ⊆ [n]` satisfying `∑_{ℓ=0}^D |S_ℓ| ≤ ε * n`. -/
def ABN24AdvSubspace {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n)) (a : ℕ) (ε : ℝ) :
    Submodule ℂ (ABNOut n → ℂ) :=
  Submodule.span ℂ
    {v : ABNOut n → ℂ |
      ∃ (S : Fin (D + 1) → Finset (Fin n))
        (E : Fin (D + 1) → (Fin n → SinglePauli))
        (ξ : ABNOut n → ℂ),
        (∑ ℓ : Fin (D + 1), ((S ℓ).card : ℝ)) ≤ ε * (n : ℝ) ∧
        (∀ ℓ : Fin (D + 1), pauliSupport (E ℓ) ⊆ S ℓ) ∧
        ABNInitValid a ξ ∧
        v = abnNoisyCircuitApply D layers E ξ}

/-- Exact Definition 4.2 `ε`-noisy mixed state (`ABN24` p. 13): a convex combination of pure
states lying in the coherent Pauli-superposition adversarial subspace `adv_ε(W)`. -/
def IsABN24NoisyMixed {n D : ℕ} (layers : Fin D → List (ABNTwoQubitGate n)) (a : ℕ) (ε : ℝ)
    (ρ : DensityMatrix (ABNOut n)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → (ABNOut n → ℂ))
    (hψ : ∀ r : Fin k, IsUnitVec (ψ r)),
    (∀ r : Fin k, 0 ≤ w r) ∧
    (∑ r : Fin k, w r = 1) ∧
    (∀ r : Fin k, ψ r ∈ ABN24AdvSubspace layers a ε) ∧
    ρ.mat = ∑ r : Fin k, (w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat

/-! ## 4. Main Claim -/

/-- **Super-Polynomial Energy-Density Barrier for Circuit-Independent `ABN24` Soundness:**
For every injectivity schedule with the one-sided bound `0 < δ(D) ≤ C₀ · D^{-κ}` with
`κ > 1/2` (including `ABN24` Theorem 4.3's `δ(D) = O(D^{-0.51})`) and **every** vanishing
adversarial noise schedule `ε : ℕ → ℝ` with `ε(D) → 0` as `D → ∞` (simultaneously covering
Theorem 4.3's `O(δ(D)^2 · D)` and Theorem 4.4's `O(δ(D) · √D)`), there exist a depth cutoff `D₁`
and a **single family** of depth-`D` wire-partitioning 2-qubit unitary circuits
`layers D` on `n = 2^D` wires (`D = log₂ n`, `a = n`, final layer `W_{D-1} = I` per `ABN24`
Remark 4.9), unit zero-energy witnesses `Ψgs D` (the proof constructs the shifted-EPR states),
and normalized states `Ψ D` such that:
1. For all `D ≥ D₁`, `⟨Ψgs D | H_parent | Ψgs D⟩ = 0`, `0 ≤ ⟨Ψ D | H_parent | Ψ D⟩`, both `Ψ D`
   and `Ψgs D` have the exact `ABN24` i.i.d. labelled bulk Bell probability distribution
   `δ(D)^{2 |P|} / (1 + 3 δ(D)^2)^{|A|}` on every region `A` (hence
   `⟨Ψ D | H^low | Ψ D⟩ = ⟨Ψgs D | H^low | Ψgs D⟩` for all `regions, τ`), and for every
   `ε(D)`-noisy mixed state `ρ ∈ adv_{ε(D)}(W_D)`, `traceDistance ψ_out ρ > 9 / 10`; and
2. Both the term-normalized energy density `⟨Ψ D | H_parent | Ψ D⟩ / abnTermCount` and every
   Section 8 low-Pauli-weight penalty `⟨Ψ D | H^low | Ψ D⟩` in the `ABN24` Section 8 regime
   (`6 · δ(D)^2 · |A| ≤ τ` for each `A ∈ regions`, `D ≤ τ`) decay **super-polynomially** in `D`
   (`< c₁ · D^{-c}` for all sufficiently large `D`, for every `c₁ > 0` and `c > 0`). -/
def Claim.abn24_superpolynomial_soundness_barrier : Prop :=
  ∀ (C₀ κ : ℝ), 0 < C₀ → (1 / 2 : ℝ) < κ →
    ∀ (δ : ℕ → ℝ),
      (∀ D : ℕ, 1 ≤ D → 0 < δ D ∧ δ D ≤ C₀ * (D : ℝ) ^ (-κ)) →
      ∀ (ε : ℕ → ℝ), Filter.Tendsto ε Filter.atTop (nhds 0) →
        ∃ (D₁ : ℕ)
          (layers : ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)))
          (Ψgs Ψ : ∀ D : ℕ, ABNVec (2 ^ D) D),
          (∀ D : ℕ, D₁ ≤ D →
            ∃ (hD : 0 < D) (hΨ : IsUnitVec (Ψ D)),
              (∀ ℓ : Fin D, IsWirePartitionLayer (layers D ℓ)) ∧
              (∀ g ∈ layers D ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, g.U = 1) ∧
              IsUnitVec (Ψgs D) ∧
              expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψgs D) = 0 ∧
              0 ≤ expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψ D) ∧
              (∀ (A : Finset (Fin D × Fin (2 ^ D))) (P : A → ABNBellLabel),
                expVal (abnRegionBellProj A P) (Ψ D) =
                  ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                    (1 + 3 * (δ D) ^ 2) ^ A.card ∧
                expVal (abnRegionBellProj A P) (Ψgs D) =
                  ((δ D) ^ 2) ^ (Finset.univ.filter fun loc : A => P loc ≠ .bI).card /
                    (1 + 3 * (δ D) ^ 2) ^ A.card) ∧
              (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                expVal (abnHLow regions τ) (Ψ D) = expVal (abnHLow regions τ) (Ψgs D)) ∧
              (∀ ρ : DensityMatrix (ABNOut (2 ^ D)),
                IsABN24NoisyMixed (layers D) (2 ^ D) (ε D) ρ →
                (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ) ρ)) ∧
          (∀ (c₁ c : ℝ), 0 < c₁ → 0 < c →
            ∃ D₀ : ℕ, D₁ ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
              ∀ hD : 0 < D,
                expVal (abnHParent hD (2 ^ D) (layers D) (δ D)) (Ψ D) /
                  (abnTermCount (2 ^ D) (layers D) : ℝ) < c₁ * (D : ℝ) ^ (-c) ∧
                (∀ (regions : List (Finset (Fin D × Fin (2 ^ D)))) (τ : ℕ),
                  (∀ A ∈ regions, 6 * (δ D) ^ 2 * (A.card : ℝ) ≤ (τ : ℝ)) →
                  (D : ℝ) ≤ (τ : ℝ) →
                  0 ≤ expVal (abnHLow regions τ) (Ψ D) ∧
                  expVal (abnHLow regions τ) (Ψ D) < c₁ * (D : ℝ) ^ (-c)))

end

end TruthMines.Results.ABN24SuperpolynomialBarrier

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Core.InformationTheory.Quantum.Stinespring
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.SupportCalculus

/-!
# Information-Theoretic Impossibility of Constant-Unfaithfulness Quantum Hamiltonian Dilution

Dorit Aharonov and Leo Zhou (*Hamiltonian Sparsification and Gap-Simulation*, *10th Innovations in
Theoretical Computer Science Conference (ITCS 2019)*, LIPIcs **124**, pp. 2:1–2:21,
`https://doi.org/10.4230/LIPIcs.ITCS.2019.2`; extended version *Hamiltonian Sparsification and
Gap-Simulations*, `arXiv:1804.11084v2`) introduced coherent (`ε`-incoherence, Definition 2) and
incoherent (`δ`-unfaithfulness, Definition 3) *gap-simulation* for local quantum Hamiltonians and
studied two sparsification tasks (ITCS Definition 9 / arXiv Definition 5, printed p. 6):
*degree-reduction* (`r = O(1)`) and *dilution* (`M = o(M₀(n))`, where `M₀(n)` is the number of
distinct local interaction terms of the target `n`-qubit Hamiltonian `H(n)`).

While Aharonov and Zhou proved an unconditional information-theoretic impossibility theorem for
degree-reduction at bounded interaction strength `J = O(1)` and small constant error via a
generalized Hastings–Koma exponential clustering bound (Theorem 1: ruling out constant-incoherence
degree-reduction on `H_A` and constant-unfaithfulness degree-reduction on the unique-ground-state
Dicke Hamiltonian `H_B`), Hastings–Koma does not apply to dilution because a diluter can have
unbounded vertex degree and constant interaction-graph diameter (arXiv §3.2, printed pp. 8–9). For
dilution, Aharonov and Zhou proved:

* an information-theoretic impossibility theorem on `H_A` only at `0`-incoherence or
  inverse-polynomially small incoherence `ε` (ITCS Theorem 15 / arXiv Theorem 4 and Lemma 7),
  whereas `H_A` admits an explicit `3`-local incoherent `[2, n - 1, 1]`-diluter (and
  degree-reducer) with `0`-unfaithfulness (ITCS Proposition 17 / arXiv Proposition 2) and an
  explicit `6`-local coherent `[6, O(n / ε²), O(poly(n, ε⁻¹))]`-diluter at polynomial interaction
  strength (ITCS Proposition 18 / arXiv Proposition 3); and
* a conditional *computational* impossibility theorem ruling out polynomial-time classical
  algorithms finding `[r, O(n^{k - ξ}), J]`-diluters at `δ < 1 / √2` and `w̃ ≤ 1 / 2` under
  `coNP ⊈ NP/poly` and an `O(n^{k - ξ})`-bit encoding-description assumption on `V` (ITCS
  Theorem 16 / arXiv Theorem 5, proved in Appendix E, printed pp. 31–32, via `O(log(M / κ))`-bit
  term rounding and Lemma 6 ground-space perturbation). Information-theoretically, whenever
  `n = o(M₀(n))`, *every* classical diagonal Hamiltonian on `n` qudits with `M₀(n)` terms admits a
  `1`-local `[1, n, γ]`-diluter with `0`-unfaithfulness pinning one classical basis ground state.

Aharonov and Zhou asked (arXiv §1.2 printed p. 3, §3.2 pp. 8–9, and §5 printed p. 13 / ITCS
p. 2:17) whether one can establish an information-theoretic dilution impossibility theorem by
finding a quantum Hamiltonian for which no diluter exists even with constant incoherence or
constant unfaithfulness.

This module specifies an unconditional existential answer across arbitrary polynomial interaction
strengths (`Claim.impossibility_of_constant_unfaithfulness_quantum_dilution`): there exists a
spectrally gapped family of `2`-local `n`-qubit quantum Hamiltonians `H(n)` with `M₀(n)` genuine
two-site bounded-norm interaction terms on distinct `2`-qubit pairs (`M₀(n) / n → +∞`, exact zero
energy spread `w_n = 0`, unique many-body entangled ground state `IsRankOneProjector (P n)`, and
uniform constant spectral gap `spectralGap (H n).matrix ≥ γ_inf > 0`) that self-simulates with
`M₀(n)` terms at `δ = ε = 0`, yet admits *no* `k̃`-local `[r, M(n), J(n)]`-diluter (`M(n) = o(M₀(n))`)
for any constant simulator locality `k̃`, any constant simulator qudit dimension `d̃ ≥ 2`, any
`(a, D, g)`-localized or `η`-localized isometric encoding `V` (with no bit-length assumption on
`V`), any maximum degree `r`, any constant energy spread `w̃ ∈ [0, 1)`, any polynomial
interaction-strength bound `J(n) = C_J n^{p_J}` (including `J = O(1)` at `p_J = 0`), and any
constants satisfying `δ + 2η < 1` or `ε + 2η < 1` (at `η = 0`, a `1`-term ancilla projector
trivially achieves `δ = 1` and `ε = 1`). Whether superpolynomial interaction strengths `J(n)` or
explicit polynomial-time constructible families admit constant-unfaithfulness diluters across
bounded and polynomial interaction strengths remains open.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator Topology ComplexOrder

namespace TruthMines.Results.HamiltonianDilutionImpossibility

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

/-! ## Uniform spin registers and `k`-local Hamiltonians (Aharonov–Zhou §2.1–2.2) -/

/-- Computational basis words `(Fin n → Fin d)` of an `n`-qudit register with uniform local
dimension `d`, reusing `SpinWord` from `TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson`. -/
abbrev UniformWord (d n : ℕ) : Type :=
  SpinWord (fun _ : Fin n => d)

/-- Local basis words on a subset `X ⊆ Fin n` of an `n`-qudit register with local dimension `d`. -/
abbrev UniformWordOn (d n : ℕ) (X : Finset (Fin n)) : Type :=
  WordOn (fun _ : Fin n => d) X

/-- Complex operator matrices on an `n`-qudit register with uniform local dimension `d`. -/
abbrev UniformOp (d n : ℕ) : Type :=
  SpinOp (fun _ : Fin n => d)

/-- A `k`-local Hamiltonian on `n` qudits of local dimension `d` (Aharonov–Zhou §2.1–2.2): a sum
`H = ∑_{X ∈ supports} spinLift X (term X)` of Hermitian local interaction terms indexed by distinct
subsets `X ⊆ Fin n` of size `|X| ≤ k`. -/
structure LocalHamiltonian (d n k : ℕ) where
  supports : Finset (Finset (Fin n))
  card_support_le : ∀ X ∈ supports, X.card ≤ k
  term : (X : Finset (Fin n)) → Matrix (UniformWordOn d n X) (UniformWordOn d n X) ℂ
  hermitian_term : ∀ X ∈ supports, (term X).IsHermitian

/-- Number of distinct local interaction terms `M` of a local Hamiltonian. -/
def LocalHamiltonian.numTerms {d n k : ℕ} (H : LocalHamiltonian d n k) : ℕ :=
  H.supports.card

/-- Interaction-strength bound `‖H_X‖ ≤ J` in the Hilbert-space (`L²`) spectral norm across all
active local terms `X ∈ H.supports` (Aharonov–Zhou §2.2, parameter 4). -/
def LocalHamiltonian.HasStrengthBound {d n k : ℕ} (H : LocalHamiltonian d n k) (J : ℝ) : Prop :=
  ∀ X ∈ H.supports, ‖H.term X‖ ≤ J

/-- Genuine multi-site coupling criterion on a local term `A` supported on `X`: `A` has a nonzero
transition amplitude between two local configurations `u, v` that differ at *every* site in `X`
(ruling out scalar multiples of the identity and lower-locality terms padded with tensor-product
identities; Aharonov–Zhou §2.1). -/
def HasSimultaneousSiteFlip {d n : ℕ} {X : Finset (Fin n)}
    (A : Matrix (UniformWordOn d n X) (UniformWordOn d n X) ℂ) : Prop :=
  ∃ u v : UniformWordOn d n X, (∀ i : {j // j ∈ X}, u i ≠ v i) ∧ A u v ≠ 0

/-- Full operator matrix `∑_{X ∈ supports} (term X ⊗ I_{Xᶜ})` on the `n`-qudit Hilbert space. -/
def LocalHamiltonian.matrix {d n k : ℕ} (H : LocalHamiltonian d n k) : UniformOp d n :=
  ∑ X ∈ H.supports, spinLift (d := fun _ : Fin n => d) X (H.term X)

/-! ## Ground energy, spectral gap, and quasi-groundspaces (Aharonov–Zhou Definition 1) -/

/-- Minimum eigenvalue `λ₁(H)` of a Hermitian matrix `H` on a finite basis `B` (`0` if `B` is
empty or `H` is non-Hermitian). -/
noncomputable def groundEnergy {B : Type*} [Fintype B] [DecidableEq B]
    (H : Matrix B B ℂ) : ℝ :=
  if hH : H.IsHermitian then
    if hne : (Finset.univ : Finset B).Nonempty then
      (Finset.univ : Finset B).inf' hne hH.eigenvalues
    else 0
  else 0

/-- Exact spectral gap `γ(H) = min {λ_j(H) - λ₁(H) : λ_j(H) ≠ λ₁(H)}` above the ground energy of a
Hermitian matrix `H` (Aharonov–Zhou Definition 1, `w_n = 0` specialization; `0` if `H` is scalar). -/
noncomputable def spectralGap {B : Type*} [Fintype B] [DecidableEq B]
    (H : Matrix B B ℂ) : ℝ :=
  if hH : H.IsHermitian then
    let Eg := groundEnergy H
    let excited := (Finset.univ : Finset B).filter fun b => Eg < hH.eigenvalues b
    if hne : excited.Nonempty then
      excited.inf' hne fun b => hH.eigenvalues b - Eg
    else 0
  else 0

/-- `P` is a Hermitian orthogonal projection (`Pᴴ = P` and `P² = P`). -/
def IsHermitianProjector {B : Type*} [Fintype B] [DecidableEq B] (P : Matrix B B ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- `P` is a rank-one pure-state projector `|ψ⟩⟨ψ|` associated with a unit vector `ψ` (`‖ψ‖₂ = 1`). -/
def IsRankOneProjector {B : Type*} [Fintype B] [DecidableEq B] (P : Matrix B B ℂ) : Prop :=
  ∃ ψ : B → ℂ, (star ψ ⬝ᵥ ψ).re = 1 ∧ P = Matrix.vecMulVec ψ (star ψ)

/-- Quasi-groundspace projector `P` of `H` with quasi-spectral gap `γ > 0` and energy spread
`0 ≤ w < 1` (Aharonov–Zhou Definition 1, Eq. (2.1), and Definition 2(1), Eq. (2.2)):
`[H, P] = 0`, `‖P (H - E_g I) P‖ ≤ w γ`, and `P⊥ (H - E_g I) P⊥ + γ P ≽ γ I`. -/
def IsQuasiGroundspace {B : Type*} [Fintype B] [DecidableEq B]
    (H P : Matrix B B ℂ) (γ w : ℝ) : Prop :=
  H.IsHermitian ∧
  0 < γ ∧ 0 ≤ w ∧ w < 1 ∧
  IsHermitianProjector P ∧
  H * P = P * H ∧
  ‖P * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * P‖ ≤ w * γ ∧
  (((1 - P) * (H - (groundEnergy H : ℂ) • (1 : Matrix B B ℂ)) * (1 - P)) +
      (γ : ℂ) • P - (γ : ℂ) • (1 : Matrix B B ℂ)).PosSemidef

/-! ## Coherent and incoherent gap-simulation & localized encodings (Aharonov–Zhou Defs. 2–4) -/

/-- Coherent gap-simulation of `(H, P)` with quasi-spectral gap `γ` by `Hsim` via encoding `V`,
incoherence `ε ≥ 0`, and simulator energy spread `0 ≤ w_sim < 1`
(Aharonov–Zhou Definition 2, Eqs. (2.2)–(2.3)). -/
def CoherentGapSimulates {B Bsim Anc : Type*}
    [Fintype B] [DecidableEq B] [Fintype Bsim] [DecidableEq Bsim] [Fintype Anc] [DecidableEq Anc]
    (H P : Matrix B B ℂ) (γ : ℝ) (Hsim : Matrix Bsim Bsim ℂ)
    (V : Matrix Bsim (B × Anc) ℂ) (ε w_sim : ℝ) : Prop :=
  (∃ w : ℝ, IsQuasiGroundspace H P γ w) ∧
  0 ≤ ε ∧
  IsIsometryMatrix V ∧
  ∃ (Psim : Matrix Bsim Bsim ℂ) (Panc : Matrix Anc Anc ℂ),
    IsQuasiGroundspace Hsim Psim γ w_sim ∧
    IsHermitianProjector Panc ∧
    ‖Psim - V * (P ⊗ₖ Panc) * Vᴴ‖ ≤ ε

/-- Incoherent gap-simulation of `(H, P)` with quasi-spectral gap `γ` by `Hsim` via encoding `V`,
unfaithfulness `δ ≥ 0`, and simulator energy spread `0 ≤ w_sim < 1`
(Aharonov–Zhou Definition 3, Eq. (2.4)). -/
def IncoherentGapSimulates {B Bsim Anc : Type*}
    [Fintype B] [DecidableEq B] [Fintype Bsim] [DecidableEq Bsim] [Fintype Anc] [DecidableEq Anc]
    (H P : Matrix B B ℂ) (γ : ℝ) (Hsim : Matrix Bsim Bsim ℂ)
    (V : Matrix Bsim (B × Anc) ℂ) (δ w_sim : ℝ) : Prop :=
  (∃ w : ℝ, IsQuasiGroundspace H P γ w) ∧
  0 ≤ δ ∧
  IsIsometryMatrix V ∧
  ∃ Psim : Matrix Bsim Bsim ℂ,
    IsQuasiGroundspace Hsim Psim γ w_sim ∧
    ‖Psim - V * (P ⊗ₖ (1 : Matrix Anc Anc ℂ)) * Vᴴ * Psim‖ ≤ δ

/-- A single layer `U = ⨂_μ U_μ` of `g`-local unitaries acting on pairwise disjoint subsets of at
most `g` simulator qudits (Aharonov–Zhou Definition 4(2)). -/
def IsDisjointLocalUnitaryLayer (d_sim m g : ℕ) (U : UniformOp d_sim m) : Prop :=
  ∃ (r : ℕ) (S : Fin r → Finset (Fin m))
    (gate : (j : Fin r) → Matrix (UniformWordOn d_sim m (S j)) (UniformWordOn d_sim m (S j)) ℂ),
    Pairwise (fun j₁ j₂ => Disjoint (S j₁) (S j₂)) ∧
    (∀ j : Fin r, (S j).card ≤ g) ∧
    (∀ j : Fin r, (gate j)ᴴ * gate j = 1 ∧ gate j * (gate j)ᴴ = 1) ∧
    U = (List.ofFn fun j : Fin r => spinLift (d := fun _ : Fin m => d_sim) (S j) (gate j)).prod

/-- A depth-`D` quantum circuit `U = U_D ⋯ U_1` of `g`-local unitary layers on `m` simulator qudits
(Aharonov–Zhou Definition 4(2)). -/
def IsDepthBoundedCircuit (d_sim m D g : ℕ) (U : UniformOp d_sim m) : Prop :=
  ∃ layers : List (UniformOp d_sim m),
    layers.length ≤ D ∧
    (∀ L ∈ layers, IsDisjointLocalUnitaryLayer d_sim m g L) ∧
    U = layers.prod

/-- Disjoint-block local isometric encoding `V = (⨂_{i=1}^n V_i) ⊗ V_free` mapping each system
qubit `i ∈ Fin n` together with its local ancilla `Fin (dA i)` into a disjoint block `S i` of at
most `a` simulator qudits, tensored with an arbitrary isometric ancilla embedding `V_free` on the
remaining simulator qudits `S_free = Finset.univ \ ⋃_i S_i` (encompassing Aharonov–Zhou Definition
4(1) as well as trivial encodings `V = 1` with arbitrarily many extra ancilla qudits). -/
def IsBlockIsometricEncoding {n d_sim m d_anc : ℕ} (a : ℕ)
    (V : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ) : Prop :=
  ∃ (S : Fin n → Finset (Fin m)) (dA : Fin n → ℕ) (d_free : ℕ)
    (Vi : (i : Fin n) → Matrix (UniformWordOn d_sim m (S i)) (Fin 2 × Fin (dA i)) ℂ)
    (V_free :
      Matrix (UniformWordOn d_sim m ((Finset.univ : Finset (Fin m)) \ Finset.univ.biUnion S))
        (Fin d_free) ℂ)
    (eAnc : Fin d_anc ≃ ((i : Fin n) → Fin (dA i)) × Fin d_free),
    Pairwise (fun i₁ i₂ => Disjoint (S i₁) (S i₂)) ∧
    (∀ i : Fin n, (S i).card ≤ a) ∧
    (∀ i : Fin n, IsIsometryMatrix (Vi i)) ∧
    IsIsometryMatrix V_free ∧
    V = Matrix.of fun y (x, α) =>
      (∏ i : Fin n,
        Vi i (restrictWord (d := fun _ : Fin m => d_sim) (S i) y) (x i, (eAnc α).1 i)) *
      V_free
        (restrictWord (d := fun _ : Fin m => d_sim)
          ((Finset.univ : Finset (Fin m)) \ Finset.univ.biUnion S) y)
        (eAnc α).2

/-- `(a, D, g)`-localized encoding `V = U V_block`: a disjoint-block local isometric encoding of
block size `≤ a` followed by a depth-`D` circuit of `g`-local unitaries (unifying both clauses of
Aharonov–Zhou Definition 4, including `D = 0` block encodings, trivial encodings with arbitrary
ancilla registers, and constant-depth local quantum circuits). -/
def IsLocalizedEncoding {n d_sim m d_anc : ℕ} (a D g : ℕ)
    (V : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ) : Prop :=
  ∃ (V_block : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ)
    (U : UniformOp d_sim m),
    IsBlockIsometricEncoding a V_block ∧
    IsDepthBoundedCircuit d_sim m D g U ∧
    V = U * V_block

/-- `η`-localized encoding `V`: an isometry within spectral norm `η` of an `(a, D, g)`-localized
encoding `V_L` (Aharonov–Zhou Definition 4). -/
def IsEtaLocalizedEncoding {n d_sim m d_anc : ℕ} (a D g : ℕ) (η : ℝ)
    (V : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ) : Prop :=
  0 ≤ η ∧
  IsIsometryMatrix V ∧
  ∃ V_L : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ,
    IsLocalizedEncoding a D g V_L ∧ ‖V - V_L‖ ≤ η

/-! ## Headline Claim: Resolution of the Aharonov–Zhou (ITCS 2019) Dilution Open Question -/

/-- Unconditional existential impossibility of constant-unfaithfulness and constant-incoherence
quantum Hamiltonian dilution across arbitrary polynomial interaction strengths (answering the
open question of Aharonov and Zhou, *ITCS 2019*, LIPIcs **124**, §1.2, §3.2, and §5, p. 2:17;
`arXiv:1804.11084v2`, §1.2 printed p. 3, §3.2 pp. 8–9, and §5 printed p. 13):

There exists a spectrally gapped family of `2`-local `n`-qubit quantum Hamiltonians `H n` with
superlinearly many genuine two-site bounded-norm interaction terms (`M₀(n) / n → +∞`) on distinct
`2`-qubit pairs, unique ground state (`IsRankOneProjector (P n)`, exact zero energy spread
`w_n = 0`), uniform positive spectral gap `spectralGap (H n).matrix ≥ γ_inf > 0`, and exact
`M₀(n)`-term trivial self-simulation (`δ = ε = w_sim = 0`), such that for every fixed simulator
locality `k_sim ≥ 1`, every simulator local qudit dimension `d_sim ≥ 2`, every `(a, D, g)`-localized
(or `η`-localized) isometric encoding `V`, every constant unfaithfulness `δ ≥ 0` with
`δ + 2η < 1`, every constant incoherence `ε ≥ 0` with `ε + 2η < 1`, every constant simulator
energy spread `w_sim ∈ [0, 1)`, every polynomial interaction-strength bound `J(n) = C_J n^{p_J}`,
and every diluted term budget `M(n) = o(M₀(n))` (Aharonov–Zhou Definition 5), for all sufficiently
large `n` no `k_sim`-local `[r, M(n), J(n)]`-diluter `Hsim` (of any vertex degree `r` and on any
number `m` of simulator qudits with any ancilla dimension `d_anc ≥ 1`) can either incoherently
(`δ`-unfaithfulness) or coherently (`ε`-incoherence) gap-simulate `H n`. -/
def Claim.impossibility_of_constant_unfaithfulness_quantum_dilution : Prop :=
  ∃ (γ_inf : ℝ) (H : (n : ℕ) → LocalHamiltonian 2 n 2) (P : (n : ℕ) → UniformOp 2 n),
    0 < γ_inf ∧
    (∀ n : ℕ, 4 ≤ n →
      (∀ X ∈ (H n).supports, X.card = 2 ∧ HasSimultaneousSiteFlip ((H n).term X)) ∧
      (H n).HasStrengthBound 1 ∧
      IsRankOneProjector (P n) ∧
      γ_inf ≤ spectralGap (H n).matrix ∧
      IsQuasiGroundspace (H n).matrix (P n) (spectralGap (H n).matrix) 0 ∧
      (∃ V_self : Matrix (UniformWord 2 n) (UniformWord 2 n × Fin 1) ℂ,
        IsEtaLocalizedEncoding 1 0 1 0 V_self ∧
        IncoherentGapSimulates (H n).matrix (P n) (spectralGap (H n).matrix)
          (H n).matrix V_self 0 0 ∧
        CoherentGapSimulates (H n).matrix (P n) (spectralGap (H n).matrix)
          (H n).matrix V_self 0 0)) ∧
    Tendsto (fun n : ℕ => ((H n).numTerms : ℝ) / (n : ℝ)) atTop atTop ∧
    ∀ (k_sim d_sim a D g : ℕ),
      1 ≤ k_sim → 2 ≤ d_sim → 1 ≤ a → 1 ≤ g →
      ∀ (η δ ε w_sim C_J : ℝ) (p_J : ℕ),
        0 ≤ η →
        0 ≤ δ → δ + 2 * η < 1 →
        0 ≤ ε → ε + 2 * η < 1 →
        0 ≤ w_sim → w_sim < 1 →
        0 < C_J →
        ∀ M : ℕ → ℕ,
          Tendsto (fun n : ℕ => (M n : ℝ) / ((H n).numTerms : ℝ)) atTop (nhds 0) →
          ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
            ∀ (m d_anc : ℕ), 1 ≤ d_anc →
              ∀ (Hsim : LocalHamiltonian d_sim m k_sim)
                (V : Matrix (UniformWord d_sim m) (UniformWord 2 n × Fin d_anc) ℂ),
                Hsim.numTerms ≤ M n →
                Hsim.HasStrengthBound (C_J * (n : ℝ) ^ p_J) →
                IsEtaLocalizedEncoding a D g η V →
                (¬ IncoherentGapSimulates (H n).matrix (P n) (spectralGap (H n).matrix)
                    Hsim.matrix V δ w_sim) ∧
                (¬ CoherentGapSimulates (H n).matrix (P n) (spectralGap (H n).matrix)
                    Hsim.matrix V ε w_sim)

end TruthMines.Results.HamiltonianDilutionImpossibility

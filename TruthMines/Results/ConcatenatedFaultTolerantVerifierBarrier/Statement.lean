module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement

/-!
# Concatenated CSS circuits with a small ABN24 parent spectral gap

We study the original shifted-EPR circuit-to-Hamiltonian construction of
Anshu, Breuckmann and Nguyen (STOC 2024, arXiv:2309.16475v2, Definition 2.2 and
Theorem 4.16). A family of depth-D, two-qubit circuits on 2^D wires uses
concatenated Shor blocks of exact minimum CSS distance 3^L (X distance 3^L, Z distance at least 9^L). The true parent Hamiltonian,
and every per-check positive-contraction rescaling preserving the kernels,
has a strictly positive eigenvalue at most the stated level-dependent bound.
Taking L = floor(D/32) gives exp(-((2κ-1)/1024) D log D) for sufficiently
large D. Localizing the cut to one block also gives an unnormalized small gap in the polynomial-block-width matched-rate regime. For a two-sided polynomial schedule, the depth exponent D log D
matches the order in ABN24's spectral-gap lower bound.

The concrete circuit has the controlled magic reflection, whose single-qubit
target is Clifford but whose controlled two-qubit version is not. The two
couplings cancel on NO; YES has magic-eigenstate-dependent readout. This
is a limitation of the original parent mapping, not a result about all
fault-tolerant verifiers or the gap-weighted total decision Hamiltonian.
It does not cover the grouped perturbations of BNZ26 (arXiv:2610.04952, §8.2).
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

/-- Two-sided CSS code distance lower bound `d` (`min(d_X, d_Z) ≥ d`):
every non-trivial `X`-logical operator `c ∈ C_Z \ C_X^⊥` has Hamming weight `≥ d`, and every
non-trivial `Z`-logical operator `w ∈ C_X \ C_Z^⊥` has Hamming weight `≥ d`. -/
def HasTwoSidedCSSDistance {m : ℕ} (C : CSSOneLogicalCode m) (d : ℕ) : Prop :=
  (∀ c : Qubits (Fin m),
    (∀ v ∈ C.CZperp, mod2Dot c v = 0) → c ∉ C.CXperp → d ≤ hammingWeight c) ∧
  (∀ w : Qubits (Fin m),
    (∀ u ∈ C.CXperp, mod2Dot u w = 0) → w ∉ C.CZperp → d ≤ hammingWeight w)

/-- Asymmetric CSS distance predicate: `X`-distance `≥ dX` and `Z`-distance `≥ dZ`. -/
def HasAsymCSSDistance {m : ℕ} (C : CSSOneLogicalCode m) (dX dZ : ℕ) : Prop :=
  (∀ c : Qubits (Fin m),
    (∀ v ∈ C.CZperp, mod2Dot c v = 0) → c ∉ C.CXperp → dX ≤ hammingWeight c) ∧
  (∀ w : Qubits (Fin m),
    (∀ u ∈ C.CXperp, mod2Dot u w = 0) → w ∉ C.CZperp → dZ ≤ hammingWeight w)

/-! ## 2. Block-Encoded Circuit Slices, Non-Clifford Gate Predicate, and Check Rescalings -/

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
(distinct from `BNZ26` §8.2 Eqs. 113–117, which additionally group checks and perturbations by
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


/-- Controlled-`W` two-qubit gate matrix (control on first qubit `p.1`, target on second `p.2`). -/
def gateCtrl1 (W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      if p.1 = 0 then (if p.2 = q.2 then 1 else 0) else W p.2 q.2
    else 0

/-- Single-qubit Hermitian Clifford reflection `T X T† = (X + Y) / √2`. -/
def magicRefl1Q : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℂ))⁻¹
  !![0, s * (1 - Complex.I); s * (1 + Complex.I), 0]

/-- Transversal `2`-qubit controlled non-Clifford magic reflection `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ (T X T†)`
using the controlled-gate matrix above. -/
def ctrlMagicReflMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  gateCtrl1 magicRefl1Q

/-- Single-qubit magic eigenstates `|μ_+⟩` (`s = 0`, eigenvalue `+1` of `magicRefl1Q`)
and `|μ_-⟩` (`s = 1`, eigenvalue `-1` of `magicRefl1Q`). -/
def magicEigenVec (s : Fin 2) : Fin 2 → ℂ :=
  fun x =>
    if x = 0 then ((Real.sqrt 2 : ℂ))⁻¹
    else (if s = 0 then (1 : ℂ) else -1) * ((1 + Complex.I) / 2)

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


/-- Native block-encoded circuit data identifying the spectral counterexample.
The exact controlled interaction, its cancellation on NO, and the noiseless
computational and magic witness readout specify the actual circuit family. -/
structure EncodedSpectralCircuit (D L : ℕ) where
  schedule : 29 * L + 6 < D
  a : ℕ
  R : ℕ
  M : ℕ
  m : ℕ
  code : CSSOneLogicalCode m
  blockWire : Fin R → Fin M → Fin (2 ^ D)
  dataWire : Fin R → Fin m → Fin (2 ^ D)
  witWire : Fin R → Fin m → Fin (2 ^ D)
  accWire : Fin R → Fin (2 ^ D)
  repWire : Fin R → Fin (3 ^ L) → Fin (2 ^ D)
  layers : Bool → Fin D → List (ABNTwoQubitGate (2 ^ D))
  dimensions : M = 2 ^ (6 * L + 4) ∧ R * M = 2 ^ D ∧ m = 27 ^ L ∧
    a < 2 ^ D ∧ 2 ^ D - a = R * m
  actualTermCount : abnTermCount a (layers false) = a + D * 2 ^ (D-1)
  exactDistance : HasAsymCSSDistance code (3 ^ L) (9 ^ L) ∧
    ∃ x : Qubits (Fin m), (∀ v ∈ code.CZperp, mod2Dot x v = 0) ∧
      x ∉ code.CXperp ∧ hammingWeight x = 3 ^ L
  wires : Function.Bijective (Function.uncurry blockWire) ∧
    Function.Injective (Function.uncurry dataWire) ∧
    Function.Injective (Function.uncurry witWire) ∧
    Function.Injective (Function.uncurry repWire) ∧ Function.Injective accWire ∧
    (∀ b i, (dataWire b i).1 < a ∧ ∃ w, dataWire b i = blockWire b w) ∧
    (∀ b i, a ≤ (witWire b i).1 ∧ ∃ w, witWire b i = blockWire b w) ∧
    (∀ b i, (repWire b i).1 < a ∧ ∃ w, repWire b i = blockWire b w) ∧
    (∀ b, (accWire b).1 < a ∧ ∃ w, accWire b = blockWire b w) ∧
    (∀ b i j, dataWire b i ≠ repWire b j) ∧
    (∀ b b' i, repWire b i ≠ accWire b')
  partition : ∀ inst ℓ, IsWirePartitionLayer (layers inst ℓ)
  intraBlock : ∀ inst ℓ g, g ∈ layers inst ℓ →
    ∃ b w₁ w₂, g.j₁ = blockWire b w₁ ∧ g.j₂ = blockWire b w₂
  sameSkeleton : ∀ ℓ : Fin D, ℓ.1 ≠ 6 * L + 3 → layers true ℓ = layers false ℓ
  actualControlled : ∀ b i,
    ∃ g ∈ layers false ⟨6 * L + 2, by omega⟩,
      g.j₁ = dataWire b i ∧ g.j₂ = witWire b i ∧
      g.U = ctrlMagicReflMat ∧ ¬ IsTwoQubitClifford g.U
  encodes : ∀ witVec : Fin R → (Qubits (Fin m) → ℂ),
    abnCircuitRangeApply (layers false) 0 (6 * L + 1)
      (embedBlockDataWitnessState dataWire witWire (fun _ => abnBasisKet 0) witVec) =
    embedBlockDataWitnessState dataWire witWire (fun _ => cssLogicalPhase code 0) witVec
  decodes : ∀ (z : Fin R → Fin 2) (w : Fin R → Qubits (Fin m)),
    ∃ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (layers false) ((6 * L + 1) + 3) (D - ((6 * L + 1) + 3))
        (embedBlockDataWitnessState dataWire witWire (fun b => cssLogicalPhase code (z b))
          (fun b v => if v = w b then 1 else 0)) = abnBasisKet y ∧
      (∀ b, y (accWire b) = z b) ∧ (∀ b i, y (repWire b i) = z b) ∧
      (∀ b i, y (witWire b i) = w b i)
  idleMemory : ∀ g ∈ layers false ⟨6 * L + 1, by omega⟩, g.U = 1
  cancelNO : layers false ⟨6 * L + 3, by omega⟩ =
    layers false ⟨6 * L + 2, by omega⟩
  cancelNOAction : ∀ (d w : Fin R → (Qubits (Fin m) → ℂ)),
    abnCircuitRangeApply (layers false) (6 * L + 1) 3
      (embedBlockDataWitnessState dataWire witWire d w) =
    embedBlockDataWitnessState dataWire witWire d w
  idleYES : ∀ g ∈ layers true ⟨6 * L + 3, by omega⟩, g.U = 1
  noiselessNO : ∀ w : Fin R → Qubits (Fin m),
    ∃ y : ABNOut (2 ^ D),
      abnCircuitRangeApply (layers false) 0 D
        (embedBlockDataWitnessState dataWire witWire (fun _ => abnBasisKet 0)
          (fun b z => if z = w b then 1 else 0)) = abnBasisKet y ∧
      (∀ b, y (accWire b) = 0) ∧ (∀ b i, y (repWire b i) = 0) ∧
      (∀ b i, y (witWire b i) = w b i)
  noiselessYES : ∀ s : Fin 2,
    let out := abnCircuitRangeApply (layers true) 0 D
      (embedBlockDataWitnessState dataWire witWire (fun _ => abnBasisKet 0)
        (fun _ z => ∏ i : Fin m, magicEigenVec s (z i)))
    IsUnitVec out ∧ ∀ y, out y ≠ 0 →
      (∀ b, y (accWire b) = s) ∧ (∀ b i, y (repWire b i) = s)

/-- A PSD matrix with a unit zero-energy vector and a strictly positive
eigenvalue at most B. Thus its first positive spectral gap is at most B,
not merely its smallest Rayleigh quotient. -/
def HasPositiveEigenvalueLE {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (B : ℝ) : Prop :=
  (∃ φ : ι → ℂ, IsUnitVec φ ∧ expVal H φ = 0) ∧
  ∃ hH : H.PosSemidef, ∃ j : ι,
    0 < hH.isHermitian.eigenvalues j ∧ hH.isHermitian.eigenvalues j ≤ B

/-- A selected-block logical-phase history, expressed in the native
shifted-EPR Bell basis. The phase acts only on that block's data wires,
changes its encoded phase on every displaced coset, and is inserted at
the actual memory layer. The Bell-coordinate formula fixes the test
state itself, so an unrelated excitation on spare wires cannot witness
this predicate. -/
def EncodedSpectralCircuit.SelectedPhaseExcitation {D L:ℕ}
    (W:EncodedSpectralCircuit D L) (δ:ℝ) (ψ:ABNVec (2^D) D) : Prop :=
  ∃ (b₀:Fin W.R) (s:ABNOut (2^D)→ℂ)
    (F:(Fin D×Fin (2^D)→ABNBellLabel)→ℕ→(ABNOut (2^D)→ℂ)),
    (∀ x,‖s x‖=1) ∧
    (∀ x y,(∀ i:Fin W.m,x (W.dataWire b₀ i)=y (W.dataWire b₀ i))→s x=s y) ∧
    (∀ x e,s (x+e) *
        embedBlockDataWitnessState W.dataWire W.witWire (fun _=>cssLogicalPhase W.code 0)
          (fun _=>abnBasisKet 0) x =
      s e * embedBlockDataWitnessState W.dataWire W.witWire
        (fun b=>cssLogicalPhase W.code (if b=b₀ then 1 else 0))
        (fun _=>abnBasisKet 0) x) ∧
    (∀ P,F P 0=abnBasisKet 0) ∧
    (∀ (P:Fin D×Fin (2^D)→ABNBellLabel) (ℓ:Fin D),
      F P (ℓ.1+1)=
        (if ℓ.1=6*L+1 then Matrix.diagonal s
          else abnLayerUnitary (W.layers false ℓ)) *ᵥ
        ((Matrix.of fun x y:ABNOut (2^D)=>
          ∏ j:Fin (2^D),((Real.sqrt 2:ℝ):ℂ)*(P (ℓ,j)).vec (y j,x j)) *ᵥ F P ℓ.1)) ∧
    (∀ x:ABNSystem (2^D) D,
      ψ x = ∑ P:Fin D×Fin (2^D)→ABNBellLabel,
        ((((Real.sqrt (1+3*δ^2))⁻¹)^(D*(2^D)) *
          δ^(Finset.univ.filter fun loc:Fin D×Fin (2^D)=>P loc≠.bI).card : ℝ):ℂ) *
        (∏ loc:Fin D×Fin (2^D),(P loc).vec (x.1 (loc.1,loc.2,0),x.1 (loc.1,loc.2,1))) *
        F P D x.2)

/-- The very same selected encoded history is orthogonal to the whole
parent kernel and has controlled energy before and after every permitted
check rescaling. -/
def EncodedSpectralCircuit.SelectedPhaseEnergyUpper {D L:ℕ}
    (W:EncodedSpectralCircuit D L) (hD:0<D) (δ B:ℝ) : Prop :=
  ∃ ψ:ABNVec (2^D) D,
    W.SelectedPhaseExcitation δ ψ ∧ IsUnitVec ψ ∧
    (∀ Φ:ABNVec (2^D) D,expVal (abnHParent hD W.a (W.layers false) δ) Φ=0→star Φ ⬝ᵥ ψ=0) ∧
    expVal (abnHParent hD W.a (W.layers false) δ) ψ≤B ∧
    ∀ (hInResc : Fin (2^D)→ABNMat (2^D) D)
      (hGateResc : Fin D→ABNTwoQubitGate (2^D)→ABNMat (2^D) D),
      (∀ j,j.1<W.a→IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j)) →
      (∀ ℓ g,g∈W.layers false ℓ→IsKernelNormOneRescaled
        (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) →
      expVal (abnRescaledHParent W.a (W.layers false) hInResc hGateResc) ψ≤B

/-- The positive gap bound for the actual unnormalized parent and for
every permitted individually kernel-exact positive contraction rescaling. -/
def EncodedSpectralCircuit.ParentGapUpper {D L : ℕ}
    (W : EncodedSpectralCircuit D L) (hD:0<D) (δ B:ℝ) : Prop :=
  HasPositiveEigenvalueLE (abnHParent hD W.a (W.layers false) δ) B ∧
  ∀ (hInResc : Fin (2^D)→ABNMat (2^D) D)
    (hGateResc : Fin D→ABNTwoQubitGate (2^D)→ABNMat (2^D) D),
    (∀ j,j.1<W.a→IsKernelNormOneRescaled (abnSingleInTerm hD j δ) (hInResc j)) →
    (∀ ℓ g,g∈W.layers false ℓ→IsKernelNormOneRescaled
      (abnGatePropTerm ℓ g δ) (hGateResc ℓ g)) →
    HasPositiveEigenvalueLE (abnRescaledHParent W.a (W.layers false) hInResc hGateResc) B

/-- A single-block localized excited history yields the true positive
parent spectral-gap upper bound, with the affected block width rather than
the global term count as prefactor. Both the macroscopic and the matched-rate
regime assert existence of actual circuits, not just schedule arithmetic. -/
def Claim.abn24_concatenated_parent_gap_upper_bound : Prop :=
  (∀ (D L:ℕ),1≤L→29*L+6<D→
    ∃ (hD:0<D) (W:EncodedSpectralCircuit D L),
      ∀ δ:ℝ,0<δ→δ≤1→27*(D:ℝ)*δ^2≤1/144→
        W.SelectedPhaseEnergyUpper hD δ ((W.M:ℝ)*(4*(135*(D:ℝ)*δ^2)^L)) ∧
        W.ParentGapUpper hD δ ((W.M:ℝ)*(4*(135*(D:ℝ)*δ^2)^L))) ∧
  ∀ (C₀ κ:ℝ),0<C₀→1/2<κ→∀ δ:ℕ→ℝ,
    (∀ D:ℕ,1≤D→0<δ D ∧ δ D≤C₀*(D:ℝ)^(-κ)) →
    ∃ D₁:ℕ,65≤D₁ ∧
      (∀ D≥D₁,
        ∃ (hD:0<D) (W:EncodedSpectralCircuit D (D/32)),
          W.ParentGapUpper hD (δ D)
            (Real.exp (-((2*κ-1)/1024)*(D:ℝ)*Real.log (D:ℝ)))) ∧
      (∀ (D L:ℕ),D₁≤D→1≤L→29*L+6<D→
        ∃ (hD:0<D) (W:EncodedSpectralCircuit D L),
          W.ParentGapUpper hD (δ D) ((W.M:ℝ)*(4*(135*(D:ℝ)*(δ D)^2)^L))) ∧
      ∀ α:ℝ,0<α→α<2*κ-1→∃ Dα:ℕ,D₁≤Dα ∧ ∀ D≥Dα,
        ∃ (L:ℕ) (hD:0<D) (W:EncodedSpectralCircuit D L),
          1≤L ∧ (D:ℝ)^α≤((2^(6*L):ℕ):ℝ) ∧
          (W.M:ℝ)≤1024*(D:ℝ)^α ∧
          400*(δ D)^2*(D:ℝ)≤(1/40:ℝ)/(W.M:ℝ) ∧
          W.ParentGapUpper hD (δ D)
            (Real.exp (-((2*κ-1)*α/(96*Real.log 2))*(Real.log (D:ℝ))^2))

end
end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

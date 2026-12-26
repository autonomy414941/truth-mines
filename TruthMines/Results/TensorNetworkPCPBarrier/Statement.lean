module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TruthMines.Core.InformationTheory.Quantum.TraceDistance
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators

/-!
# Spectral Collapse and Parameter Barriers for Tensor-Network Quantum PCP Gap Amplification

This package resolves the general spectral soundness question posed in Section 2.6 and Remark 9.4
of Mitali Bafna, Quynh T. Nguyen, and Tina Zhang, *Gap Amplification for Local Hamiltonians with
Combinatorial Soundness* (FOCS 2026, `arXiv:2610.04952v1`), and establishes an exact Bell-decoupling
spectral barrier for the tensor-network circuit-to-Hamiltonian construction (including Section 8's
low-Pauli-weight penalty `H^low`) of Anurag Anshu, Nikolas P. Breuckmann, and Quynh T. Nguyen,
*Circuit-to-Hamiltonian from tensor networks and fault tolerance* (STOC 2024, `arXiv:2309.16475v2`).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.Results.TensorNetworkPCPBarrier

noncomputable section

open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

/-! ## 1. Multi-qubit operators, Pauli strings, and exact PSD range projectors -/

/-- Complex matrix operator on the computational basis `Qubits W = (W → Fin 2)`. -/
abbrev Mat (W : Type) := Matrix (Qubits W) (Qubits W) ℂ

/-- Pure state vector on the multi-qubit register `W`. -/
abbrev Vec (W : Type) := Qubits W → ℂ

/-- Euclidean unit-norm predicate `∑ x, ‖ψ x‖^2 = 1`, matching `DensityMatrix.pureVec`. -/
def IsUnitVec {W : Type} [Fintype W] [DecidableEq W] (ψ : Vec W) : Prop :=
  ∑ x : Qubits W, ‖ψ x‖ ^ 2 = 1

/-- Real quantum expectation value `Re ⟨ψ | H | ψ⟩`. -/
def expVal {W : Type} [Fintype W] [DecidableEq W] (H : Mat W) (ψ : Vec W) : ℝ :=
  (star ψ ⬝ᵥ (H *ᵥ ψ)).re

/-- Multi-qubit locality predicate via `TruthMines.Core`'s `SupportedOperators.inflate`. -/
def IsSupportedOn {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) (A : Mat W) : Prop :=
  ∃ Aloc : Matrix (On S) (On S) ℂ, A = inflate (splitSites S) Aloc

/-- Orthogonal projector onto the range (`span`) of a positive-semidefinite matrix `M`,
defined spectrally via `1 - hermitianPosProj (-M)` from `TruthMines.Core`. -/
def rangeProj {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  if h : (-M).IsHermitian then 1 - hermitianPosProj h else 0

/-- Single-qubit Pauli basis `{I, X, Y, Z}`. -/
inductive SinglePauli : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- Explicit `2 × 2` complex matrix of a single-qubit Pauli operator. -/
def SinglePauli.mat : SinglePauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => !![1, 0; 0, 1]
  | .X => !![0, 1; 1, 0]
  | .Y => !![0, -Complex.I; Complex.I, 0]
  | .Z => !![1, 0; 0, -1]

/-- Tensor-product Pauli string operator on `Qubits W`. -/
def pauliStringOp {W : Type} [Fintype W] (P : W → SinglePauli) : Mat W :=
  Matrix.of fun x y => ∏ w : W, (P w).mat (x w) (y w)

/-- Non-identity wire support of a Pauli string `P`. -/
def pauliSupport {W : Type} [Fintype W] [DecidableEq W] (P : W → SinglePauli) : Finset W :=
  Finset.univ.filter fun w => P w ≠ SinglePauli.I

/-- The four cyclic stabilizer generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` of the `[[5, 1, 3]]` code. -/
def fiveQubitStabGen (k : Fin 4) : Fin 5 → SinglePauli :=
  match k with
  | ⟨0, _⟩ => ![.X, .Z, .Z, .X, .I]
  | ⟨1, _⟩ => ![.I, .X, .Z, .Z, .X]
  | ⟨2, _⟩ => ![.X, .I, .X, .Z, .Z]
  | ⟨3, _⟩ => ![.Z, .X, .I, .X, .Z]

/-- Orthogonal projector `∏_{k=0}^3 (I + S_k)/2` onto the `[[5, 1, 3]]` quantum code space. -/
def fiveQubitCodeProj : Mat (Fin 5) :=
  ((List.finRange 4).map fun k =>
    ((2⁻¹ : ℂ) • ((1 : Mat (Fin 5)) + pauliStringOp (fiveQubitStabGen k)))).prod

/-- Logical `Z_L = Z^{\otimes 5}` and `X_L = X^{\otimes 5}` of the `[[5, 1, 3]]` quantum code. -/
def fiveQubitLogicalZ : Mat (Fin 5) := pauliStringOp (fun _ => .Z)
def fiveQubitLogicalX : Mat (Fin 5) := pauliStringOp (fun _ => .X)

/-! ## 2. Exact `BNZ26` (FOCS 2026, `arXiv:2610.04952v1` §§8.2, 8.4, 9) Distributed Model -/

/-- An ordered pair of distinct qubit wires forming a teleportation gray-box EPR location. -/
structure EPRPair (W : Type) where
  fst : W
  snd : W
  ne : fst ≠ snd
  deriving DecidableEq

/-- The two-element wire set `{p.fst, p.snd}` of an EPR pair `p`. -/
def EPRPair.wires {W : Type} [DecidableEq W] (p : EPRPair W) : Finset W :=
  {p.fst, p.snd}

/-- All wires touched by a finite set of EPR pairs `B`. -/
def eprBlockWires {W : Type} [DecidableEq W] (B : Finset (EPRPair W)) : Finset W :=
  B.biUnion EPRPair.wires

/-- Pairwise wire-disjointness of a finite collection of EPR pairs. -/
def PairwiseWireDisjoint {W : Type} [DecidableEq W] (B : Finset (EPRPair W)) : Prop :=
  ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ p₂ → Disjoint p₁.wires p₂.wires

/-- Exact multi-pair Bell projector `|Φ_I⟩⟨Φ_I|^{⊗ B} ⊗ I` onto the standard maximally entangled
state `(|00⟩ + |11⟩)/√2` across every pair `p ∈ B` (`BNZ26` Eqs. 106–107). -/
def eprBlockProj {W : Type} [Fintype W] [DecidableEq W] (B : Finset (EPRPair W)) : Mat W :=
  Matrix.of fun x y =>
    if (∀ w : W, w ∉ eprBlockWires B → x w = y w) ∧
       (∀ p ∈ B, x p.fst = x p.snd ∧ y p.fst = y p.snd)
    then ((2 : ℂ)⁻¹) ^ B.card
    else 0

/-- Coarse-grained injectivity perturbation scale `δ / √(4^k - 1)` of `BNZ26` Eqs. (109)–(110). -/
def bnzScale (k : ℕ) (δ : ℝ) : ℝ :=
  if k = 0 then 1 else δ / Real.sqrt ((4 : ℝ) ^ k - 1)

/-- Perturbed vertex/edge EPR operator `Q = P + (δ / √(4^|B| - 1)) (I - P)` (`BNZ26` Eqs. 109–110). -/
def bnzPerturb {W : Type} [Fintype W] [DecidableEq W]
    (B : Finset (EPRPair W)) (δ : ℝ) : Mat W :=
  if B.card = 0 then 1
  else eprBlockProj B + ((bnzScale B.card δ : ℝ) : ℂ) • (1 - eprBlockProj B)

/-- Exact inverse operator `Λ = Q⁻¹ = P + (√(4^|B| - 1) / δ) (I - P)` (`BNZ26` §§8.2, 8.4). -/
def bnzLambda {W : Type} [Fintype W] [DecidableEq W]
    (B : Finset (EPRPair W)) (δ : ℝ) : Mat W :=
  if B.card = 0 then 1
  else eprBlockProj B + (((bnzScale B.card δ)⁻¹ : ℝ) : ℂ) • (1 - eprBlockProj B)

/-- Friendly noisy postselection operator `A_η^{⊗ M}` (`A_η = √(1 - η)|1⟩⟨1| + √η |0⟩⟨0|`,
`BNZ26` Eq. 52 & Eq. 145). At `η = 1/2`, `A_{1/2} = (1/√2) I`, recovering the zero-postselection
commuting construction of `BNZ26` Section 8.2 inside `rangeProj`. -/
def postSelectOp {W : Type} [Fintype W] [DecidableEq W] (M : Finset W) (η : ℝ) : Mat W :=
  Matrix.diagonal fun x =>
    ∏ w ∈ M, if x w = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else ((Real.sqrt η : ℝ) : ℂ)

/-- Inverse postselection operator `(A_η⁻¹)^{⊗ M}` (`BNZ26` Eq. 146). -/
def postSelectInvOp {W : Type} [Fintype W] [DecidableEq W] (M : Finset W) (η : ℝ) : Mat W :=
  Matrix.diagonal fun x =>
    ∏ w ∈ M, if x w = 1 then (((Real.sqrt (1 - η))⁻¹ : ℝ) : ℂ) else (((Real.sqrt η)⁻¹ : ℝ) : ℂ)

/-- Distributed tensor-network protocol specification on an unweighted multigraph `(V, E)` over
physical qubit wires `W` partitioned across vertex qudits (`BNZ26` Sections 8.2, 8.4, and 9). -/
structure BNZ26Protocol (V E W : Type) [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W] where
  src : E → V
  dst : E → V
  owner : W → V
  suppV : V → Finset (EPRPair W)
  suppE : E → Finset (EPRPair W)
  measV : V → Finset W
  pi0V : V → Mat W
  pi0E : E → Mat W
  hout : V → Mat W

/-- Physical wires belonging to vertex qudit `v ∈ V`. -/
def BNZ26Protocol.vertexWires {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (v : V) : Finset W :=
  Finset.univ.filter fun w => P.owner w = v

/-- Physical wires belonging to the two endpoint qudits `{src e, dst e}` of edge `e ∈ E`. -/
def BNZ26Protocol.edgeWires {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (e : E) : Finset W :=
  Finset.univ.filter fun w => P.owner w = P.src e ∨ P.owner w = P.dst e

/-- Union of all gray-box EPR pairs across all vertices and edges of `P`. -/
def BNZ26Protocol.allGrayPairs {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) : Finset (EPRPair W) :=
  (Finset.univ.biUnion P.suppV) ∪ (Finset.univ.biUnion P.suppE)

/-- Union of all measurement output wires `⋃_v M_v` of `P`. -/
def BNZ26Protocol.allMeasWires {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) : Finset W :=
  Finset.univ.biUnion P.measV

/-- Structural validity of a `BNZ26` distributed tensor-network protocol (`BNZ26` §§8.2, 8.4, 9):
disjoint vertex/edge gray-box supports, 1-vertex and 2-vertex operator locality, orthogonal
pre-`Q` and output projections, and existence of a noiseless pre-`Q` computation state `Φ0`
satisfying Claim 8.1 / Claim 8.5 compatibility. -/
structure ValidBNZ26Protocol {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) : Prop where
  card_V_pos : 0 < Fintype.card V
  card_E_pos : 0 < Fintype.card E
  edge_ne : ∀ e : E, P.src e ≠ P.dst e
  suppV_sub : ∀ v : V, eprBlockWires (P.suppV v) ⊆ P.vertexWires v
  suppE_sub : ∀ e : E, eprBlockWires (P.suppE e) ⊆ P.edgeWires e
  measV_sub : ∀ v : V, P.measV v ⊆ P.vertexWires v
  gray_pairwise_disjoint : PairwiseWireDisjoint P.allGrayPairs
  suppV_disjoint : ∀ v₁ v₂ : V, v₁ ≠ v₂ → Disjoint (P.suppV v₁) (P.suppV v₂)
  suppE_disjoint : ∀ e₁ e₂ : E, e₁ ≠ e₂ → Disjoint (P.suppE e₁) (P.suppE e₂)
  suppVE_disjoint : ∀ (v : V) (e : E), Disjoint (P.suppV v) (P.suppE e)
  gray_meas_disjoint : Disjoint (eprBlockWires P.allGrayPairs) P.allMeasWires
  pi0V_local : ∀ v : V, IsSupportedOn (P.vertexWires v) (P.pi0V v)
  pi0E_local : ∀ e : E, IsSupportedOn (P.edgeWires e) (P.pi0E e)
  hout_local : ∀ v : V, IsSupportedOn (P.measV v) (P.hout v)
  pi0V_proj : ∀ v : V, IsStarProjection (P.pi0V v)
  pi0E_proj : ∀ e : E, IsStarProjection (P.pi0E e)
  hout_proj : ∀ v : V, IsStarProjection (P.hout v)
  pi0V_disjoint_suppE : ∀ (v : V) (e : E),
    Commute (P.pi0V v) (eprBlockProj (P.suppE e))
  pi0E_disjoint_other_suppE : ∀ e e' : E, e ≠ e' →
    Commute (P.pi0E e) (eprBlockProj (P.suppE e'))
  noiseless_witness : ∃ Φ0 : Vec W, IsUnitVec Φ0 ∧
    (∀ v : V, P.pi0V v *ᵥ Φ0 = Φ0) ∧ (∀ e : E, P.pi0E e *ᵥ Φ0 = Φ0)

/-- Sandwiched vertex PSD operator `(A_v⁻¹ Λ_v (I - Π_v^0) Λ_v A_v⁻¹)` inside `BNZ26` Eqs. 112 & 146. -/
def BNZ26Protocol.hvRaw {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv η : ℝ) (v : V) : Mat W :=
  let Ainv := postSelectInvOp (P.measV v) η
  let Λv := bnzLambda (P.suppV v) δv
  Ainv * Λv * (1 - P.pi0V v) * Λv * Ainv

/-- Vertex range-projector term `h'_v = span(...)` (`BNZ26` Eq. 112 at `η = 1/2`, Eq. 146 general). -/
def BNZ26Protocol.hvTerm {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv η : ℝ) (v : V) : Mat W :=
  rangeProj (P.hvRaw δv η v)

/-- Sandwiched edge PSD operator `(A_{u,v}⁻¹ Λ_u Λ_v Λ_e (I - Π_{u,v,e}^0) Λ_e Λ_v Λ_u A_{u,v}⁻¹)`
inside `BNZ26` Eq. 111 & §8.4. -/
def BNZ26Protocol.heRaw {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv δe η : ℝ) (e : E) : Mat W :=
  let u := P.src e
  let v := P.dst e
  let Ainv := postSelectInvOp (P.measV u ∪ P.measV v) η
  let Λ := bnzLambda (P.suppV u) δv * bnzLambda (P.suppV v) δv * bnzLambda (P.suppE e) δe
  Ainv * Λ * (1 - P.pi0E e) * Λ * Ainv

/-- Edge range-projector term `h_e = span(...)` (`BNZ26` Eq. 111 & §8.4). -/
def BNZ26Protocol.heTerm {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv δe η : ℝ) (e : E) : Mat W :=
  rangeProj (P.heRaw δv δe η e)

/-- Tensor-network parent Hamiltonian `H_TN = (1/(2|V|)) ∑_v h'_v + (1/(2|E|)) ∑_e h_e`
(`BNZ26` Eqs. 113 & 147). -/
def BNZ26Protocol.HTN {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv δe η : ℝ) : Mat W :=
  (((1 / (2 * (Fintype.card V : ℝ))) : ℝ) : ℂ) • (∑ v : V, P.hvTerm δv η v) +
  (((1 / (2 * (Fintype.card E : ℝ))) : ℝ) : ℂ) • (∑ e : E, P.heTerm δv δe η e)

/-- Output 2-local projector Hamiltonian `H = H_TN + E_{v ∼ V} h_v^out` (`BNZ26` Section 9, p. 106). -/
def BNZ26Protocol.Htotal {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv δe η : ℝ) : Mat W :=
  P.HTN δv δe η + (((1 / (Fintype.card V : ℝ)) : ℝ) : ℂ) • (∑ v : V, P.hout v)

/-- Combinatorial violation energy of a state `ψ` (`BNZ26` Definition 1.1 & Definition 9.2):
weighted measure of constraints in `H = H_TN + E_v h_v^out` violated by `ψ` (`h *ᵥ ψ ≠ 0`). -/
def BNZ26Protocol.combEnergy {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (δv δe η : ℝ) (ψ : Vec W) : ℝ :=
  (1 / (2 * (Fintype.card V : ℝ))) *
    ((Finset.univ.filter fun v : V => P.hvTerm δv η v *ᵥ ψ ≠ 0).card : ℝ) +
  (1 / (2 * (Fintype.card E : ℝ))) *
    ((Finset.univ.filter fun e : E => P.heTerm δv δe η e *ᵥ ψ ≠ 0).card : ℝ) +
  (1 / (Fintype.card V : ℝ)) *
    ((Finset.univ.filter fun v : V => P.hout v *ᵥ ψ ≠ 0).card : ℝ)

/-- Local clean-readout teleportation witness for a global decoupled Bell-product candidate `Ψdec`
on `P`: `Ψdec` lies in `Im(eprBlockProj P.allGrayPairs)` with output penalty at most `εyes`, and for
each vertex `v` and edge `e = (u, v)`, `pi0V v` (resp. `pi0E e`) contains a pre-`Q`, pre-`A` local
execution state `φ` whose ideal Bell contraction reproduces `A⁻¹ Ψdec` with unitary teleportation
branch weights bounded by `4^{|B|} - 1` on each touched gray-box block `B`. -/
structure LocalCleanReadout {V E W : Type} [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (η : ℝ) (Cmax : ℕ) (εyes : ℝ) (Ψdec : Vec W) : Prop where
  unit_Ψ : IsUnitVec Ψdec
  meas_card_le : ∀ v : V, (P.measV v).card ≤ Cmax
  gray_fixed : eprBlockProj P.allGrayPairs *ᵥ Ψdec = Ψdec
  out_energy_le : (1 / (Fintype.card V : ℝ)) * (∑ v : V, expVal (P.hout v) Ψdec) ≤ εyes
  vertex_clean : ∀ v : V, ∃ (φv : Vec W) (αv : ℝ),
    0 < αv ∧
    P.pi0V v *ᵥ φv = φv ∧
    eprBlockProj (P.suppV v) *ᵥ φv =
      (αv : ℂ) • (postSelectInvOp (P.measV v) η *ᵥ Ψdec) ∧
    expVal (1 : Mat W) ((1 - eprBlockProj (P.suppV v)) *ᵥ φv) ≤
      ((4 : ℝ) ^ (P.suppV v).card - 1) * expVal (1 : Mat W) (eprBlockProj (P.suppV v) *ᵥ φv)
  edge_clean : ∀ e : E, ∃ (φe : Vec W) (αe : ℝ),
    let u := P.src e
    let v := P.dst e
    let Muv := P.measV u ∪ P.measV v
    0 < αe ∧
    P.pi0E e *ᵥ φe = φe ∧
    (eprBlockProj (P.suppV u) * eprBlockProj (P.suppV v) * eprBlockProj (P.suppE e)) *ᵥ φe =
      (αe : ℂ) • (postSelectInvOp Muv η *ᵥ Ψdec) ∧
    ∀ (su sv se : Bool),
      let Pu := if su then (1 - eprBlockProj (P.suppV u)) else eprBlockProj (P.suppV u)
      let Pv := if sv then (1 - eprBlockProj (P.suppV v)) else eprBlockProj (P.suppV v)
      let Pe := if se then (1 - eprBlockProj (P.suppE e)) else eprBlockProj (P.suppE e)
      expVal (1 : Mat W) ((Pu * Pv * Pe) *ᵥ φe) ≤
        (if su then ((4 : ℝ) ^ (P.suppV u).card - 1) else 1) *
        (if sv then ((4 : ℝ) ^ (P.suppV v).card - 1) else 1) *
        (if se then ((4 : ℝ) ^ (P.suppE e).card - 1) else 1) *
        expVal (1 : Mat W)
          ((eprBlockProj (P.suppV u) * eprBlockProj (P.suppV v) * eprBlockProj (P.suppE e)) *ᵥ φe)

/-! ## 3. Exact `ABN24` (STOC 2024, `arXiv:2309.16475v2`) Model with `H^low` and Def. 4.2 `adv_ε(W)` -/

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

/-- The four real Bell labels `P = {I, X, XZ, Z}` of `ABN24` Section 2.1 (p. 5). -/
inductive ABNBellLabel : Type
  | bI | bX | bXZ | bZ
  deriving DecidableEq

/-- Explicit 2-qubit Bell vector `|Φ_p⟩ = (I ⊗ p) |Φ_I⟩` for `p ∈ {I, X, XZ, Z}`. -/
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
    if x.2 = y.2 ∧ (∀ (ℓ' : Fin D) (j' : Fin n) (h : Fin 2), (ℓ', j') ≠ (ℓ, j) → x.1 (ℓ', j', h) = y.1 (ℓ', j', h))
    then p.vec (x.1 (ℓ, j, 0), x.1 (ℓ, j, 1)) * star (p.vec (y.1 (ℓ, j, 0), y.1 (ℓ, j, 1)))
    else 0

/-- Local inverse map `Λ = δ |Φ_I⟩⟨Φ_I| + ∑_{p ≠ I} |Φ_p⟩⟨Φ_p|` at shifted EPR `(ℓ, j)`
(`ABN24` Definition 2.2, p. 7 & Eq. 11, p. 14). -/
def abnLambda {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) : ABNMat n D :=
  (δ : ℂ) • abnBellProj ℓ j .bI +
    (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ)

/-- Local injective map `Q = |Φ_I⟩⟨Φ_I| + δ ∑_{p ≠ I} |Φ_p⟩⟨Φ_p|` at shifted EPR `(ℓ, j)`
(`ABN24` Eq. 5, p. 6). -/
def abnQ {n D : ℕ} (ℓ : Fin D) (j : Fin n) (δ : ℝ) : ABNMat n D :=
  abnBellProj ℓ j .bI +
    (δ : ℂ) • (abnBellProj ℓ j .bX + abnBellProj ℓ j .bXZ + abnBellProj ℓ j .bZ)

/-- Initialization penalty `H_in = ∑_{j < a} Λ_{0,j} (|1⟩⟨1|_{A_{0,j}} ⊗ I) Λ_{0,j}`
(`ABN24` Definition 2.2, p. 7). -/
def abnHIn {n D : ℕ} (hD : 0 < D) (a : ℕ) (δ : ℝ) : ABNMat n D :=
  let ℓ0 : Fin D := ⟨0, hD⟩
  ∑ j : Fin n,
    if j.1 < a then
      let P1 : ABNMat n D := Matrix.diagonal fun x => if x.1 (ℓ0, j, 0) = 1 then 1 else 0
      abnLambda ℓ0 j δ * P1 * abnLambda ℓ0 j δ
    else 0

/-- Elementary 1-qubit or 2-qubit unitary gate specification in an `n`-qubit circuit layer. -/
inductive ABNGate (n : ℕ) : Type
  | oneQ (j : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ)
  | twoQ (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

/-- Logical `n`-qubit operator induced on `ABNOut n` by a single gate `g`. -/
def abnGateUnitary {n : ℕ} (g : ABNGate n) : Matrix (ABNOut n) (ABNOut n) ℂ :=
  match g with
  | .oneQ j U =>
      Matrix.of fun x y =>
        if ∀ w : Fin n, w ≠ j → x w = y w then U (x j) (y j) else 0
  | .twoQ j₁ j₂ _ U =>
      Matrix.of fun x y =>
        if ∀ w : Fin n, w ≠ j₁ → w ≠ j₂ → x w = y w
        then U (x j₁, x j₂) (y j₁, y j₂) else 0

/-- Propagation term `h_U` for gate `g` in layer `ℓ : Fin D` (`ABN24` Definition 2.2, p. 7 & Fig. 4). -/
def abnGatePropTerm {n D : ℕ} (ℓ : Fin D) (g : ABNGate n) (δ : ℝ) : ABNMat n D :=
  match g with
  | .oneQ j U =>
      if hlt : ℓ.1 + 1 < D then
        let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
        let Pchoi : ABNMat n D := Matrix.of fun x y =>
          if x.2 = y.2 ∧
             (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
               (l, w, h) ≠ (ℓ, j, 1) → (l, w, h) ≠ (ℓ', j, 0) → x.1 (l, w, h) = y.1 (l, w, h))
          then (2⁻¹ : ℂ) * U (x.1 (ℓ', j, 0)) (x.1 (ℓ, j, 1)) *
               star (U (y.1 (ℓ', j, 0)) (y.1 (ℓ, j, 1)))
          else 0
        let Λ := abnLambda ℓ j δ * abnLambda ℓ' j δ
        Λ * (1 - Pchoi) * Λ
      else
        let Pchoi : ABNMat n D := Matrix.of fun x y =>
          if (∀ w : Fin n, w ≠ j → x.2 w = y.2 w) ∧
             (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
               (l, w, h) ≠ (ℓ, j, 1) → x.1 (l, w, h) = y.1 (l, w, h))
          then (2⁻¹ : ℂ) * U (x.2 j) (x.1 (ℓ, j, 1)) * star (U (y.2 j) (y.1 (ℓ, j, 1)))
          else 0
        let Λ := abnLambda ℓ j δ
        Λ * (1 - Pchoi) * Λ
  | .twoQ j₁ j₂ _ U =>
      if hlt : ℓ.1 + 1 < D then
        let ℓ' : Fin D := ⟨ℓ.1 + 1, hlt⟩
        let Pchoi : ABNMat n D := Matrix.of fun x y =>
          if x.2 = y.2 ∧
             (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
               (l, w, h) ≠ (ℓ, j₁, 1) → (l, w, h) ≠ (ℓ, j₂, 1) →
               (l, w, h) ≠ (ℓ', j₁, 0) → (l, w, h) ≠ (ℓ', j₂, 0) →
               x.1 (l, w, h) = y.1 (l, w, h))
          then (4⁻¹ : ℂ) *
               U (x.1 (ℓ', j₁, 0), x.1 (ℓ', j₂, 0)) (x.1 (ℓ, j₁, 1), x.1 (ℓ, j₂, 1)) *
               star (U (y.1 (ℓ', j₁, 0), y.1 (ℓ', j₂, 0)) (y.1 (ℓ, j₁, 1), y.1 (ℓ, j₂, 1)))
          else 0
        let Λ := abnLambda ℓ j₁ δ * abnLambda ℓ j₂ δ * abnLambda ℓ' j₁ δ * abnLambda ℓ' j₂ δ
        Λ * (1 - Pchoi) * Λ
      else
        let Pchoi : ABNMat n D := Matrix.of fun x y =>
          if (∀ w : Fin n, w ≠ j₁ → w ≠ j₂ → x.2 w = y.2 w) ∧
             (∀ (l : Fin D) (w : Fin n) (h : Fin 2),
               (l, w, h) ≠ (ℓ, j₁, 1) → (l, w, h) ≠ (ℓ, j₂, 1) →
               x.1 (l, w, h) = y.1 (l, w, h))
          then (4⁻¹ : ℂ) *
               U (x.2 j₁, x.2 j₂) (x.1 (ℓ, j₁, 1), x.1 (ℓ, j₂, 1)) *
               star (U (y.2 j₁, y.2 j₂) (y.1 (ℓ, j₁, 1), y.1 (ℓ, j₂, 1)))
          else 0
        let Λ := abnLambda ℓ j₁ δ * abnLambda ℓ j₂ δ
        Λ * (1 - Pchoi) * Λ

/-- Total parent Hamiltonian `H_parent = H_in + H_prop` (`ABN24` Definition 2.2, p. 7). -/
def abnHParent {n D : ℕ} (hD : 0 < D) (a : ℕ) (layers : Fin D → List (ABNGate n)) (δ : ℝ) :
    ABNMat n D :=
  abnHIn hD a δ + ∑ ℓ : Fin D, ((layers ℓ).map fun g => abnGatePropTerm ℓ g δ).sum

/-- Region high-Pauli-weight projector `h_A^low = ∑_{P⃗ ∈ P^A : |P⃗| ≥ τ} |Φ_{P⃗}⟩⟨Φ_{P⃗}|`
(`ABN24` Section 8, p. 39), defined inductively via dynamic programming over `A` as the exact
orthogonal complement of `∑_{|P⃗| < τ} |Φ_{P⃗}⟩⟨Φ_{P⃗}|` in the commuting shifted-EPR Bell basis. -/
def abnLowWeightCountProj {n D : ℕ} : List (Fin D × Fin n) → ℕ → ABNMat n D
  | [], 0 => 1
  | [], _ + 1 => 0
  | (ℓ, j) :: rest, 0 =>
      abnBellProj ℓ j .bI * abnLowWeightCountProj rest 0
  | (ℓ, j) :: rest, k + 1 =>
      abnBellProj ℓ j .bI * abnLowWeightCountProj rest (k + 1) +
      (1 - abnBellProj ℓ j .bI) * abnLowWeightCountProj rest k

/-- High-Pauli-weight penalty `h_A^low` on EPR region `A` with threshold `τ` (`ABN24` p. 39). -/
def abnRegionHighWeightProj {n D : ℕ} (A : List (Fin D × Fin n)) (τ : ℕ) : ABNMat n D :=
  1 - ∑ k ∈ Finset.range τ, abnLowWeightCountProj A k

/-- Section 8 low-Pauli-weight Hamiltonian `H^low = (1/m) ∑_i h_{A_i}^low` (`ABN24` p. 39). -/
def abnHLow {n D : ℕ} (regions : List (List (Fin D × Fin n))) (τ : ℕ) : ABNMat n D :=
  if regions.length = 0 then 0
  else (((1 / (regions.length : ℝ)) : ℝ) : ℂ) •
    (regions.map fun A => abnRegionHighWeightProj A τ).sum

/-- Reduced density matrix `ψ_out = Tr_bulk(|Ψ⟩⟨Ψ|)` on the output column (`ABN24` Theorem 4.3). -/
def abnOutputState {n D : ℕ} {Ψ : ABNVec n D}
    (hΨ : ∑ x : ABNSystem n D, ‖Ψ x‖ ^ 2 = 1) : DensityMatrix (ABNOut n) where
  mat := partialTraceLeft (DensityMatrix.pureVec hΨ).mat
  posSemidef := posSemidef_partialTraceLeft (DensityMatrix.pureVec hΨ).posSemidef
  trace_one := by
    rw [trace_partialTraceLeft]
    exact (DensityMatrix.pureVec hΨ).trace_one

/-- Initial state validity `|0^a⟩ ⊗ |ξ⟩` on `n` wires (`ABN24` Section 4.1, p. 13). -/
def ABNInitValid {n : ℕ} (a : ℕ) (ξ : ABNOut n → ℂ) : Prop :=
  ∀ x : ABNOut n, (∃ j : Fin n, j.1 < a ∧ x j ≠ 0) → ξ x = 0

/--Sequential noisy circuit execution `E_D W_{D-1} ... E_1 W_0 E_0 |ξ⟩` (`ABN24` Def. 4.2). -/
def abnNoisyCircuitApply {n : ℕ} :
    ∀ (d : ℕ), (Fin d → List (ABNGate n)) → (Fin (d + 1) → (Fin n → SinglePauli)) →
      (ABNOut n → ℂ) → (ABNOut n → ℂ)
  | 0, _, E, ξ => pauliStringOp (E 0) *ᵥ ξ
  | d + 1, layers, E, ξ =>
      let prev := abnNoisyCircuitApply d (fun i => layers i.castSucc)
        (fun i => E i.castSucc) ξ
      let Wlast := ((layers (Fin.last d)).map abnGateUnitary).prod
      pauliStringOp (E (Fin.last (d + 1))) *ᵥ (Wlast *ᵥ prev)

/-- Exact Definition 4.2 adversarial computation subspace `adv_ε(W)` (`ABN24` p. 13):
linear span of all coherent Pauli-error superpositions `E_D W_D ... E_1 W_1 E_0 (|0^a⟩|ξ⟩)`
over all fault location sets `S_0, ..., S_D ⊆ [n]` with `∑_{ℓ=0}^D |S_ℓ| ≤ ε * n`. -/
def ABN24AdvSubspace {n D : ℕ} (layers : Fin D → List (ABNGate n)) (a : ℕ) (ε : ℝ) :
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
def IsABN24NoisyMixed {n D : ℕ} (layers : Fin D → List (ABNGate n)) (a : ℕ) (ε : ℝ)
    (ρ : DensityMatrix (ABNOut n)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (ψ : Fin k → (ABNOut n → ℂ))
    (hψ : ∀ r : Fin k, ∑ x : ABNOut n, ‖ψ r x‖ ^ 2 = 1),
    (∀ r : Fin k, 0 ≤ w r) ∧
    (∑ r : Fin k, w r = 1) ∧
    (∀ r : Fin k, ψ r ∈ ABN24AdvSubspace layers a ε) ∧
    ρ.mat = ∑ r : Fin k, (w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat

/-! ## 4. Main Claims -/

/-- **Headline Claim 1 (`[[5, 1, 3]]` Stabilizer Cleaning & Secret-Shared `BNZ26` Collapse):**
(a) On the concrete `[[5, 1, 3]]` quantum error-correcting code, there exist orthonormal codewords
`|0_L⟩, |1_L⟩` (`fiveQubitCodeProj *ᵥ |b_L⟩ = |b_L⟩`, `Z_L |0_L⟩ = |0_L⟩`, `Z_L |1_L⟩ = -|1_L⟩`,
`X_L |0_L⟩ = |1_L⟩`) such that for every pair of shares `{u, v} ⊆ Fin 5`, some Pauli string `P`
with `P u = I` and `P v = I` satisfies `P |0_L⟩ = |1_L⟩` and `P |1_L⟩ = |0_L⟩` with exact `+1`
phase—hence every 2-qubit operator supported on `{u, v}` has identical expectation value on
`|0_L⟩` and `|1_L⟩`; and
(b) Instantiating `BNZ26` Section 8.2 (`η = 1/2`, zero postselection) on the explicit 7-vertex,
10-edge `[[5, 1, 3]]`-secret-shared distributed readout NO-instance (encoder vertex `v_enc`, five
distinct share-holder vertices `v_0..v_4`, and readout vertex `v_read`) yields a valid 2-local
projector Hamiltonian whose `H_TN` is frustration-free, whose combinatorial energy is at least
`1 / 20` on every multi-qubit state, and whose spectral ground energy collapses to at most
`(1 / 2) * δv ^ 2 + (1 / 2) * ((1 + δv ^ 2) ^ 2 * (1 + δe ^ 2) - 1)` for all `δv > 0` and `δe > 0`. -/
def Claim.five_qubit_cleaning_and_bnz26_secret_shared_collapse : Prop :=
  (∃ (ψ0 ψ1 : Vec (Fin 5)),
    IsUnitVec ψ0 ∧ IsUnitVec ψ1 ∧ star ψ0 ⬝ᵥ ψ1 = 0 ∧
    fiveQubitCodeProj *ᵥ ψ0 = ψ0 ∧ fiveQubitCodeProj *ᵥ ψ1 = ψ1 ∧
    fiveQubitLogicalZ *ᵥ ψ0 = ψ0 ∧ fiveQubitLogicalZ *ᵥ ψ1 = -ψ1 ∧
    fiveQubitLogicalX *ᵥ ψ0 = ψ1 ∧
    (∀ u v : Fin 5, ∃ P : Fin 5 → SinglePauli,
      P u = .I ∧ P v = .I ∧
      pauliStringOp P *ᵥ ψ0 = ψ1 ∧ pauliStringOp P *ᵥ ψ1 = ψ0) ∧
    (∀ (u v : Fin 5) (A : Mat (Fin 5)),
      IsSupportedOn ({u, v} : Finset (Fin 5)) A → expVal A ψ0 = expVal A ψ1)) ∧
  (∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
     (P : BNZ26Protocol (Fin 7) (Fin 10) W),
    ValidBNZ26Protocol P ∧
    ∀ δv δe : ℝ, 0 < δv → 0 < δe →
      (∃ Ψgs : Vec W, IsUnitVec Ψgs ∧ expVal (P.HTN δv δe (1 / 2)) Ψgs = 0) ∧
      (∀ ψ : Vec W, IsUnitVec ψ → (1 / 20 : ℝ) ≤ P.combEnergy δv δe (1 / 2) ψ) ∧
      (∃ Ψcheat : Vec W, IsUnitVec Ψcheat ∧
        expVal (P.Htotal δv δe (1 / 2)) Ψcheat ≤
          (1 / 2 : ℝ) * δv ^ 2 + (1 / 2 : ℝ) * ((1 + δv ^ 2) ^ 2 * (1 + δe ^ 2) - 1)))

/-- **Headline Claim 2 (General `BNZ26` §§8.2, 8.4 & Theorem 9.3 Readout Spectral Collapse):**
For every valid `BNZ26` distributed tensor-network protocol `P` admitting a local clean-readout
witness `Ψdec` (`0 < η ≤ 1 / 2`, covering both the Section 8.2 zero-postselection commuting case
`η = 1 / 2` where `(1 - η) / η = 1` and the Section 8.4 / Remark 9.4 friendly-postselection general
non-commuting case), and for all `δv > 0, δe > 0`:
1. `H_TN` is frustration-free (`∃ Ψgs, IsUnitVec Ψgs ∧ expVal (P.HTN δv δe η) Ψgs = 0`), and every
   vertex and edge term `hvTerm`, `heTerm` is a genuine 1-vertex or 2-vertex orthogonal projection;
2. Independently of how large the combinatorial violation gap `inf_ψ combEnergy ψ` is, `Ψdec`
   bounds the true spectral energy of `P.Htotal δv δe η` from above by
   `(1 / 2) * ((1 - η) / η) ^ Cmax * δv ^ 2 + (1 / 2) * ((1 - η) / η) ^ (2 * Cmax) * ((1 + δv ^ 2) ^ 2 * (1 + δe ^ 2) - 1) + εyes`. -/
def Claim.bnz26_distributed_readout_spectral_collapse : Prop :=
  ∀ (V E W : Type) [Fintype V] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq E] [DecidableEq W]
    (P : BNZ26Protocol V E W) (_ : ValidBNZ26Protocol P)
    (δv δe η εyes : ℝ) (Cmax : ℕ) (Ψdec : Vec W),
    0 < δv → 0 < δe → 0 < η → η ≤ 1 / 2 →
    LocalCleanReadout P η Cmax εyes Ψdec →
    (∃ Ψgs : Vec W, IsUnitVec Ψgs ∧ expVal (P.HTN δv δe η) Ψgs = 0) ∧
    (∀ v : V, IsStarProjection (P.hvTerm δv η v) ∧
      IsSupportedOn (P.vertexWires v) (P.hvTerm δv η v)) ∧
    (∀ e : E, IsStarProjection (P.heTerm δv δe η e) ∧
      IsSupportedOn (P.edgeWires e) (P.heTerm δv δe η e)) ∧
    expVal (P.Htotal δv δe η) Ψdec ≤
      (1 / 2 : ℝ) * (((1 - η) / η) ^ Cmax) * δv ^ 2 +
      (1 / 2 : ℝ) * (((1 - η) / η) ^ (2 * Cmax)) *
        ((1 + δv ^ 2) ^ 2 * (1 + δe ^ 2) - 1) + εyes

/-- **Headline Claim 3 (Unconditional Growing-Size Constant-`δ` Degree Collapse & `η < 1/2` Catch-22):**
1. *(Unconditional Infinite Growing-`N` Family, Even at Fixed Constant `δ = 1`)*: For every
   replication count `R ≥ 1` (`|V| = 3 * R` vertices, `|E| = 2 * R` edges, graph degree `≤ 2`) and
   every communication channel multiplicity `K ≥ 1`, there exists an explicit valid zero-postselection
   `BNZ26` Section 8.2 protocol `P` (`η = 1 / 2`) such that for every `δ > 0` (including fixed
   constant `δ = 1`):
   - `H_TN` is frustration-free,
   - every arbitrarily entangled multi-qubit unit vector `ψ` satisfies `1 / 4 ≤ P.combEnergy δ δ (1/2) ψ`,
   - yet there exists a unit vector `Ψdec` with
     `expVal (P.Htotal δ δ (1/2)) Ψdec ≤ 3 * (2 : ℝ) ^ (-(K : ℤ)) * δ ^ 2`;
2. *(Friendly-Postselection All-`δ` Catch-22 for `0 < η < 1 / 2`, Section 8.4 & Remark 9.4)*: For
   every `0 < η < 1 / 2` and every measurement multiplicity `C ≥ 1`, there exist valid `BNZ26`
   YES/NO instances `P_yes, P_no` (`|measV| ≤ C`) such that for every `δ > 0`, every `H_TN` ground
   state `Ψyes` of `P_yes` incurs output energy at least
   `(1 / 3) * ((2 * δ ^ 2 * ((1 - η) / η) ^ C) / (3 + δ ^ 2 + 2 * δ ^ 2 * ((1 - η) / η) ^ C))`
   while `P_no` (despite constant combinatorial energy `≥ 1 / 4`) admits a unit vector `Ψno` with
   spectral energy at most `3 * (((1 - η) / η) ^ C) * δ ^ 2`. -/
def Claim.bnz26_unconditional_infinite_family_and_parameter_catch22 : Prop :=
  (∀ (R K : ℕ), 1 ≤ R → 1 ≤ K →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (P : BNZ26Protocol (Fin (3 * R)) (Fin (2 * R)) W),
      ValidBNZ26Protocol P ∧
      (∀ v : Fin (3 * R),
        ((Finset.univ.filter fun e : Fin (2 * R) => P.src e = v ∨ P.dst e = v).card) ≤ 2) ∧
      ∀ δ : ℝ, 0 < δ →
        (∃ Ψgs : Vec W, IsUnitVec Ψgs ∧ expVal (P.HTN δ δ (1 / 2)) Ψgs = 0) ∧
        (∀ ψ : Vec W, IsUnitVec ψ → (1 / 4 : ℝ) ≤ P.combEnergy δ δ (1 / 2) ψ) ∧
        (∃ Ψdec : Vec W, IsUnitVec Ψdec ∧
          expVal (P.Htotal δ δ (1 / 2)) Ψdec ≤ 3 * ((2 : ℝ) ^ (-(K : ℤ))) * δ ^ 2)) ∧
  (∀ (η : ℝ) (C : ℕ), 0 < η → η < 1 / 2 → 1 ≤ C →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (Pyes Pno : BNZ26Protocol (Fin 3) (Fin 2) W),
      ValidBNZ26Protocol Pyes ∧ ValidBNZ26Protocol Pno ∧
      (∀ v : Fin 3, (Pyes.measV v).card ≤ C ∧ (Pno.measV v).card ≤ C) ∧
      ∀ δ : ℝ, 0 < δ →
        (∀ Ψyes : Vec W, IsUnitVec Ψyes → expVal (Pyes.HTN δ δ η) Ψyes = 0 →
          (1 / 3 : ℝ) * ((2 * δ ^ 2 * ((1 - η) / η) ^ C) /
              (3 + δ ^ 2 + 2 * δ ^ 2 * ((1 - η) / η) ^ C)) ≤
            expVal (Pyes.Htotal δ δ η) Ψyes) ∧
        (∀ ψ : Vec W, IsUnitVec ψ → (1 / 4 : ℝ) ≤ Pno.combEnergy δ δ η ψ) ∧
        (∃ Ψno : Vec W, IsUnitVec Ψno ∧
          expVal (Pno.Htotal δ δ η) Ψno ≤ 3 * (((1 - η) / η) ^ C) * δ ^ 2))

/-- **Headline Claim 4 (`ABN24` Parent + Section 8 `H^low` Polynomial Spectral Collapse vs. Exact Def. 4.2):**
For every qubit width `n ≥ 2`, circuit depth `D ≥ 2` (`hD : 0 < D`), injectivity parameter
`0 < δ < 1`, non-empty EPR region family `regions`, and Pauli-weight threshold `τ ≥ 1`, there exists
an explicit `n`-qubit depth-`D` entangling brickwork circuit `layers` (using `2`-qubit `CZ · SWAP`
and `1`-qubit gates, all unitary, with all `a = n` wires initialized to `|0^n⟩`) such that:
1. `abnHParent hD n layers δ` is positive-semidefinite and frustration-free (admitting a normalized
   zero-energy ground state `Ψgs`);
2. Yet there exists an explicit normalized state `Ψcheat` (`hΨ : ∑ x, ‖Ψcheat x‖^2 = 1`) on the
   `(2D + 1)n`-qubit tensor network satisfying:
   - **Exact zero Section 8 low-weight penalty**: `expVal (abnHLow regions τ) Ψcheat = 0`,
   - **Polynomial `H_parent` energy density**:
     `expVal (abnHParent hD n layers δ) Ψcheat / ((n * (D + 1) : ℕ) : ℝ) ≤ (2 * δ ^ 2) / ((D + 1 : ℕ) : ℝ) + δ ^ 4`,
   - **Maximum trace distance `1` against all Exact Def. 4.2 `ε`-noisy mixed states**: for every
     `0 ≤ ε < 1` and every `ε`-noisy mixed state `ρ` (`IsABN24NoisyMixed layers n ε ρ`, spanning
     arbitrary convex combinations of coherent Pauli-error superpositions `adv_ε(W)`),
     `traceDistance (abnOutputState hΨ) ρ = 1`. -/
def Claim.abn24_parent_plus_low_weight_spectral_collapse : Prop :=
  ∀ (n D : ℕ) (hD : 0 < D), 2 ≤ n → 2 ≤ D →
    ∃ layers : Fin D → List (ABNGate n),
      (∀ ℓ : Fin D, ((layers ℓ).map abnGateUnitary).prod ∈
        Matrix.unitaryGroup (ABNOut n) ℂ) ∧
      (∃ (ℓ : Fin D) (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂)
         (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        ABNGate.twoQ j₁ j₂ hne U ∈ layers ℓ ∧ U ∉ ({1} : Set _)) ∧
      ∀ (δ : ℝ) (regions : List (List (Fin D × Fin n))) (τ : ℕ),
        0 < δ → δ < 1 → 1 ≤ τ →
        (abnHParent hD n layers δ).PosSemidef ∧
        (∃ Ψgs : ABNVec n D,
          (∑ x : ABNSystem n D, ‖Ψgs x‖ ^ 2 = 1) ∧
          (star Ψgs ⬝ᵥ (abnHParent hD n layers δ *ᵥ Ψgs)).re = 0) ∧
        (∃ (Ψcheat : ABNVec n D) (hΨ : ∑ x : ABNSystem n D, ‖Ψcheat x‖ ^ 2 = 1),
          (star Ψcheat ⬝ᵥ (abnHLow regions τ *ᵥ Ψcheat)).re = 0 ∧
          (star Ψcheat ⬝ᵥ (abnHParent hD n layers δ *ᵥ Ψcheat)).re /
              ((n * (D + 1) : ℕ) : ℝ) ≤
            (2 * δ ^ 2) / ((D + 1 : ℕ) : ℝ) + δ ^ 4 ∧
          ∀ (ε : ℝ) (ρ : DensityMatrix (ABNOut n)),
            0 ≤ ε → ε < 1 → IsABN24NoisyMixed layers n ε ρ →
            traceDistance (abnOutputState hΨ) ρ = 1)

end

end TruthMines.Results.TensorNetworkPCPBarrier

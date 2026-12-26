module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import TruthMines.Core.LinearAlgebra.PauliOperators

/-!
# Clean-ancilla constant-depth collapses of gauged sheaf and prime-field CSS states in the Magic Hierarchy

Formal specification of three clean-ancilla constant-depth state-preparation
theorems in the Magic Hierarchy of alternating global Clifford and constant-depth
two-qubit (`QNC^0`) circuits (Parham, STOC 2026, arXiv:2504.19966, Definitions 1.1
and 1.3), evaluated on the non-Abelian cup-product gauged sheaf and prime-field CSS
code families of Wei, Han, Li, and Liu (arXiv:2609.40220, Theorem 4, Eq. (134),
Corollary 18, and Theorem 19):

1. `Claim.charTwoGaugedCleanA1QC`: Every bounded-degree characteristic-2
   phase-weighted linear subspace state (covering all compatible ground states of
   characteristic-2 cup-product gauged sheaf qLTCs after passing to a linear
   coboundary complement) is prepared cleanly and exactly in `A_1^QC(D)` (`C_1 * Q_1`)
   using `r` clean `|0⟩` ancillas and constant two-qubit depth `D` depending only on
   the phase-hypergraph arity and degree `(k_Φ, Δ_Φ)`. Combined with the forward
   `A_1^CQ` lower bound of Wei, Han, Li, and Liu (Theorem 4), this resolves the
   `A_1^QC ⊈ A_1^CQ` state-preparation direction of Parham's Open Problem 6.
2. `Claim.charTwoGaugedCleanA2CQDepthOne`: Every characteristic-2 phase-weighted
   linear subspace state with an arbitrary real phase function `Φ` is prepared cleanly
   and exactly at non-Clifford depth `1` in `A_2^CQ(1)` (`C_1 * Q_1 * C_0`) using
   `r + 2^r` clean `|0⟩` ancillas via `CNOT` Walsh-parity fanout and uncomputation.
3. `Claim.primeFieldGaugedCleanA3A4QC`: For every prime `p ≥ 2` and every bounded-degree
   `𝔽_p`-linear subspace code weighted by any bounded-degree phase hypergraph (covering
   all bounded-degree prime-field CSS qLDPC / ternary quantum Tanner codes and all
   bounded-degree prime-power `𝔽_{p^s}` cup-product gauged sheaf qLTCs):
   - in `A_3^QC(D_1, D_2)` (`C_2 * Q_2 * C_1 * Q_1`) on quadratic width
     `m_0 n + m_0 r + 2 m_0 r n`, all ancillary registers factor out cleanly as an
     unentangled product state; and
   - for every single-site `m_0`-qubit unitary encoder `U_J ∈ U(2^{m_0})`, one final
     constant-depth stage `Q_3` yields an exact `A_4^QC(D_1, D_2, D_3)` preparation
     (`Q_3 * C_2 * Q_2 * C_1 * Q_1`) leaving all `m_0 r + 2 m_0 r n` ancillary qubits
     in the clean `|0...0⟩` state, with depths `D_1, D_2, D_3` depending only on
     `(m_0, w, Δ, k_Φ, Δ_Φ)`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MagicHierarchyGaugedCollapse

open Matrix
open scoped BigOperators

/-- Computational-basis bit assignments on a finite wire index type `ι`. -/
abbrev Bits (ι : Type) := ι → Fin 2

/-- Pure state vectors in `(ℂ^2)^{⊗ ι}`. -/
abbrev State (ι : Type) := Bits ι → ℂ

/-- Linear operators on `(ℂ^2)^{⊗ ι}` in the computational basis. -/
abbrev Op (ι : Type) := Matrix (Bits ι) (Bits ι) ℂ

/-- Multi-qubit Pauli labels `0 ↦ I, 1 ↦ X, 2 ↦ Y, 3 ↦ Z` on wire index type `ι`. -/
abbrev PauliWord (ι : Type) := ι → Fin 4

section CircuitModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Tensor-product Hermitian Pauli operator attached to a label `P : PauliWord ι`. -/
def pauliOp (P : PauliWord ι) : Op ι :=
  Matrix.of fun x y => ∏ i, TruthMines.Core.pauliMatrix (P i) (x i) (y i)

/-- An operator `U` acts on wire subset `S` and as the exact identity on `Sᶜ`. -/
def SupportedOn (S : Finset ι) (U : Op ι) : Prop :=
  ∃ u : Op S, ∀ x y : Bits ι,
    U x y = if ∀ i ∉ S, x i = y i then u (fun i => x i.val) (fun i => y i.val) else 0

/-- One parallel layer of pairwise-disjoint unitary gates each acting on at most 2 wires. -/
def IsTwoQubitLayer (V : Op ι) : Prop :=
  ∃ gates : List (Finset ι × Op ι),
    (∀ g ∈ gates, g.1.card ≤ 2 ∧ g.2 ∈ Matrix.unitaryGroup (Bits ι) ℂ ∧
      SupportedOn g.1 g.2) ∧
    (gates.flatMap fun g => g.1.toList).Nodup ∧
    V = (gates.map Prod.snd).prod

/-- A two-qubit quantum circuit of depth at most `D` (`QNC^0` at constant `D`). -/
def IsShallowCircuit (D : ℕ) (V : Op ι) : Prop :=
  ∃ layers : List (Op ι),
    layers.length ≤ D ∧ (∀ L ∈ layers, IsTwoQubitLayer L) ∧ V = layers.prod

/-- Global Clifford unitary normalizing the Hermitian multi-qubit Pauli group up to sign. -/
def IsCliffordUnitary (C : Op ι) : Prop :=
  C ∈ Matrix.unitaryGroup (Bits ι) ℂ ∧
  ∀ P : PauliWord ι, ∃ Q : PauliWord ι,
    C * pauliOp P * Cᴴ = pauliOp Q ∨ C * pauliOp P * Cᴴ = -pauliOp Q

end CircuitModel

/-- The all-zero computational basis state `|0...0⟩` on wire set `ι`. -/
def zeroState (ι : Type) [DecidableEq (Bits ι)] : State ι :=
  fun x => if x = 0 then 1 else 0

/-- Tensor product `|ψ⟩ ⊗ |φ⟩` across a disjoint wire sum `ι₁ ⊕ ι₂`. -/
def tensorState {ι₁ ι₂ : Type} (ψ : State ι₁) (φ : State ι₂) : State (ι₁ ⊕ ι₂) :=
  fun x => ψ (x ∘ Sum.inl) * φ (x ∘ Sum.inr)

/-- Canonical `ZMod 2 → Fin 2` bit conversion (`0 ↦ 0, 1 ↦ 1`). -/
def zmod2ToBit (b : ZMod 2) : Fin 2 :=
  if b = 0 then 0 else 1

/-- Componentwise conversion of an `𝔽_2^m` vector to computational-basis bits. -/
def zmod2VecToBits {m : ℕ} (v : Fin m → ZMod 2) : Bits (Fin m) :=
  fun i => zmod2ToBit (v i)

/-- Real hypergraph phase function `u ↦ ∑_e θ_e · 1_{∀ i ∈ S_e, u_i = 1}` over `𝔽_2^r`. -/
def charTwoHypergraphPhase {r m_Φ : ℕ}
    (edges : Fin m_Φ → Finset (Fin r)) (angles : Fin m_Φ → ℝ)
    (u : Fin r → ZMod 2) : ℝ :=
  ∑ e : Fin m_Φ, if ∀ i ∈ edges e, u i = 1 then angles e else 0

/-- Normalized `n`-qubit characteristic-2 phase-weighted linear subspace state
`2^{-r/2} ∑_{u ∈ 𝔽_2^r} exp(i Φ(u)) |T u⟩`. -/
def charTwoGaugedState {r n : ℕ}
    (T : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (Φ : (Fin r → ZMod 2) → ℝ) : State (Fin n) :=
  fun x =>
    (((Real.sqrt 2 : ℂ) ^ r)⁻¹) *
      ∑ u : Fin r → ZMod 2,
        if zmod2VecToBits (T u) = x then Complex.exp (Complex.I * (Φ u : ℂ)) else 0

/-- Headline Claim 1: Constant-depth clean-ancilla `A_1^QC` preparation of all
bounded-degree characteristic-2 polynomial-phase / cup-product gauged subspace states. -/
def Claim.charTwoGaugedCleanA1QC : Prop :=
  ∀ (k_Φ Δ_Φ : ℕ), ∃ D : ℕ,
    ∀ (r n : ℕ) (T : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
      Function.Injective T →
      ∀ (m_Φ : ℕ) (edges : Fin m_Φ → Finset (Fin r)) (angles : Fin m_Φ → ℝ),
        (∀ e : Fin m_Φ, (edges e).card ≤ k_Φ) →
        (∀ i : Fin r, (Finset.univ.filter fun e : Fin m_Φ => i ∈ edges e).card ≤ Δ_Φ) →
        ∃ (Q₁ C₁ : Op (Fin n ⊕ Fin r)),
          IsShallowCircuit D Q₁ ∧
          IsCliffordUnitary C₁ ∧
          (C₁ * Q₁) *ᵥ zeroState (Fin n ⊕ Fin r) =
            tensorState (charTwoGaugedState T (charTwoHypergraphPhase edges angles))
              (zeroState (Fin r))

/-- Ancilla wire type `Fin r ⊕ (Fin r → ZMod 2)` (`r + 2^r` clean ancillas) for
exact depth-1 `A_2^CQ(1)` Walsh-parity phase synthesis. -/
abbrev WalshAncilla (r : ℕ) := Fin r ⊕ (Fin r → ZMod 2)

/-- Headline Claim 2: Exact non-Clifford depth-1 clean-ancilla `A_2^CQ(1)` preparation
of arbitrary characteristic-2 phase-weighted subspace states. -/
def Claim.charTwoGaugedCleanA2CQDepthOne : Prop :=
  ∀ (r n : ℕ) (T : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)),
    Function.Injective T →
    ∀ Φ : (Fin r → ZMod 2) → ℝ,
      ∃ (C₀ Q₁ C₁ : Op (Fin n ⊕ WalshAncilla r)),
        IsCliffordUnitary C₀ ∧
        IsShallowCircuit 1 Q₁ ∧
        IsCliffordUnitary C₁ ∧
        (C₁ * Q₁ * C₀) *ᵥ zeroState (Fin n ⊕ WalshAncilla r) =
          tensorState (charTwoGaugedState T Φ) (zeroState (WalshAncilla r))

/-- Little-endian binary encoding of `a : ℕ` on `m₀` bits (`0 ↦ 0...0`). -/
def natToBits (m₀ a : ℕ) : Bits (Fin m₀) :=
  fun j => ⟨(a / 2 ^ j.val) % 2, Nat.mod_lt _ (by decide)⟩

/-- Sitewise `n`-fold tensor power `W^{⊗ n}` on `Fin n × Fin m₀`. -/
def siteTensor {n m₀ : ℕ} (W : Op (Fin m₀)) : Op (Fin n × Fin m₀) :=
  Matrix.of fun x y => ∏ v : Fin n, W (fun j => x (v, j)) (fun j => y (v, j))

/-- Bounded-degree `𝔽_p` hypergraph phase function summing local `k_Φ`-qudit phases. -/
def primeFieldHypergraphPhase {p r m_Φ : ℕ}
    (edges : Fin m_Φ → Finset (Fin r))
    (localPhases : ∀ e : Fin m_Φ, (edges e → ZMod p) → ℝ)
    (u : Fin r → ZMod p) : ℝ :=
  ∑ e : Fin m_Φ, localPhases e (fun i => u i.val)

/-- Computational-basis binary-embedded `𝔽_p` gauged subspace state
`p^{-r/2} ∑_{u ∈ 𝔽_p^r} exp(i Φ(u)) |bin(T u)⟩` on `n` sites of `m₀` qubits. -/
def primeFieldRawState {p m₀ r n : ℕ} [NeZero p]
    (T : (Fin r → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (Φ : (Fin r → ZMod p) → ℝ) : State (Fin n × Fin m₀) :=
  fun x =>
    (((Real.sqrt p : ℂ) ^ r)⁻¹) *
      ∑ u : Fin r → ZMod p,
        if (fun q : Fin n × Fin m₀ => natToBits m₀ (ZMod.val (T u q.1)) q.2) = x then
          Complex.exp (Complex.I * (Φ u : ℂ))
        else 0

/-- Single-site-encoded `𝔽_p` gauged subspace state `U_J^{⊗ n} |Ψ_{bin, T, Φ}⟩`. -/
def primeFieldEncodedState {p m₀ r n : ℕ} [NeZero p]
    (U_J : Op (Fin m₀))
    (T : (Fin r → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p))
    (Φ : (Fin r → ZMod p) → ℝ) : State (Fin n × Fin m₀) :=
  siteTensor U_J *ᵥ primeFieldRawState T Φ

/-- Quadratic-width ancilla register `(Fin r × Fin m₀) ⊕ Fin (2 * m₀ * r * n)`
consisting of `r` coordinate sites (`m₀ r` qubits) and `2 m₀ r n` scratch qubits. -/
abbrev PrimeFieldAncilla (r n m₀ : ℕ) :=
  (Fin r × Fin m₀) ⊕ Fin (2 * m₀ * r * n)

/-- Full wire index type `(Fin n × Fin m₀) ⊕ PrimeFieldAncilla r n m₀`. -/
abbrev PrimeFieldWire (n r m₀ : ℕ) :=
  (Fin n × Fin m₀) ⊕ PrimeFieldAncilla r n m₀

/-- Headline Claim 3: Constant-depth `A_3^QC` product-ancilla and `A_4^QC` clean-ancilla
zero-energy collapse of all bounded-degree prime-field `𝔽_p` (`p ≥ 2`) CSS qLDPC and
prime-power cup-product gauged subspace states under arbitrary single-site encodings. -/
def Claim.primeFieldGaugedCleanA3A4QC : Prop :=
  ∀ (m₀ w Δ k_Φ Δ_Φ : ℕ), ∃ (D₁ D₂ D₃ : ℕ),
    ∀ (p : ℕ) [Fact p.Prime], p ≤ 2 ^ m₀ →
      ∀ (r n : ℕ) (T : (Fin r → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)),
        Function.Injective T →
        (∀ i : Fin r,
          (Finset.univ.filter fun v : Fin n =>
            T (Pi.single i (1 : ZMod p)) v ≠ 0).card ≤ w) →
        (∀ v : Fin n,
          (Finset.univ.filter fun i : Fin r =>
            T (Pi.single i (1 : ZMod p)) v ≠ 0).card ≤ Δ) →
        ∀ (m_Φ : ℕ) (edges : Fin m_Φ → Finset (Fin r))
          (localPhases : ∀ e : Fin m_Φ, (edges e → ZMod p) → ℝ),
          (∀ e : Fin m_Φ, (edges e).card ≤ k_Φ) →
          (∀ i : Fin r,
            (Finset.univ.filter fun e : Fin m_Φ => i ∈ edges e).card ≤ Δ_Φ) →
          ∃ (F_p : Op (Fin m₀))
            (Q₁ C₁ Q₂ C₂ : Op (PrimeFieldWire n r m₀)),
            F_p ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ ∧
            IsShallowCircuit D₁ Q₁ ∧
            IsCliffordUnitary C₁ ∧
            IsShallowCircuit D₂ Q₂ ∧
            IsCliffordUnitary C₂ ∧
            (C₂ * Q₂ * C₁ * Q₁) *ᵥ zeroState (PrimeFieldWire n r m₀) =
              tensorState
                (primeFieldRawState T (primeFieldHypergraphPhase edges localPhases))
                (tensorState
                  (siteTensor F_p *ᵥ zeroState (Fin r × Fin m₀))
                  (zeroState (Fin (2 * m₀ * r * n)))) ∧
            ∀ U_J ∈ Matrix.unitaryGroup (Bits (Fin m₀)) ℂ,
              ∃ Q₃ : Op (PrimeFieldWire n r m₀),
                IsShallowCircuit D₃ Q₃ ∧
                (Q₃ * C₂ * Q₂ * C₁ * Q₁) *ᵥ zeroState (PrimeFieldWire n r m₀) =
                  tensorState
                    (primeFieldEncodedState U_J T
                      (primeFieldHypergraphPhase edges localPhases))
                    (zeroState (PrimeFieldAncilla r n m₀))

end TruthMines.Results.MagicHierarchyGaugedCollapse

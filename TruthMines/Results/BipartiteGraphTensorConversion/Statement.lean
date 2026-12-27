module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Statements: Exact `K_{3,3}` Graph-Tensor Conversion Rates and Adaptive Quantum Stabilizer SLOCC Separation

Formalizes the six-party multipartite graph tensors `GT_q(K_{3,3})`, `GT_q(K_3 ⊔ K_3)`, and
`GT_q(K_6)` on `BipartiteParty 3 = Fin 3 ⊕ Fin 3`, local linear Strassen restriction (`Restricts`),
prime-qudit Weyl–Heisenberg operators (`weylOp`), and operational multi-round adaptive local
Clifford + stabilizer-ancilla + projective Pauli-measurement + classical-broadcast +
discarded-ancilla quantum protocols (`AdaptiveStabilizerProtocol`, `AdaptiveQuantumStabilizerSLOCC`)
over `ℂ` for all prime qudit dimensions `p ≥ 2` (including `p = 2` qubits), establishing one main
theorem `Claim.k33_conversion_rates_and_adaptive_stabilizer_separation`:

1. **Exact Two-Sided Catalyst-Free Unrestricted Conversion Rates on `K_{3,3}` (`1` and `2`)**:
   Over every field `K : Type u` and every bond dimension `q ≥ 2`, finite-copy local linear
   restriction from `GT_q(K_{3,3})^{⊗ M}` to `GT_q(K_3 ⊔ K_3)^{⊗ N}` (resp. `GT_q(K_6)^{⊗ N}`)
   forces `N ≤ M` (resp. `2 * N ≤ M`), and catalyst-free asymptotic restriction achieves every rate
   `ρ > 1` for `GT_q(K_3 ⊔ K_3)` and every rate `ρ > 2` for `GT_q(K_6)` (the unrestricted comparator posed in Evan Green’s
   archive, `10.5281/zenodo.25317586`, Push 765; compare Tomar’s six-point inequality
   and Zhou’s spectral comparison).
2. **Exact Operational Adaptive Quantum Stabilizer / Clifford SLOCC Separation (`4 / 3` and `7 / 3`)**:
   For every prime qudit dimension `p ≥ 2` (including `p = 2` qubits), operational multi-round
   adaptive local Clifford + stabilizer-ancilla + projective Pauli-measurement +
   classical-communication + post-selection + ancilla-discard protocols over `ℂ`
   (`AdaptiveQuantumStabilizerSLOCC`) convert `M` copies of `GT_p(K_{3,3})` to `N` copies of
   `GT_p(K_3 ⊔ K_3)` (resp. `GT_p(K_6)`) with positive success weight only when `4 * N ≤ 3 * M`
   (resp. `7 * N ≤ 3 * M`), and equality is achieved constructively at `(M, N) = (4, 3)` (resp.
   `(7, 3)`), strictly separating unrestricted SLOCC (`1` and `2`) from adaptive stabilizer SLOCC
   (`4 / 3` and `7 / 3`) for these graph tensors. This restricted operational converse
   does not assert a general multiple-unicast or quantum-network coding converse.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Results.BipartiteGraphTensorConversion

open scoped BigOperators Classical

/-! ## Multipartite Graph Tensors and Local Linear Restriction -/

/-- The `2m` parties of a balanced bipartite network: `.inl i` for left party `L_i` and `.inr j`
for right party `R_j` (`i, j : Fin m`). -/
abbrev BipartiteParty (m : ℕ) : Type := Fin m ⊕ Fin m

/-- Local leg alphabet of `GT_q(K_{m,m})` at party `w`, indexed by `ZMod q` per opposite-part
neighbor. -/
abbrev BipartiteLeg (m q : ℕ) (_ : BipartiteParty m) : Type := Fin m → ZMod q

/-- Complete bipartite graph tensor `GT_q(K_{m,m})` over `K`. -/
def completeBipartiteTensor (K : Type*) [CommSemiring K] (m q : ℕ) :
    (∀ w : BipartiteParty m, BipartiteLeg m q w) → K :=
  fun a => if ∀ i j : Fin m, a (.inl i) j = a (.inr j) i then 1 else 0

/-- Same-part neighbor index at party `w` in `K_m ⊔ K_m`. -/
def IntraPartEdge (m : ℕ) : BipartiteParty m → Type
  | .inl i => {i' : Fin m // i' ≠ i}
  | .inr j => {j' : Fin m // j' ≠ j}

instance instFintypeIntraPartEdge (m : ℕ) (w : BipartiteParty m) :
    Fintype (IntraPartEdge m w) := by
  cases w <;> unfold IntraPartEdge <;> infer_instance

instance instDecidableEqIntraPartEdge (m : ℕ) (w : BipartiteParty m) :
    DecidableEq (IntraPartEdge m w) := by
  cases w <;> unfold IntraPartEdge <;> infer_instance

/-- Local leg alphabet of `GT_q(K_m ⊔ K_m)` at party `w`: one `ZMod q` label per distinct party in
the same part. -/
abbrev IntraPartLeg (m q : ℕ) (w : BipartiteParty m) : Type := IntraPartEdge m w → ZMod q

/-- Disjoint intra-part clique graph tensor `GT_q(K_m ⊔ K_m)` over `K`. -/
def intraPartCliqueTensor (K : Type*) [CommSemiring K] (m q : ℕ) :
    (∀ w : BipartiteParty m, IntraPartLeg m q w) → K :=
  fun a =>
    if (∀ (i i' : Fin m) (h : i' ≠ i),
          a (.inl i) ⟨i', h⟩ = a (.inl i') ⟨i, h.symm⟩) ∧
       (∀ (j j' : Fin m) (h : j' ≠ j),
          a (.inr j) ⟨j', h⟩ = a (.inr j') ⟨j, h.symm⟩)
    then 1 else 0

/-- Distinct-party neighbor index at party `w` in `K_{2m}`. -/
abbrev CompleteEdge (m : ℕ) (w : BipartiteParty m) : Type :=
  {w' : BipartiteParty m // w' ≠ w}

/-- Local leg alphabet of `GT_q(K_{2m})` at party `w`: one `ZMod q` label per distinct party among
all `2m` vertices. -/
abbrev CompleteLeg (m q : ℕ) (w : BipartiteParty m) : Type := CompleteEdge m w → ZMod q

/-- Complete-graph tensor `GT_q(K_{2m})` on `BipartiteParty m` over `K`. -/
def completeGraphTensor (K : Type*) [CommSemiring K] (m q : ℕ) :
    (∀ w : BipartiteParty m, CompleteLeg m q w) → K :=
  fun a =>
    if ∀ (u v : BipartiteParty m) (h : v ≠ u),
        a u ⟨v, h⟩ = a v ⟨u, h.symm⟩
    then 1 else 0

/-- `N`-fold Kronecker power `T^{⊗ N}` of a multipartite tensor `T : (∀ w : V, A w) → K`. -/
def kroneckerPower {K V : Type*} [CommSemiring K] {A : V → Type*}
    (T : (∀ w, A w) → K) (N : ℕ) : (∀ w, Fin N → A w) → K :=
  fun a => ∏ l : Fin N, T (fun w => a w l)

/-- Local linear restriction `Restricts S T` (exact SLOCC conversion / Strassen restriction): `T`
is obtained from `S` by applying an independent `K`-linear map `L w` at each party `w : V`. -/
def Restricts {K V : Type*} [CommSemiring K] [Fintype V]
    {A : V → Type*} [∀ w, Fintype (A w)] {B : V → Type*}
    (S : (∀ w, A w) → K) (T : (∀ w, B w) → K) : Prop :=
  ∃ L : ∀ w : V, B w → A w → K,
    ∀ b : (∀ w, B w),
      T b = ∑ a : (∀ w, A w), S a * ∏ w : V, L w (b w) (a w)

/-! ## Operational Multi-Round Adaptive Quantum Stabilizer Protocols (`p ≥ 2` Prime) -/

/-- Local symplectic phase space `P → F × F` over `F` on a port index type `P`. -/
abbrev PhaseSpace (F P : Type*) : Type _ := P → F × F

/-- Multi-port prime-qudit Weyl–Heisenberg operator `W_p(u) = Z^{u_2} X^{u_1}` acting on
`((P → ZMod p) → ℂ)`:
`(W_p(u) ψ)(y) = (∏ e, exp(2πi ((u e).2 * y e).val / p)) * ψ (fun e => y e - (u e).1)`.
For single-qudit `u = (1, 0)` and `v = (0, 1)`, `X Z = exp(-2πi / p) Z X`, covering both
characteristic-2 qubits (`p = 2`) and odd-prime qudits (`p ≥ 3`). -/
def weylOp (p : ℕ) {P : Type*} [Fintype P] (u : PhaseSpace (ZMod p) P) :
    ((P → ZMod p) → ℂ) →ₗ[ℂ] ((P → ZMod p) → ℂ) where
  toFun ψ y :=
    (∏ e : P,
      Complex.exp (2 * Real.pi * Complex.I * (((u e).2 * y e).val : ℂ) / (p : ℂ))) *
    ψ (fun e => y e - (u e).1)
  map_add' ψ₁ ψ₂ := by
    ext y
    simp [mul_add]
  map_smul' c ψ := by
    ext y
    simp [mul_left_comm]

/-- A linear operator `U` on `(Reg → ZMod p) → ℂ` is a local unitary Clifford gate when it
preserves the standard `ℓ₂` inner product and normalizes all multi-port Weyl–Heisenberg operators
`weylOp p u` up to nonzero complex scalar phases `α ∈ ℂˣ`. -/
def IsUnitaryCliffordOp (p : ℕ) [NeZero p] {Reg : Type} [Fintype Reg]
    (U : ((Reg → ZMod p) → ℂ) →ₗ[ℂ] ((Reg → ZMod p) → ℂ)) : Prop :=
  (∀ φ ψ : (Reg → ZMod p) → ℂ,
    ∑ y : (Reg → ZMod p), starRingEnd ℂ (U φ y) * U ψ y =
      ∑ y : (Reg → ZMod p), starRingEnd ℂ (φ y) * ψ y) ∧
  ∀ u : PhaseSpace (ZMod p) Reg,
    ∃ v : PhaseSpace (ZMod p) Reg, ∃ α : ℂ, α ≠ 0 ∧
      ∀ ψ : (Reg → ZMod p) → ℂ, U (weylOp p u ψ) = α • weylOp p v (U ψ)

/-- Apply a local linear operator `L` at party `w₀` to a global multipartite register state `Ψ`. -/
def applyLocalOp {V : Type} [DecidableEq V] {Reg : V → Type} {p : ℕ}
    (w₀ : V) (L : ((Reg w₀ → ZMod p) → ℂ) →ₗ[ℂ] ((Reg w₀ → ZMod p) → ℂ))
    (Ψ : (∀ w, Reg w → ZMod p) → ℂ) : (∀ w, Reg w → ZMod p) → ℂ :=
  fun z => L (fun x => Ψ (Function.update z w₀ x)) (z w₀)

/-- Projective computational-basis measurement collapse on wire `port : Reg w₀` at party `w₀` with
outcome `m : ZMod p`. Conjugating by `localClifford` gates realizes arbitrary single- or
multi-qudit projective Pauli stabilizer measurements. -/
def projectLocalWire {V : Type} {Reg : V → Type} {p : ℕ}
    (w₀ : V) (port : Reg w₀) (m : ZMod p)
    (Ψ : (∀ w, Reg w → ZMod p) → ℂ) : (∀ w, Reg w → ZMod p) → ℂ :=
  fun z => if z w₀ port = m then Ψ z else 0

/-- Multi-round adaptive local Clifford and projective Pauli-measurement protocol across parties
`V` on local quantum registers `Reg w`:
- `done`: terminates quantum evolution;
- `localClifford w U hU next`: party `w` applies local unitary Clifford gate `U` and continues;
- `measureBroadcast w port keep next`: party `w` projectively measures `port` in the computational
  basis (realizing any Pauli observable via preceding `localClifford` gates), filters/post-selects
  on `keep m = true` (`keep := fun _ => true` models non-selective adaptive LOCC rounds),
  broadcasts the classical outcome `m : ZMod p` to all parties, and continues adaptively with
  `next m`. -/
inductive AdaptiveStabilizerProtocol (p : ℕ) [NeZero p] {V : Type}
    (Reg : V → Type) [∀ w, Fintype (Reg w)] : Type where
  | done : AdaptiveStabilizerProtocol p Reg
  | localClifford (w : V)
      (U : ((Reg w → ZMod p) → ℂ) →ₗ[ℂ] ((Reg w → ZMod p) → ℂ))
      (hU : IsUnitaryCliffordOp p U)
      (next : AdaptiveStabilizerProtocol p Reg) :
      AdaptiveStabilizerProtocol p Reg
  | measureBroadcast (w : V) (port : Reg w) (keep : ZMod p → Bool)
      (next : ∀ m : ZMod p, keep m = true → AdaptiveStabilizerProtocol p Reg) :
      AdaptiveStabilizerProtocol p Reg

/-- Evaluate all accepted post-selected classical transcript branches of an adaptive stabilizer
protocol starting from global register state `Ψ`. -/
def AdaptiveStabilizerProtocol.evalBranches {p : ℕ} [NeZero p] {V : Type} [DecidableEq V]
    {Reg : V → Type} [∀ w, Fintype (Reg w)]
    (proto : AdaptiveStabilizerProtocol p Reg)
    (Ψ : (∀ w, Reg w → ZMod p) → ℂ) :
    List ((∀ w, Reg w → ZMod p) → ℂ) :=
  match proto with
  | .done => [Ψ]
  | .localClifford w U _ next => next.evalBranches (applyLocalOp w U Ψ)
  | .measureBroadcast w port keep next =>
      (List.finRange p).flatMap fun mFin =>
        let m : ZMod p := (mFin.val : ZMod p)
        if h : keep m = true then
          (next m h).evalBranches (projectLocalWire w port m Ψ)
        else []

/-- Embed an `M`-copy input tensor `S^{⊗ M}` into local registers `(Fin M × Ein w) ⊕ Fin (ancIn w)`
by initializing all `ancIn w` local ancilla qudits at each party `w` to `|0⟩` (from which arbitrary
stabilizer ancilla states are prepared by local Clifford unitaries). -/
def initWithZeroAncillas {V : Type} {Ein : V → Type} {p M : ℕ}
    (ancIn : V → ℕ) (S : (∀ w, Ein w → ZMod p) → ℂ) :
    (∀ w, ((Fin M × Ein w) ⊕ Fin (ancIn w)) → ZMod p) → ℂ :=
  fun z =>
    if ∀ (w : V) (k : Fin (ancIn w)), z w (.inr k) = 0 then
      kroneckerPower S M (fun w l e => z w (.inl (l, e)))
    else 0

/-- Combine target output port configurations `b` and discarded-ancilla configurations `k` through
party-local register partitions `outEquiv w`. -/
def joinOutAndAncilla {V : Type} {Reg Eout : V → Type} {p N : ℕ} {ancOut : V → ℕ}
    (outEquiv : ∀ w : V, Reg w ≃ (Fin N × Eout w) ⊕ Fin (ancOut w))
    (b : ∀ w, Fin N → Eout w → ZMod p)
    (k : ∀ w, Fin (ancOut w) → ZMod p) :
    ∀ w, Reg w → ZMod p :=
  fun w r =>
    match outEquiv w r with
    | .inl (l, e) => b w l e
    | .inr a => k w a

/-- Operational multi-round adaptive local Clifford + stabilizer-ancilla + projective
Pauli-measurement + classical-communication + post-selection + ancilla-discard conversion from
`S^{⊗ M}` to `T^{⊗ N}` over `ℂ` on `p`-dimensional prime qudits (`p ≥ 2`, Heimendahl–Heinrich–Gross
`arXiv:2011.11651` operational channel semantics): after tracing out all discarded local ancillas
`Fin (ancOut w)` across all accepted classical measurement transcripts, the unnormalized
post-selected output density matrix equals `p_succ • |T^{⊗ N}⟩⟨T^{⊗ N}|` with strictly positive
success weight `0 < p_succ`. -/
def AdaptiveQuantumStabilizerSLOCC (p : ℕ) [NeZero p] {V : Type} [Fintype V] [DecidableEq V]
    {Ein Eout : V → Type} [∀ w, Fintype (Ein w)] [∀ w, Fintype (Eout w)]
    (S : (∀ w, Ein w → ZMod p) → ℂ) (T : (∀ w, Eout w → ZMod p) → ℂ)
    (M N : ℕ) : Prop :=
  ∃ (ancIn ancOut : V → ℕ)
    (outEquiv : ∀ w : V,
      ((Fin M × Ein w) ⊕ Fin (ancIn w)) ≃ ((Fin N × Eout w) ⊕ Fin (ancOut w)))
    (proto : AdaptiveStabilizerProtocol p (fun w => (Fin M × Ein w) ⊕ Fin (ancIn w)))
    (p_succ : ℝ),
    0 < p_succ ∧
    let branches := proto.evalBranches (initWithZeroAncillas ancIn S)
    ∀ b b' : (∀ w, Fin N → Eout w → ZMod p),
      (branches.map fun Ψ =>
        ∑ k : (∀ w, Fin (ancOut w) → ZMod p),
          Ψ (joinOutAndAncilla outEquiv b k) *
            starRingEnd ℂ (Ψ (joinOutAndAncilla outEquiv b' k))).sum =
      (p_succ : ℂ) * kroneckerPower T N b * starRingEnd ℂ (kroneckerPower T N b')

/-! ## Main Claim -/

universe u

/-- **Exact `K_{3,3}` Unrestricted Graph-Tensor Conversion Rates (`1` and `2`) and Operational
Adaptive Quantum Stabilizer SLOCC Separation (`4 / 3` and `7 / 3`)**:
1. Over every field `K : Type u` and every bond dimension `q ≥ 2`, finite-copy local linear
   restriction from `GT_q(K_{3,3})^{⊗ M}` to `GT_q(K_3 ⊔ K_3)^{⊗ N}` (resp. `GT_q(K_6)^{⊗ N}`)
   requires `N ≤ M` (resp. `2 * N ≤ M`), and catalyst-free local linear restriction achieves every
   asymptotic rate `ρ > 1` for `GT_q(K_3 ⊔ K_3)` and every asymptotic rate `ρ > 2` for `GT_q(K_6)`
   (the unrestricted comparator in Evan Green’s archive,
   `10.5281/zenodo.25317586`, Push 765; see also Tomar and Zhou);
2. Over `ℂ`, for every prime qudit dimension `p ≥ 2` (including `p = 2` qubits), operational
   multi-round adaptive local Clifford + stabilizer-ancilla + projective Pauli-measurement +
   classical-communication + post-selection + ancilla-discard protocols
   (`AdaptiveQuantumStabilizerSLOCC`) convert `M` copies of `GT_p(K_{3,3})` to `N` copies of
   `GT_p(K_3 ⊔ K_3)` (resp. `GT_p(K_6)`) only when `4 * N ≤ 3 * M` (resp. `7 * N ≤ 3 * M`), and
   equality is achieved constructively at `(M, N) = (4, 3)` (resp. `(7, 3)`). -/
def Claim.k33_conversion_rates_and_adaptive_stabilizer_separation : Prop :=
  (∀ (K : Type u) [Field K] {q : ℕ} (hq : 2 ≤ q),
    let _ : NeZero q := ⟨by omega⟩
    let S3 := completeBipartiteTensor K 3 q
    let T3_intra := intraPartCliqueTensor K 3 q
    let T3_full := completeGraphTensor K 3 q
    (∀ M N : ℕ, Restricts (kroneckerPower S3 M) (kroneckerPower T3_intra N) → N ≤ M) ∧
    (∀ M N : ℕ, Restricts (kroneckerPower S3 M) (kroneckerPower T3_full N) → 2 * N ≤ M) ∧
    (∀ ρ : ℝ, 1 < ρ →
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ M : ℕ, (M : ℝ) ≤ ρ * (N : ℝ) ∧
          Restricts (kroneckerPower S3 M) (kroneckerPower T3_intra N)) ∧
    (∀ ρ : ℝ, 2 < ρ →
      ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∃ M : ℕ, (M : ℝ) ≤ ρ * (N : ℝ) ∧
          Restricts (kroneckerPower S3 M) (kroneckerPower T3_full N))) ∧
  (∀ {p : ℕ} (hp : Nat.Prime p),
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let S3 := completeBipartiteTensor ℂ 3 p
    let T3_intra := intraPartCliqueTensor ℂ 3 p
    let T3_full := completeGraphTensor ℂ 3 p
    (∀ M N : ℕ, AdaptiveQuantumStabilizerSLOCC p S3 T3_intra M N → 4 * N ≤ 3 * M) ∧
    (∀ M N : ℕ, AdaptiveQuantumStabilizerSLOCC p S3 T3_full M N → 7 * N ≤ 3 * M) ∧
    AdaptiveQuantumStabilizerSLOCC p S3 T3_intra 4 3 ∧
    AdaptiveQuantumStabilizerSLOCC p S3 T3_full 7 3)

end TruthMines.Results.BipartiteGraphTensorConversion
end

/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Symbolic Dynamics: Sliding Block Codes, Subshifts of Finite Type, and Topological Entropy

Specification module extending Mathlib's `SymbolicDynamics.FullShift.Subshift A ℤ` with
transparent definitions and closed propositions for:

1. The Curtis–Hedlund–Lyndon theorem (Hedlund 1969, Theorem 3.4; Lind & Marcus 2021, Theorem 6.2.9).
2. Subshifts of finite type, conjugacy to 1-step vertex shifts, conjugacy invariance, periodic
   point counts via matrix traces, and topological mixing iff primitivity (Lind & Marcus 2021,
   Theorems 2.1.10, 2.3.2, Propositions 2.2.12, 4.5.10).
3. Topological entropy via Fekete's subadditive limit, factor monotonicity and conjugacy
   invariance, full-shift entropy, product additivity, and vertex-shift word counts and entropy
   (Lind & Marcus 2021, Definition 4.1.1, Example 4.1.4, Propositions 4.1.8, 4.1.9, §4.1;
   using the natural logarithm `Real.log`, which differs from Lind & Marcus's base-2 convention
   by the positive constant factor `Real.log 2`).
-/

set_option autoImplicit false

@[expose] public section

open SymbolicDynamics.FullShift

namespace TruthMines.Dynamics.SymbolicDynamics

/-- A finite word `w : Fin n → A` belongs to the language of a subshift `X : Subshift A ℤ`
if it occurs at positions `0, 1, ..., n - 1` of some configuration in `X`. -/
def IsWord {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) (n : ℕ) (w : Fin n → A) : Prop :=
  ∃ x ∈ X.carrier, ∀ k : Fin n, x (k : ℤ) = w k

/-- Number of allowed words of length `n` in a subshift `X`. -/
noncomputable def wordCount {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) (n : ℕ) : ℕ :=
  Nat.card {w : Fin n → A // IsWord X n w}

/-- A map `φ : X.carrier → Y.carrier` between two-sided subshifts commutes with the left shift. -/
def IsShiftCommuting {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (φ : X.carrier → Y.carrier) : Prop :=
  ∀ (x y : X.carrier), y.1 = shift (1 : ℤ) x.1 → (φ y).1 = shift (1 : ℤ) (φ x).1

/-- A map `φ : X.carrier → Y.carrier` is a sliding block code with memory `m` and anticipation `a`
if there is a local block map `Φ` on allowed `(m + a + 1)`-words of `X` determining `(φ x)_i`
from `x_{[i - m, i + a]}` for all `x ∈ X` and `i ∈ ℤ`. -/
def IsSlidingBlockCode {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (φ : X.carrier → Y.carrier) : Prop :=
  ∃ (m a : ℕ) (Φ : {w : Fin (m + a + 1) → A // IsWord X (m + a + 1) w} → B),
    ∀ (x : X.carrier) (i : ℤ)
      (hw : IsWord X (m + a + 1) (fun k : Fin (m + a + 1) => x.1 (i - (m : ℤ) + (k : ℤ)))),
      (φ x).1 i = Φ ⟨fun k : Fin (m + a + 1) => x.1 (i - (m : ℤ) + (k : ℤ)), hw⟩

/-- A factor map is a continuous, surjective, shift-commuting map between subshifts. -/
def IsFactorMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (φ : X.carrier → Y.carrier) : Prop :=
  Continuous φ ∧ IsShiftCommuting X Y φ ∧ Function.Surjective φ

/-- `Y` is a factor of `X` if there exists a factor map from `X` onto `Y`. -/
def IsFactor {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) : Prop :=
  ∃ φ : X.carrier → Y.carrier, IsFactorMap X Y φ

/-- Two subshifts `X` and `Y` are topologically conjugate if there is a shift-commuting
homeomorphism between their carriers. -/
def AreConjugate {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) : Prop :=
  ∃ e : X.carrier ≃ₜ Y.carrier, IsShiftCommuting X Y e

/-- A subshift `X` over a discrete inhabited alphabet is of finite type (SFT) if it is defined by
forbidding a finite set of finite patterns. -/
def IsSFT {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
    (X : Subshift A ℤ) : Prop :=
  ∃ F : Set (Pattern A ℤ), F.Finite ∧ X = Subshift.ofForbidden F

/-- A matrix over `ℕ` is a `0`-`1` adjacency matrix if every entry is `0` or `1`. -/
def IsZeroOneMatrix {V : Type*} (A : Matrix V V ℕ) : Prop :=
  ∀ i j : V, A i j = 0 ∨ A i j = 1

/-- The carrier set of the 1-step vertex shift associated with a matrix `A : Matrix V V ℕ`. -/
def vertexShiftCarrier {V : Type*} (A : Matrix V V ℕ) : Set (ℤ → V) :=
  {x : ℤ → V | ∀ n : ℤ, A (x n) (x (n + 1)) = 1}

/-- A subshift `X` is the vertex shift of `A` if its carrier equals `vertexShiftCarrier A`. -/
def IsVertexShift {V : Type*} [TopologicalSpace V] (X : Subshift V ℤ) (A : Matrix V V ℕ) : Prop :=
  X.carrier = vertexShiftCarrier A

/-- A matrix `A : Matrix V V ℕ` is essential if every row and every column has a nonzero entry. -/
def IsEssential {V : Type*} (A : Matrix V V ℕ) : Prop :=
  (∀ i : V, ∃ j : V, A i j ≠ 0) ∧ (∀ j : V, ∃ i : V, A i j ≠ 0)

/-- A matrix `A : Matrix V V ℕ` is primitive if some positive power `A ^ N` has all entries
strictly positive. -/
def IsPrimitive {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ i j : V, 0 < (A ^ N) i j

/-- A subshift `X` is topologically mixing if for any two nonempty open subsets `U, V ⊆ X.carrier`,
the `n`-fold shift of `U` meets `V` for all sufficiently large `n`. -/
def IsTopologicallyMixing {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) : Prop :=
  ∀ U V : Set X.carrier, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ x : X.carrier, x ∈ U ∧ shift (n : ℤ) x.1 ∈ Subtype.val '' V

/-- The carrier set of the Cartesian product of two subshifts `X` and `Y`. -/
def prodSubshiftCarrier {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) : Set (ℤ → A × B) :=
  {z : ℤ → A × B | (fun n => (z n).1) ∈ X.carrier ∧ (fun n => (z n).2) ∈ Y.carrier}

/-- `Z` is the product subshift of `X` and `Y` if its carrier equals `prodSubshiftCarrier X Y`. -/
def IsProdSubshift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (Z : Subshift (A × B) ℤ) : Prop :=
  Z.carrier = prodSubshiftCarrier X Y

/-- The topological entropy of a subshift `X`, defined via the Fekete infimum of
`(Real.log |ℬ_n(X)|) / n` over `n ≥ 1` (natural-logarithm convention, differing from
Lind & Marcus's base-2 convention by the constant factor `Real.log 2`). -/
noncomputable def topologicalEntropy {A : Type*} [TopologicalSpace A] (X : Subshift A ℤ) : ℝ :=
  sInf ((fun n : ℕ => Real.log (wordCount X n : ℝ) / (n : ℝ)) '' Set.Ici 1)

/-- Curtis–Hedlund–Lyndon theorem (Hedlund 1969, Theorem 3.4; Lind & Marcus 2021, Theorem 6.2.9):
a map between subshifts over finite discrete alphabets is continuous and shift-commuting if and
only if it is a sliding block code. -/
def Claim.curtis_hedlund_lyndon.{u, v} : Prop :=
  ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ) (φ : X.carrier → Y.carrier),
    (Continuous φ ∧ IsShiftCommuting X Y φ) ↔ IsSlidingBlockCode X Y φ

/-- Every subshift of finite type over a finite discrete inhabited alphabet is topologically
conjugate to a 1-step vertex shift of a `0`-`1` adjacency matrix over a finite discrete alphabet
(Lind & Marcus 2021, Theorem 2.3.2, §2.3). -/
def Claim.sft_conjugate_vertex_shift.{u} : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    (X : Subshift A ℤ),
    IsSFT X →
    ∃ (V : Type u) (_ : Fintype V) (_ : TopologicalSpace V),
      DiscreteTopology V ∧
      ∃ (M : Matrix V V ℕ) (Y : Subshift V ℤ),
        IsZeroOneMatrix M ∧ IsVertexShift Y M ∧ AreConjugate X Y

/-- Topological conjugacy preserves being a subshift of finite type
(Lind & Marcus 2021, Theorem 2.1.10). -/
def Claim.sft_conjugacy_invariant.{u, v} : Prop :=
  ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Inhabited A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Inhabited B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ),
    AreConjugate X Y → IsSFT X → IsSFT Y

/-- Every finite `0`-`1` adjacency matrix `A` admits a vertex shift `X : Subshift V ℤ`, and for
every `n ≥ 1`, the number of points of period `n` in `X` equals `Matrix.trace (A ^ n)`
(Lind & Marcus 2021, Proposition 2.2.12). -/
def Claim.vertex_shift_periodic_points_eq_trace.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [TopologicalSpace V] [DiscreteTopology V]
    (A : Matrix V V ℕ),
    IsZeroOneMatrix A →
    (∃ X : Subshift V ℤ, IsVertexShift X A) ∧
    ∀ X : Subshift V ℤ, IsVertexShift X A →
      ∀ n : ℕ, 1 ≤ n →
        Nat.card {x : X.carrier // shift (n : ℤ) x.1 = x.1} = Matrix.trace (A ^ n)

/-- For an essential `0`-`1` adjacency matrix `A` on a nonempty finite vertex set, the vertex shift
of `A` is topologically mixing if and only if `A` is primitive
(Lind & Marcus 2021, Proposition 4.5.10). -/
def Claim.vertex_shift_mixing_iff_primitive.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
    (A : Matrix V V ℕ) (X : Subshift V ℤ),
    IsZeroOneMatrix A → IsEssential A → IsVertexShift X A →
    (IsTopologicallyMixing X ↔ IsPrimitive A)

/-- For any nonempty subshift `X` over a finite discrete alphabet,
`(log |ℬ_n(X)|) / n` converges to `topologicalEntropy X` as `n → ∞`
(Lind & Marcus 2021, Definition 4.1.1, Proposition 4.1.8). -/
def Claim.topological_entropy_tendsto.{u} : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Finite A] (X : Subshift A ℤ),
    X.carrier.Nonempty →
    Filter.Tendsto (fun n : ℕ => Real.log (wordCount X n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (topologicalEntropy X))

/-- Factors of nonempty subshifts cannot increase topological entropy, and topologically conjugate
nonempty subshifts have equal topological entropy (Lind & Marcus 2021, Proposition 4.1.9). -/
def Claim.topological_entropy_factor_le.{u, v} : Prop :=
  ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ),
    X.carrier.Nonempty →
    (IsFactor X Y → topologicalEntropy Y ≤ topologicalEntropy X) ∧
    (AreConjugate X Y → topologicalEntropy X = topologicalEntropy Y)

/-- The topological entropy of the full shift on a nonempty finite discrete alphabet `A` equals
`Real.log (Fintype.card A)` (Lind & Marcus 2021, Example 4.1.4). -/
def Claim.topological_entropy_full_shift.{u} : Prop :=
  ∀ {A : Type u} [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A],
    topologicalEntropy (fullShift A ℤ) = Real.log (Fintype.card A : ℝ)

/-- For nonempty subshifts `X` and `Y` over finite discrete alphabets, the product subshift exists
and its topological entropy equals `topologicalEntropy X + topologicalEntropy Y`
(Lind & Marcus 2021, §4.1). -/
def Claim.topological_entropy_prod.{u, v} : Prop :=
  ∀ {A : Type u} {B : Type v} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (X : Subshift A ℤ) (Y : Subshift B ℤ),
    X.carrier.Nonempty → Y.carrier.Nonempty →
    (∃ Z : Subshift (A × B) ℤ, IsProdSubshift X Y Z) ∧
    ∀ Z : Subshift (A × B) ℤ, IsProdSubshift X Y Z →
      topologicalEntropy Z = topologicalEntropy X + topologicalEntropy Y

/-- For an essential `0`-`1` adjacency matrix `A` on a nonempty finite vertex set, the vertex shift
`X` has `wordCount X (n + 1) = ∑ i, ∑ j, (A ^ n) i j` for all `n : ℕ`, and
`(log (∑ i, ∑ j, (A ^ n) i j)) / n` converges to `topologicalEntropy X` as `n → ∞`
(Lind & Marcus 2021, §§2.2, 4.1–4.4). -/
def Claim.vertex_shift_word_count_and_entropy.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] [TopologicalSpace V] [DiscreteTopology V]
    (A : Matrix V V ℕ) (X : Subshift V ℤ),
    IsZeroOneMatrix A → IsEssential A → IsVertexShift X A →
    (∀ n : ℕ, wordCount X (n + 1) = ∑ i : V, ∑ j : V, (A ^ n) i j) ∧
    Filter.Tendsto (fun n : ℕ => Real.log ((∑ i : V, ∑ j : V, (A ^ n) i j : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (topologicalEntropy X))

end TruthMines.Dynamics.SymbolicDynamics

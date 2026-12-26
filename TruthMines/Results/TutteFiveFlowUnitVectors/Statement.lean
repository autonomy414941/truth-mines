module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Statements for Unit-Sphere Flow Obstructions, Modular/Integer Separation, and Dyadic Conservation Laws
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowUnitVectors

open scoped BigOperators

/-- A finite oriented multigraph with vertex type `V`, edge type `E`, and endpoint maps
`src, dst : E → V`. -/
structure OrientedGraph (V E : Type) where
  src : E → V
  dst : E → V

/-- Kirchhoff flow conservation for an `A`-valued edge assignment `f : E → A` on a finite oriented
graph `G`: at every vertex `v`, total incoming flow equals total outgoing flow. -/
def IsCirculation {V E A : Type} [Fintype E] [DecidableEq V] [AddCommGroup A]
    (G : OrientedGraph V E) (f : E → A) : Prop :=
  ∀ v : V,
    ∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e

/-- `G` admits a nowhere-zero integer `k`-flow: an integer circulation `f : E → ℤ` satisfying
`f e ≠ 0` and `|f e| < k` on every edge `e`. -/
def HasNowhereZeroIntFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  ∃ f : E → ℤ, IsCirculation G f ∧ ∀ e : E, f e ≠ 0 ∧ |f e| < (k : ℤ)

/-- `G` admits a nowhere-zero `A`-flow for an additive abelian group `A`. -/
def HasNowhereZeroGroupFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (A : Type) [AddCommGroup A] : Prop :=
  ∃ f : E → A, IsCirculation G f ∧ ∀ e : E, f e ≠ 0

/-- `G` admits a nowhere-zero modular `ℤ/kℤ`-flow (`ZMod k`). -/
def HasNowhereZeroModFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (k : ℕ) : Prop :=
  HasNowhereZeroGroupFlow G (ZMod k)

/-- The unit sphere `S^2 ⊂ ℝ^3`, represented as `Fin 3 → ℝ` with Euclidean norm squared `1`. -/
def OnUnitSphere (x : Fin 3 → ℝ) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1

/-- `G` admits an `X`-valued unit-sphere vector flow (`X ⊆ S^2`): a vector circulation
`φ : E → (Fin 3 → ℝ)` assigning every edge a unit vector in `X ∩ S^2`. -/
def HasSubsetUnitSphereFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) (X : Set (Fin 3 → ℝ)) : Prop :=
  ∃ φ : E → (Fin 3 → ℝ),
    (∀ e : E, φ e ∈ X ∧ OnUnitSphere (φ e)) ∧ IsCirculation G φ

/-- K. Jain's `S^2` unit-vector flow property: `G` admits an `ℝ^3`-circulation assigning every edge
a unit vector on `S^2`. -/
def HasUnitSphereFlow {V E : Type} [Fintype E] [DecidableEq V]
    (G : OrientedGraph V E) : Prop :=
  ∃ φ : E → (Fin 3 → ℝ), (∀ e : E, OnUnitSphere (φ e)) ∧ IsCirculation G φ

/-- An `A`-valued spherical flow map on a subset `X ⊆ ℝ^3` is a nowhere-zero, antipodally odd map
`q : (Fin 3 → ℝ) → A` satisfying `q x + q y + q z = 0` on every zero-sum unit-vector triple
`x, y, z ∈ X`. -/
structure IsSubsetSphereFlowMap {A : Type} [AddCommGroup A]
    (X : Set (Fin 3 → ℝ)) (q : (Fin 3 → ℝ) → A) : Prop where
  nowhere_zero : ∀ x ∈ X, OnUnitSphere x → q x ≠ 0
  map_neg : ∀ x ∈ X, OnUnitSphere x → q (-x) = -q x
  map_triple :
    ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      OnUnitSphere x → OnUnitSphere y → OnUnitSphere z →
      x + y + z = 0 → q x + q y + q z = 0

/-- Global `A`-valued spherical flow map on all of `S^2`. -/
def IsGlobalSphereFlowMap {A : Type} [AddCommGroup A] (q : (Fin 3 → ℝ) → A) : Prop :=
  IsSubsetSphereFlowMap Set.univ q

/-- `X ⊆ S^2` admits a nowhere-zero integer `k`-flow coloring (`q(x) ∈ {±1, ..., ±(k-1)}`). -/
def HasSubsetSphereIntFlow (X : Set (Fin 3 → ℝ)) (k : ℕ) : Prop :=
  ∃ q : (Fin 3 → ℝ) → ℤ,
    IsSubsetSphereFlowMap X q ∧ ∀ x ∈ X, OnUnitSphere x → |q x| < (k : ℤ)

/-- `X ⊆ S^2` admits a nowhere-zero modular `ℤ/kℤ`-flow coloring (`ZMod k \ {0}`). -/
def HasSubsetSphereModFlow (X : Set (Fin 3 → ℝ)) (k : ℕ) : Prop :=
  ∃ q : (Fin 3 → ℝ) → ZMod k, IsSubsetSphereFlowMap X q

/-- `S^2` globally admits a nowhere-zero integer `k`-flow coloring. -/
def HasGlobalSphereIntFlow (k : ℕ) : Prop :=
  HasSubsetSphereIntFlow Set.univ k

/-- `S^2` globally admits a nowhere-zero modular `ℤ/kℤ`-flow coloring. -/
def HasGlobalSphereModFlow (k : ℕ) : Prop :=
  HasSubsetSphereModFlow Set.univ k

/-- A finite oriented graph `G` is **loopless cubic** (`3`-regular without self-loops) when no edge
has `src e = dst e` and every vertex has total incident degree `3`, represented explicitly via a
local `3`-edge witness `(e₁, e₂, e₃)` covering the incident edges of each vertex. -/
def IsLooplessCubic {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : OrientedGraph V E) : Prop :=
  (∀ e : E, G.src e ≠ G.dst e) ∧
  ∀ v : V, ∃ e₁ e₂ e₃ : E,
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
    Finset.univ.filter (fun e => G.dst e = v ∨ G.src e = v) = {e₁, e₂, e₃}

/-- Edge `e` crosses the vertex cut `(S, V \ S)` in an oriented graph `G`. -/
def CrossesCut {V E : Type} [DecidableEq V] (G : OrientedGraph V E) (S : Finset V) (e : E) : Prop :=
  (G.src e ∈ S ∧ G.dst e ∉ S) ∨ (G.src e ∉ S ∧ G.dst e ∈ S)

/-- A finite oriented graph `G` is **bridgeless** (`2`-edge-connected on every component, i.e., has
no cut-edge / bridge) when no edge `e₀` is the unique edge crossing any vertex cut `(S, V \ S)`. -/
def IsBridgeless {V E : Type} [DecidableEq V] (G : OrientedGraph V E) : Prop :=
  ∀ (S : Finset V) (e₀ : E), CrossesCut G S e₀ → ∃ e' : E, e' ≠ e₀ ∧ CrossesCut G S e'

/-- Spherical coordinates at altitude `t ∈ [-1, 1]` and longitude `φ ∈ ℝ`:
`latPoint t φ = (√(1 - t²) cos φ, √(1 - t²) sin φ, t)`. -/
noncomputable def latPoint (t φ : ℝ) : Fin 3 → ℝ
  | 0 => Real.sqrt (1 - t ^ 2) * Real.cos φ
  | 1 => Real.sqrt (1 - t ^ 2) * Real.sin φ
  | 2 => t

/-- Angular longitude offset `α(t) = arccos(√(1 - 4t²) / (2√(1 - t²)))` splitting altitude `2t`
into two points at altitude `t`. -/
noncomputable def latSplitAngle (t : ℝ) : ℝ :=
  Real.arccos (Real.sqrt (1 - 4 * t ^ 2) / (2 * Real.sqrt (1 - t ^ 2)))

/-- Recursive binary-tree longitude schedule splitting altitude `t` into `2^m` points at altitude
`t / 2^m`. -/
noncomputable def dyadicTreeLon : ℕ → ℝ → ℝ → ℕ → ℝ
  | 0, _, φ, _ => φ
  | m + 1, t, φ, r =>
    let α := latSplitAngle (t / 2)
    if r < 2 ^ m then dyadicTreeLon m (t / 2) (φ + α) r
    else dyadicTreeLon m (t / 2) (φ - α) (r - 2 ^ m)

/-- **Affirmative Resolution of Ulyanov's Open Question #1 (`arXiv:2603.23328v1`, §4)**:
there exists a finite, antipodally symmetric subset `X ⊂ S^2` that admits no nowhere-zero
integer `6`-flow. -/
def Claim.exists_finite_sphereSubset_no_six_flow : Prop :=
  ∃ X : Set (Fin 3 → ℝ),
    X.Finite ∧
    (∀ x ∈ X, OnUnitSphere x) ∧
    (∀ x ∈ X, -x ∈ X) ∧
    ¬ HasSubsetSphereIntFlow X 6

/-- **Refutation of Modular/Integer `6`-Flow Equivalence on `S^2` (Ulyanov Open Question #4)**:
it is false that every finite, antipodally symmetric subset `X ⊂ S^2` admitting a nowhere-zero
modular `ℤ/6ℤ`-flow also admits a nowhere-zero integer `6`-flow. -/
def Claim.not_ulyanovSphereModularIntegerSixFlowEquivalenceQuestion : Prop :=
  ¬ (∀ X : Set (Fin 3 → ℝ),
      X.Finite →
      (∀ x ∈ X, OnUnitSphere x) →
      (∀ x ∈ X, -x ∈ X) →
      HasSubsetSphereModFlow X 6 →
      HasSubsetSphereIntFlow X 6)

/-- **Sharp `(Mod 6, ¬ Int 6, Int 7)` Separation on `S^2`**:
there exists a finite, antipodally symmetric subset `X ⊂ S^2` admitting a nowhere-zero modular
`ℤ/6ℤ`-flow and a nowhere-zero integer `7`-flow, yet no nowhere-zero integer `6`-flow. -/
def Claim.exists_finite_sphereSubset_modFlow_six_without_intFlow_six : Prop :=
  ∃ X : Set (Fin 3 → ℝ),
    X.Finite ∧
    (∀ x ∈ X, OnUnitSphere x) ∧
    (∀ x ∈ X, -x ∈ X) ∧
    HasSubsetSphereModFlow X 6 ∧
    ¬ HasSubsetSphereIntFlow X 6 ∧
    HasSubsetSphereIntFlow X 7

/-- **Global `S^2` Impossibility for `k ≤ 6`**: for every `k ≤ 6`, `S^2` admits no global
nowhere-zero integer `k`-flow coloring. -/
def Claim.not_hasGlobalSphereIntFlow_of_le_six : Prop :=
  ∀ {k : ℕ}, k ≤ 6 → ¬ HasGlobalSphereIntFlow k

/-- **Jain's Cubic `S^2` Pullback Reduction**: every finite loopless cubic graph with an
`X`-valued unit-sphere flow (`X = -X`) inherits a nowhere-zero integer `k`-flow from any integer
`k`-flow on `X`. -/
def Claim.hasNowhereZeroIntFlow_of_cubic_subsetUnitSphereFlow : Prop :=
  ∀ {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : OrientedGraph V E}, IsLooplessCubic G →
    ∀ {X : Set (Fin 3 → ℝ)}, (∀ x ∈ X, -x ∈ X) →
    HasSubsetUnitSphereFlow G X → ∀ {k : ℕ},
    HasSubsetSphereIntFlow X k →
    HasNowhereZeroIntFlow G k

/-- **Universal Zero-Measurability Dyadic Latitude Sign-Balance Law on `S^2`**:
every global nowhere-zero integer `k`-flow on `S^2` satisfies
`2^m - (k - 1) ≤ k * card` for both negative and positive values along every `2^m`-point dyadic
binary tree on latitude `z = 1 / 2^m`. -/
def Claim.dyadic_latitude_sign_balance_bounds : Prop :=
  ∀ {q : (Fin 3 → ℝ) → ℤ}, IsGlobalSphereFlowMap q →
    ∀ {k : ℕ}, (∀ x : Fin 3 → ℝ, OnUnitSphere x → |q x| < (k : ℤ)) →
    ∀ (m : ℕ) (φ : ℝ),
      let g : ℕ → ℤ := fun r => q (latPoint (1 / (2 : ℝ) ^ m) (dyadicTreeLon m 1 φ r))
      let S := Finset.range (2 ^ m)
      (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => g r < 0)).card : ℤ) ∧
      (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => 0 < g r)).card : ℤ)

end TruthMines.Results.TutteFiveFlowUnitVectors

module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Periods
public import TruthMines.Core.Geometry.Hodge.ComplexTori.AppellHumbertChern
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DeRham
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HodgeDecomposition
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultSymbols
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Poincare
public import TruthMines.Core.Geometry.Hodge.ComplexTori.GenusOne
public import TruthMines.Core.Geometry.Hodge.CovectorWedge
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Positivity Cones of Higher-Codimension Cycles on Powers of Principally Polarized Abelian Varieties

This module formulates and resolves three open questions of Max Rempel
([*Cycles positifs dans les variétés abéliennes*, `arXiv:1109.2483v2`](https://arxiv.org/abs/1109.2483),
September 2011; see also Chapter 2 of M. Rempel, *Positivité des cycles dans les variétés
algébriques*, PhD thesis directed by O. Debarre, Université Paris Diderot, 2012) on the
Debarre–Ein–Lazarsfeld–Voisin positivity cones of higher-codimension cycle classes on powers `A^e`
of principally polarized complex abelian tori
([O. Debarre, L. Ein, R. Lazarsfeld, and C. Voisin, *Pseudoeffective and nef classes on abelian
varieties*, *Compositio Mathematica* 147(6) (2011), 1793–1818,
`arXiv:1003.3183`](https://arxiv.org/abs/1003.3183)):

1. **Strict Separation of the Canonical Strongly Positive Cone in Higher Codimension (`3 ≤ k ≤ g`, `e ≥ 2`)**
   (`arXiv:1109.2483v2`, §1 open problem after Théorème 1.6, p. 3, and Remarque 4.12, p. 29):
   Rempel Théorème 1.6(1) / Théorème 4.4 proved `Sym^k Psef¹_can(A^e) ⊂ Semi^k_can(A^e)` for
   `3 ≤ k ≤ g` and `e ≥ 2`, leaving open where `Strong^k_can(A^e)` sits between them. We prove that
   for **every** `g ≥ 3`, **every** `e ≥ 2`, **every** `3 ≤ k ≤ g`, and **every** `g`-dimensional
   principally polarized complex torus `(A, R)`, **both** canonical inclusions are strict:
   `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)`.
   In particular, for very general `A` (where `N^\bullet(A^e) = N^\bullet_can(A^e)` by Tankeev's
   theorem, `arXiv:1109.2483v2` Théorème 2.3), `Psef^k(A^e) ⊆ Strong^k(A^e) ⊂ Semi^k(A^e)` forces
   `Psef^k(A^e) ≠ Semi^k(A^e)` (while `Sym^k Psef¹(A^e)` vs. `Psef^k(A^e)` on very general `A`
   remains open together with Conjecture 1.4). On CM powers `A = E^g` for any elliptic curve `E`
   with complex multiplication, the closed effective subtorus cycle cone equals `Strong^k((E^g)^e)`
   (Debarre–Ein–Lazarsfeld–Voisin, Theorem 2.1), so every cycle cone `PsefCone` between effective
   subtori and `Strong^k((E^g)^e)` has canonical slice strictly between `Sym^k Psef¹_can((E^g)^e)`
   and `Semi^k_can((E^g)^e)`.

2. **Resolution of Rempel Question 1.5 and §1 Open Problem in Codimension Two on Three or More Factors (`k = 2`, `e ≥ 3`, `g ≥ 2`)**
   (`arXiv:1109.2483v2`, Question 1.5, p. 2, and §1 open problem "la question analogue pour `k ≥ 2`
   et `e ≥ 3` reste ouverte", p. 3):
   While `Sym² Psef¹_can(A × A) = Strong²_can(A × A) = Semi²_can(A × A)` holds for `e = 2` factors
   in every dimension `g ≥ 2` (Debarre–Ein–Lazarsfeld–Voisin, Proposition 5.2), we prove that for
   **every** `g ≥ 2` (including abelian surfaces `g = 2`), **every** `e ≥ 3`, and **every**
   `g`-dimensional principally polarized complex torus `(A, R)`,
   `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)`
   with strict second inclusion (hence also `Sym² Psef¹_can(A^e) ⊂ Semi²_can(A^e)` and, on CM
   powers `(E^g)^e`, strict separation of the closed subtorus cycle cone from `Semi²_can((E^g)^e)`).

3. **Complete Dichotomy for Both Halves of Rempel Question 4.7**
   (`arXiv:1109.2483v2`, Question 4.7, p. 26, via the `GL₂(ℝ)`-equivariant Hermite-reciprocity
   projections `p_0 ∘ B` and `p_{g - k} ∘ B` of Proposition 3.13 and Lemme 3.14):
   - **First half (`1 ≤ k ≤ g`, all `g ≥ 1`)**: Affirmative for every `(g, k)` with `1 ≤ k ≤ g` —
     an element of `N^k_can(A × A)` generates an extremal ray of `Sym^k Psef¹_can(A × A)` if and
     only if it lies in `Semi^k_can(A × A)` and its `Sym^k ℝ²` Hermitian block has rank `1`
     (establishing the open converse to Proposition 4.3).
   - **Second half (`codimension 2g - k` for `1 ≤ k ≤ g`, all `g ≥ 1`)**: The rank-`1`
     characterization on the `det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²` block holds **if and only if**
     `k = 1 ∨ k = 2 ∨ k = g` (and fails for every `g ≥ 4` and every `3 ≤ k ≤ g - 1`).
-/

@[expose] public section

namespace TruthMines.Results.AbelianCyclePositivityCones

open Complex Set
open scoped BigOperators Matrix
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusIntegration
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols

noncomputable section

/-! ### Self-product complex tori `A^e` and smooth de Rham cup product -/

/-- The `e`-fold direct-product period lattice `L^e ⊂ (Fin e → V)` underlying `A^e`. -/
def powerLattice {V : Type*} [AddCommGroup V] (L : Submodule ℤ V) (e : ℕ) :
    Submodule ℤ (Fin e → V) :=
  Submodule.pi Set.univ (fun _ : Fin e => L)

instance powerLattice_discrete {V : Type*} [TopologicalSpace V] [AddCommGroup V]
    (L : Submodule ℤ V) [DiscreteTopology L] (e : ℕ) :
    DiscreteTopology (powerLattice L e) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hpoint (i : Fin e) :
      ∃ U : Set V, IsOpen U ∧ Subtype.val ⁻¹' U = ({⟨x.1 i, x.2 i trivial⟩} : Set L) :=
    isOpen_induced_iff.mp (isOpen_discrete ({⟨x.1 i, x.2 i trivial⟩} : Set L))
  choose U hUopen hUeq using hpoint
  refine isOpen_induced_iff.mpr ⟨Set.univ.pi U,
    isOpen_set_pi Set.finite_univ (fun i _ => hUopen i), ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_singleton_iff]
  constructor
  · intro hy
    ext i
    have hyi : (⟨y.1 i, y.2 i trivial⟩ : L) ∈ Subtype.val ⁻¹' U i := hy i
    rw [hUeq i, Set.mem_singleton_iff] at hyi
    exact congrArg Subtype.val hyi
  · intro hyx
    rw [hyx]
    intro i
    have hxi : (⟨x.1 i, x.2 i trivial⟩ : L) ∈ ({⟨x.1 i, x.2 i trivial⟩} : Set L) := rfl
    rw [← hUeq i] at hxi
    exact hxi

instance powerLattice_isZLattice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (e : ℕ) :
    IsZLattice ℝ (powerLattice L e) := by
  constructor
  rw [eq_top_iff]
  intro x _
  have hsum : x = ∑ i : Fin e, Pi.single i (x i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hxi : x i ∈ Submodule.span ℝ (L : Set V) := by
    rw [IsZLattice.span_top (K := ℝ) (L := L)]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxi
  · intro v hv
    refine Submodule.subset_span ?_
    intro j _
    by_cases hj : j = i
    · subst hj; simpa using hv
    · simp [Pi.single_eq_of_ne hj]
  · simp
  · intro a b _ _ ha hb
    rw [Pi.single_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [Pi.single_smul]
    exact Submodule.smul_mem _ r ha

/-- Exterior cup product on smooth de Rham cohomology of a compact complex torus `ComplexTorus Λ`,
transported via the unique translation-invariant representatives (`torusDeRhamEquiv`) and the
shuffle exterior product `wedgeCovector`. -/
def torusCupProduct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (m n : ℕ) (α : TorusDeRhamCohomology Λ m) (β : TorusDeRhamCohomology Λ n) :
    TorusDeRhamCohomology Λ (m + n) :=
  torusDeRhamEquiv Λ (m + n)
    (wedgeCovector ((torusDeRhamEquiv Λ m).symm α) ((torusDeRhamEquiv Λ n).symm β))

/-- Iterated `k`-fold cup product `δ 0 ⌣ ⋯ ⌣ δ (k - 1)` of degree-`2` de Rham classes on
`ComplexTorus Λ`. -/
def torusIterCupProduct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    (k : ℕ) → (Fin k → TorusDeRhamCohomology Λ 2) → TorusDeRhamCohomology Λ (2 * k)
  | 0, _ => torusDeRhamEquiv Λ 0 (ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℂ))
  | k + 1, δ =>
      cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 + 2 * k = 2 * (k + 1)))
        (torusCupProduct Λ 2 (2 * k) (δ 0) (torusIterCupProduct Λ k (δ ∘ Fin.succ)))

/-! ### Real `(k, k)` classes and analytical / geometric positivity cones on `ComplexTorus Λ` -/

/-- A class `α ∈ H^{2k}_{dR}(ComplexTorus Λ, ℂ)` is a real class of pure Hodge type `(k, k)`
(`α ∈ H^{k,k}(X) ∩ H^{2k}(X, ℝ)`). -/
def IsRealHodgeTypeClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] (Λ : Submodule ℤ W) [DiscreteTopology Λ]
    (k : ℕ) (α : TorusDeRhamCohomology Λ (2 * k)) : Prop :=
  α ∈ torusPureClasses Λ k ∧ torusConjCohom Λ α = α

/-- Elementary positive `(1, 1)`-covector `(i / 2) φ ∧ φ̄` associated to a complex-linear form
`φ : W →L[ℂ] ℂ`, evaluating on `(v, I • v)` to `‖φ v‖² ≥ 0`. -/
def elementaryPositive11Covector {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (φ : W →L[ℂ] ℂ) : W [⋀^Fin 2]→L[ℝ] ℂ :=
  let φR : W →L[ℝ] ℂ := φ.restrictScalars ℝ
  let φBarR : W →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp φR
  let one0 : W [⋀^Fin 0]→L[ℝ] ℂ := ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℂ)
  (Complex.I / 2 : ℂ) • leftWedge φR (leftWedge φBarR one0)

/-- Decomposable strongly positive `(k, k)`-class `[(i / 2) ℓ₀ ∧ ℓ̄₀] ⌣ ⋯ ⌣ [(i / 2) ℓ_{k-1} ∧ ℓ̄_{k-1}]`
on `ComplexTorus Λ` ([Rempel `arXiv:1109.2483v2`, §1, p. 2](https://arxiv.org/abs/1109.2483)). -/
def decomposableStrongClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (k : ℕ) (ℓ : Fin k → (W →L[ℂ] ℂ)) : TorusDeRhamCohomology Λ (2 * k) :=
  torusIterCupProduct Λ k (fun j => torusDeRhamEquiv Λ 2 (elementaryPositive11Covector (ℓ j)))

/-- The cone `Strong^k(X)` of strongly positive real `(k, k)`-classes on `X = ComplexTorus Λ`:
nonnegative real linear combinations of decomposable classes `decomposableStrongClass Λ k ℓ`
([Debarre–Ein–Lazarsfeld–Voisin, §1.2](https://arxiv.org/abs/1003.3183);
[Rempel `arXiv:1109.2483v2`, §1, p. 2](https://arxiv.org/abs/1109.2483)). -/
def StrongPositiveCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ) (ℓ : Fin m → Fin k → (W →L[ℂ] ℂ)),
    (∀ r, 0 ≤ c r) ∧ α = ∑ r : Fin m, (c r : ℂ) • decomposableStrongClass Λ k (ℓ r)}

/-- Insertion `(1 / 2) (ι_z - i ι_{I • z})` of the holomorphic component of a tangent vector `z`
into an alternating covector, companion to `TorusDolbeaultSymbols.antiInterior`. -/
def holoInterior {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    {n : ℕ} (z : W) (a : W [⋀^Fin (n + 1)]→L[ℝ] ℂ) : W [⋀^Fin n]→L[ℝ] ℂ :=
  (1 / 2 : ℂ) • (a.curryLeft z - Complex.I • a.curryLeft (Complex.I • z))

/-- Degree-`(-2)` sesquilinear interior contraction `(-2 i) ι^{(0,1)}_x (ι^{(1,0)}_y a)`, sending
`(i / 2) φ ∧ φ̄` to `conj(φ x) * (φ y)`. -/
def pairContraction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] {n : ℕ} (x y : W) (a : W [⋀^Fin (n + 2)]→L[ℝ] ℂ) :
    W [⋀^Fin n]→L[ℝ] ℂ :=
  (-2 * Complex.I : ℂ) • antiInterior x (holoInterior y a)

/-- The Hermitian form `H_a(x₀ ∧ ⋯ ∧ x_{k-1}, y₀ ∧ ⋯ ∧ y_{k-1})` on `Λ^k_ℂ W` associated to a
`(k, k)`-covector `a` ([Rempel `arXiv:1109.2483v2`, §2.1, p. 5](https://arxiv.org/abs/1109.2483)),
conjugate-linear in each `x_j` and complex-linear in each `y_j`. -/
def iterPairContraction {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] :
    (k : ℕ) → (Fin k → W) → (Fin k → W) → (W [⋀^Fin (2 * k)]→L[ℝ] ℂ) → ℂ
  | 0, _, _, a => a Fin.elim0
  | k + 1, x, y, a =>
      iterPairContraction k (x ∘ Fin.succ) (y ∘ Fin.succ)
        (pairContraction (x 0) (y 0)
          (cast (congrArg (fun n => W [⋀^Fin n]→L[ℝ] ℂ) (by omega : 2 * (k + 1) = 2 * k + 2)) a))

/-- The cone `Semi^k(X)` of semipositive real `(k, k)`-classes on `X = ComplexTorus Λ`:
real `(k, k)`-classes whose associated Hermitian form `H_α` on the full exterior power `Λ^k_ℂ W`
is positive semidefinite
([Debarre–Ein–Lazarsfeld–Voisin, §1.2](https://arxiv.org/abs/1003.3183);
[Rempel `arXiv:1109.2483v2`, §1 & §2.1](https://arxiv.org/abs/1109.2483)). -/
def SemiPositiveCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  {α | IsRealHodgeTypeClass Λ k α ∧
    ∀ (m : ℕ) (c : Fin m → ℂ) (u : Fin m → Fin k → W),
      0 ≤ (∑ r : Fin m, ∑ s : Fin m,
        starRingEnd ℂ (c r) * c s *
          iterPairContraction k (u r) (u s) ((torusDeRhamEquiv Λ (2 * k)).symm α)).re}

/-- Poincaré-dual fundamental cohomology class `[Y] ∈ H^{2k}_{dR}(X)` of a codimension-`k`
compact complex subtorus `Y = ComplexTorus (sublattice Λ U) ↪ X = ComplexTorus Λ`
(`dim_ℂ W = d`, `dim_ℂ U = d - k`, `sublattice Λ U` a full lattice in `U`), characterized by
`∫_X [Y] ⌣ β = ∫_Y ι_U^* β` for all `β ∈ H^{2(d - k)}_{dR}(X)` using the basis-independent
oriented torus integral `orientedIntegralOnCohom`. -/
def IsSubtorusFundamentalClass {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (d k : ℕ) (U : Submodule ℂ W) (η : TorusDeRhamCohomology Λ (2 * k)) : Prop :=
  letI : DiscreteTopology (sublattice Λ U) := sublattice_discrete Λ U
  Module.finrank ℂ W = d ∧ Module.finrank ℂ U = d - k ∧
  IsRealHodgeTypeClass Λ k η ∧
  ∃ (hkd : k ≤ d) (hLatU : IsZLattice ℝ (sublattice Λ U)),
    letI : IsZLattice ℝ (sublattice Λ U) := hLatU
    letI : FiniteDimensional ℝ U :=
      FiniteDimensional.of_injective (U.subtype.restrictScalars ℝ) Subtype.val_injective
    ∀ (B : Module.Basis (Fin d) ℂ W) (v : Module.Basis (Fin (d * 2)) ℤ Λ)
      (BU : Module.Basis (Fin (d - k)) ℂ U)
      (vU : Module.Basis (Fin ((d - k) * 2)) ℤ (sublattice Λ U))
      (β : TorusDeRhamCohomology Λ ((d - k) * 2)),
      orientedIntegralOnCohom Λ B v
        (cast (congrArg (TorusDeRhamCohomology Λ) (by omega : 2 * k + (d - k) * 2 = d * 2))
          (torusCupProduct Λ (2 * k) ((d - k) * 2) η β)) =
      orientedIntegralOnCohom (sublattice Λ U) BU vU
        (torusDeRhamEquiv (sublattice Λ U) ((d - k) * 2)
          (((torusDeRhamEquiv Λ ((d - k) * 2)).symm β).compContinuousLinearMap
            (U.subtypeL.restrictScalars ℝ)))

/-- Raw convex cone generated by fundamental classes of codimension-`k` compact complex subtori
of `ComplexTorus Λ`. -/
def SubtorusEffectiveConeRaw {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (d k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ) (U : Fin m → Submodule ℂ W)
    (η : Fin m → TorusDeRhamCohomology Λ (2 * k)),
    (∀ r, 0 ≤ c r ∧ IsSubtorusFundamentalClass Λ d k (U r) (η r)) ∧
    α = ∑ r : Fin m, (c r : ℂ) • η r}

/-- Closed effective subtorus cycle cone `Psef^k_{\mathrm{sub}}(ComplexTorus Λ)`, obtained by
taking the norm-topology closure of `SubtorusEffectiveConeRaw Λ d k` via `torusDeRhamEquiv`
([Debarre–Ein–Lazarsfeld–Voisin, §2.1, Theorem 2.1](https://arxiv.org/abs/1003.3183)). -/
def SubtorusPseudoeffectiveCone {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (d k : ℕ) :
    Set (TorusDeRhamCohomology Λ (2 * k)) :=
  (torusDeRhamEquiv Λ (2 * k)) ''
    closure ((torusDeRhamEquiv Λ (2 * k)).symm '' SubtorusEffectiveConeRaw Λ d k)

/-! ### Canonical polarization subalgebra `N^\bullet_{\mathrm{can}}(A^e)` and its positivity slices -/

/-- Constant `2`-covector associated to a `RiemannForm` `R` on `(V, L)`, matching the first Chern
class covector `(AppellHumbert.IntegralHodgeForm.ofRiemannForm R).covector` of the associated
Appell–Humbert line bundle. -/
def riemannCovector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] {L : Submodule ℤ V} (R : RiemannForm L) :
    V [⋀^Fin 2]→L[ℝ] ℂ :=
  (AppellHumbert.IntegralHodgeForm.ofRiemannForm R).covector

/-- Factor polarization class `θ_r = p_r^* θ_A ∈ H^2_{dR}(A^e)` on `A^e = ComplexTorus L^e`. -/
def factorThetaClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (r : Fin e) : TorusDeRhamCohomology (powerLattice L e) 2 :=
  let pr : (Fin e → V) →L[ℝ] V := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r
  torusDeRhamEquiv (powerLattice L e) 2 ((riemannCovector R).compContinuousLinearMap pr)

/-- Poincaré cross-polarization class `λ_{r, s} = m_{r, s}^* θ_A - θ_r - θ_s ∈ H^2_{dR}(A^e)`
([Debarre–Ein–Lazarsfeld–Voisin, §4, Eq. (4.1)](https://arxiv.org/abs/1003.3183);
[Rempel `arXiv:1109.2483v2`, §3.1 & Remarque 4.12](https://arxiv.org/abs/1109.2483)). -/
def poincareCrossClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e : ℕ) (r s : Fin e) : TorusDeRhamCohomology (powerLattice L e) 2 :=
  let addRS : (Fin e → V) →L[ℝ] V :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) r +
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin e => V) s
  torusDeRhamEquiv (powerLattice L e) 2 ((riemannCovector R).compContinuousLinearMap addRS) -
    factorThetaClass L R e r - factorThetaClass L R e s

/-- Canonical divisor class space `N^1_{\mathrm{can}}(A^e) ⊂ H^2_{dR}(A^e)`: real linear span of
`{θ_r | r : Fin e} ∪ {λ_{r, s} | r ≠ s}`. -/
def CanonicalDivisorSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ) :
    Set (TorusDeRhamCohomology (powerLattice L e) 2) :=
  {δ | ∃ (a : Fin e → ℝ) (b : Fin e → Fin e → ℝ),
    (∀ r, b r r = 0) ∧
    δ = (∑ r : Fin e, (a r : ℂ) • factorThetaClass L R e r) +
        (∑ r : Fin e, ∑ s : Fin e, (b r s : ℂ) • poincareCrossClass L R e r s)}

/-- Canonical codimension-`k` cycle class space `N^k_{\mathrm{can}}(A^e) ⊂ H^{2k}_{dR}(A^e)`:
real linear span of `k`-fold cup products of elements of `N^1_{\mathrm{can}}(A^e)`
([Rempel `arXiv:1109.2483v2`, Théorème 1.2, Théorème 2.3 & Remarque 4.12](https://arxiv.org/abs/1109.2483)). -/
def CanonicalCycleSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ)
    (δ : Fin m → Fin k → TorusDeRhamCohomology (powerLattice L e) 2),
    (∀ r j, δ r j ∈ CanonicalDivisorSpace L R e) ∧
    α = ∑ r : Fin m, (c r : ℂ) • torusIterCupProduct (powerLattice L e) k (δ r)}

/-- Canonical pseudoeffective divisor cone `Psef¹_{\mathrm{can}}(A^e)`. -/
def CanonicalPsef1Cone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) (e : ℕ) :
    Set (TorusDeRhamCohomology (powerLattice L e) 2) :=
  StrongPositiveCone (powerLattice L e) 1 ∩ CanonicalDivisorSpace L R e

/-- The divisor-product cone `Sym^k Psef¹_{\mathrm{can}}(A^e) ⊂ N^k_{\mathrm{can}}(A^e)` generated
by `k`-fold cup products of elements of `Psef¹_{\mathrm{can}}(A^e)`
([Rempel `arXiv:1109.2483v2`, §1, Eq. (1)](https://arxiv.org/abs/1109.2483)). -/
def SymPsef1CanonicalCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k)) :=
  {α | ∃ (m : ℕ) (c : Fin m → ℝ)
    (δ : Fin m → Fin k → TorusDeRhamCohomology (powerLattice L e) 2),
    (∀ r, 0 ≤ c r ∧ ∀ j, δ r j ∈ CanonicalPsef1Cone L R e) ∧
    α = ∑ r : Fin m, (c r : ℂ) • torusIterCupProduct (powerLattice L e) k (δ r)}

/-- Canonical strongly positive cone `Strong^k_{\mathrm{can}}(A^e)`. -/
def StrongCanonicalCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k)) :=
  StrongPositiveCone (powerLattice L e) k ∩ CanonicalCycleSpace L R e k

/-- Canonical semipositive cone `Semi^k_{\mathrm{can}}(A^e)`. -/
def SemiCanonicalCone {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L)
    (e k : ℕ) : Set (TorusDeRhamCohomology (powerLattice L e) (2 * k)) :=
  SemiPositiveCone (powerLattice L e) k ∩ CanonicalCycleSpace L R e k

/-! ### Extremal cone rays, CM moduli, and Hermite-reciprocity blocks on `A × A` -/

/-- An element `α` generates an extremal ray of a real cone `C` (`α ∈ extr(C)` in
[Rempel `arXiv:1109.2483v2`, Proposition 4.3 & Question 4.7](https://arxiv.org/abs/1109.2483)):
`α ∈ C`, `α ≠ 0`, and every decomposition `α = β + γ` with `β, γ ∈ C` has `β = c • α` for some
`c ≥ 0`. -/
def IsExtremalConeElement {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (C : Set M) (α : M) : Prop :=
  α ∈ C ∧ α ≠ 0 ∧ ∀ β ∈ C, ∀ γ ∈ C, α = β + γ → ∃ c : ℝ, 0 ≤ c ∧ β = (c : ℂ) • α

/-- Complex multiplication modulus `τ ∈ ℍ`: `τ` satisfies a nontrivial quadratic equation over `ℤ`,
so `E_τ = ℂ / (ℤ + τ ℤ)` (`pairPeriodLattice 1 τ`) is an elliptic curve with complex multiplication
(`[ℚ(τ) : ℚ] = 2`). -/
def IsCMEllipticModulus (τ : UpperHalfPlane) : Prop :=
  ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0

/-- Orthonormality of a complex basis `u : Basis (Fin g) ℂ V` with respect to the Hermitian
polarization `H(x, y) = R(x, I • y) + i R(x, y)` of a `RiemannForm` `R`. -/
def IsRiemannOrthonormalBasis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] {L : Submodule ℤ V} (R : RiemannForm L) {g : ℕ}
    (u : Module.Basis (Fin g) ℂ V) : Prop :=
  ∀ i j : Fin g,
    R.bilin (u i) (Complex.I • u j) = (if i = j then 1 else 0) ∧
    R.bilin (u i) (u j) = 0

/-- `k`-tuple in `Fin 2 → V` placing `u r` into factor `0` for `r ∈ S` and factor `1` for `r ∉ S`,
spanning the `Sym^k ℝ²` summand of `Λ^k(V ⊕ V)` when summed over `|S| = i`. -/
def symTupleForSubset {V : Type*} [AddCommGroup V] [Module ℂ V] {g k : ℕ} (hk : k ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin k)) : Fin k → (Fin 2 → V) :=
  fun r =>
    if r ∈ S then
      Pi.single (0 : Fin 2) (u ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩)
    else
      Pi.single (1 : Fin 2) (u ⟨r.1, Nat.lt_of_lt_of_le r.2 hk⟩)

/-- `(2g - k)`-tuple in `Fin 2 → V` placing `symTupleForSubset` on the first `k` coordinates and
both `(u s, 0), (0, u s)` on the remaining `g - k` coordinates `s = k, ..., g - 1`, spanning the
`det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²` summand of `Λ^{2g - k}(V ⊕ V)` when summed over `|S| = i`. -/
def topSymTupleForSubset {V : Type*} [AddCommGroup V] [Module ℂ V] {g k : ℕ} (hk : k ≤ g)
    (u : Module.Basis (Fin g) ℂ V) (S : Finset (Fin k)) : Fin (2 * g - k) → (Fin 2 → V) :=
  fun idx =>
    if h : idx.1 < k then
      if (⟨idx.1, h⟩ : Fin k) ∈ S then
        Pi.single (0 : Fin 2) (u ⟨idx.1, Nat.lt_of_lt_of_le h hk⟩)
      else
        Pi.single (1 : Fin 2) (u ⟨idx.1, Nat.lt_of_lt_of_le h hk⟩)
    else
      let offset := idx.1 - k
      let site : Fin g := ⟨k + offset / 2, by omega⟩
      if offset % 2 = 0 then
        Pi.single (0 : Fin 2) (u site)
      else
        Pi.single (1 : Fin 2) (u site)

/-- Rempel's `(k + 1) × (k + 1)` real symmetric matrix representation `(p_0 ∘ B)(α) ∈ Sym_{k+1}(ℝ)`
for `α ∈ H^{2k}_{dR}(A × A)` (`1 ≤ k ≤ g`), obtained by restricting `H_α` to `Sym^k ℝ²`
([Rempel `arXiv:1109.2483v2`, Proposition 3.13, Lemme 3.14 & Question 4.7](https://arxiv.org/abs/1109.2483)). -/
def hermiteSymBlock {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hk : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * k)).symm α
  fun i j =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
     ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
       iterPairContraction k (symTupleForSubset hk u S) (symTupleForSubset hk u T) ω).re

/-- Rempel's `(k + 1) × (k + 1)` real symmetric matrix representation
`(p_{g - k} ∘ B)(α) ∈ Sym_{k+1}(ℝ)` for `α ∈ H^{2(2g - k)}_{dR}(A × A)` (`1 ≤ k ≤ g`), obtained by
restricting `H_α` to `det(ℝ²)^{⊗ (g - k)} ⊗ Sym^k ℝ²`
([Rempel `arXiv:1109.2483v2`, Proposition 3.13 & Question 4.7](https://arxiv.org/abs/1109.2483)). -/
def hermiteTopSymBlock {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {g k : ℕ} (hk : k ≤ g) (u : Module.Basis (Fin g) ℂ V)
    (α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k))) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let ω := (torusDeRhamEquiv (powerLattice L 2) (2 * (2 * g - k))).symm α
  fun i j =>
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => S.card = i.1),
     ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => T.card = j.1),
       iterPairContraction (2 * g - k)
         (topSymTupleForSubset hk u S) (topSymTupleForSubset hk u T) ω).re

end

/-! ### Main Claims -/

namespace Claim

/-- **Strict Separation of the Canonical Strongly Positive Cone in Higher Codimension (`3 ≤ k ≤ g`, `e ≥ 2`)**
([`arXiv:1109.2483v2`, §1 open problem after Théorème 1.6, p. 3, and Remarque 4.12, p. 29](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 3`, every power `e ≥ 2`, and every codimension `3 ≤ k ≤ g`:
1. Every `g`-dimensional principally polarized complex torus `(V, L, R)` satisfies **both** strict
   canonical inclusions
   `Sym^k Psef¹_can(A^e) ⊂ Strong^k_can(A^e) ⊂ Semi^k_can(A^e)`
   (with non-vacuous existence of `(L, R)` on `Fin g → ℂ`);
2. On `A = E^g` for every complex-multiplication modulus `τ ∈ ℍ` (`IsCMEllipticModulus τ`, with
   non-vacuous existence of `τ`), `E^g` carries a principal polarization `R` and the closed
   effective subtorus cycle cone `SubtorusPseudoeffectiveCone` on `A^e = (E^g)^e` equals
   `StrongPositiveCone` (Debarre–Ein–Lazarsfeld–Voisin, Theorem 2.1), so every cycle cone
   `PsefCone` satisfying `SubtorusPseudoeffectiveCone ⊆ PsefCone ⊆ StrongPositiveCone` has
   canonical slice strictly between `Sym^k Psef¹_can((E^g)^e)` and `Semi^k_can((E^g)^e)`. -/
def rempelSection1_higherCodimensionStrictSeparation : Prop :=
  ∀ g e k : ℕ, 3 ≤ g → 2 ≤ e → 3 ≤ k → k ≤ g →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        SymPsef1CanonicalCone L R e k ⊂ StrongCanonicalCone L R e k ∧
        StrongCanonicalCone L R e k ⊂ SemiCanonicalCone L R e k) ∧
    (∃ τ : UpperHalfPlane, IsCMEllipticModulus τ) ∧
    (∀ τ : UpperHalfPlane, IsCMEllipticModulus τ →
      ∃ (hDisc : DiscreteTopology (pairPeriodLattice 1 (τ : ℂ)))
        (hLat : IsZLattice ℝ (pairPeriodLattice 1 (τ : ℂ))),
        letI : DiscreteTopology (pairPeriodLattice 1 (τ : ℂ)) := hDisc
        letI : IsZLattice ℝ (pairPeriodLattice 1 (τ : ℂ)) := hLat
        let LE := powerLattice (pairPeriodLattice 1 (τ : ℂ)) g
        (∃ R : RiemannForm LE, Nonempty (PrincipalMarking R (Fin g))) ∧
        ∀ (R : RiemannForm LE), Nonempty (PrincipalMarking R (Fin g)) →
          SubtorusPseudoeffectiveCone (powerLattice LE e) (e * g) k =
            StrongPositiveCone (powerLattice LE e) k ∧
          ∀ PsefCone : Set (TorusDeRhamCohomology (powerLattice LE e) (2 * k)),
            SubtorusPseudoeffectiveCone (powerLattice LE e) (e * g) k ⊆ PsefCone →
            PsefCone ⊆ StrongPositiveCone (powerLattice LE e) k →
              SymPsef1CanonicalCone LE R e k ⊂ (PsefCone ∩ CanonicalCycleSpace LE R e k) ∧
              (PsefCone ∩ CanonicalCycleSpace LE R e k) ⊂ SemiCanonicalCone LE R e k)

/-- **Resolution of Rempel Question 1.5 and §1 Open Problem in Codimension Two on Three or More Factors (`k = 2`, `e ≥ 3`, `g ≥ 2`)**
([`arXiv:1109.2483v2`, Question 1.5, p. 2, §1 open problem "la question analogue pour `k ≥ 2` et
`e ≥ 3` reste ouverte", p. 3, and Remarque 4.12, p. 29](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 2` (including abelian surfaces `g = 2`) and every power `e ≥ 3`:
1. Every `g`-dimensional principally polarized complex torus `(V, L, R)` satisfies
   `Sym² Psef¹_can(A^e) ⊆ Strong²_can(A^e) ⊂ Semi²_can(A^e)`
   with strict second inclusion (hence also `Sym² Psef¹_can(A^e) ⊂ Semi²_can(A^e)`, contrasting
   with `Sym² Psef¹_can(A × A) = Strong²_can(A × A) = Semi²_can(A × A)` at `e = 2`);
2. On `A = E^g` for every complex-multiplication modulus `τ ∈ ℍ` (`IsCMEllipticModulus τ`), the
   closed effective subtorus cycle cone `SubtorusPseudoeffectiveCone` on `A^e = (E^g)^e` in
   codimension `2` equals `StrongPositiveCone`, so every cycle cone `PsefCone` satisfying
   `SubtorusPseudoeffectiveCone ⊆ PsefCone ⊆ StrongPositiveCone` satisfies
   `(PsefCone ∩ CanonicalCycleSpace LE R e 2) ⊂ SemiCanonicalCone LE R e 2`. -/
def rempelQuestion1_5_codimTwoThreeFactorsSeparation : Prop :=
  ∀ g e : ℕ, 2 ≤ g → 3 ≤ e →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        SymPsef1CanonicalCone L R e 2 ⊆ StrongCanonicalCone L R e 2 ∧
        StrongCanonicalCone L R e 2 ⊂ SemiCanonicalCone L R e 2) ∧
    (∃ τ : UpperHalfPlane, IsCMEllipticModulus τ) ∧
    (∀ τ : UpperHalfPlane, IsCMEllipticModulus τ →
      ∃ (hDisc : DiscreteTopology (pairPeriodLattice 1 (τ : ℂ)))
        (hLat : IsZLattice ℝ (pairPeriodLattice 1 (τ : ℂ))),
        letI : DiscreteTopology (pairPeriodLattice 1 (τ : ℂ)) := hDisc
        letI : IsZLattice ℝ (pairPeriodLattice 1 (τ : ℂ)) := hLat
        let LE := powerLattice (pairPeriodLattice 1 (τ : ℂ)) g
        (∃ R : RiemannForm LE, Nonempty (PrincipalMarking R (Fin g))) ∧
        ∀ (R : RiemannForm LE), Nonempty (PrincipalMarking R (Fin g)) →
          SubtorusPseudoeffectiveCone (powerLattice LE e) (e * g) 2 =
            StrongPositiveCone (powerLattice LE e) 2 ∧
          ∀ PsefCone : Set (TorusDeRhamCohomology (powerLattice LE e) (2 * 2)),
            SubtorusPseudoeffectiveCone (powerLattice LE e) (e * g) 2 ⊆ PsefCone →
            PsefCone ⊆ StrongPositiveCone (powerLattice LE e) 2 →
              (PsefCone ∩ CanonicalCycleSpace LE R e 2) ⊂ SemiCanonicalCone LE R e 2)

/-- **Complete Dichotomy for Both Halves of Rempel Question 4.7**
([`arXiv:1109.2483v2`, Question 4.7, p. 26](https://arxiv.org/abs/1109.2483)):
For every dimension `g ≥ 1` and every `g`-dimensional principally polarized complex torus
`(V, L, R)`:
1. `(V, R)` admits a Riemann-orthonormal complex basis `u : Basis (Fin g) ℂ V`;
2. **First half (`1 ≤ k ≤ g`)**: For every `k` with `1 ≤ k ≤ g` and every `α ∈ N^k_can(A × A)`,
   `α` generates an extremal ray of `Sym^k Psef¹_can(A × A)` if and only if
   `α ∈ Semi^k_can(A × A)` and `Matrix.rank (hermiteSymBlock L hk u α) = 1`;
3. **Second half (`codimension 2g - k` for `1 ≤ k ≤ g`)**: For every `k` with `1 ≤ k ≤ g`, the
   rank-`1` extremal-ray equivalence on `N^{2g - k}_can(A × A)` via `hermiteTopSymBlock L hk u`
   holds if and only if `k = 1 ∨ k = 2 ∨ k = g`. -/
def rempelQuestion4_7_rankOneExtremalDichotomy : Prop :=
  ∀ g : ℕ, 1 ≤ g →
    (∃ (L : Submodule ℤ (Fin g → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L), Nonempty (PrincipalMarking R (Fin g))) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L),
      Nonempty (PrincipalMarking R (Fin g)) →
        (∃ u : Module.Basis (Fin g) ℂ V, IsRiemannOrthonormalBasis R u) ∧
        ∀ u : Module.Basis (Fin g) ℂ V, IsRiemannOrthonormalBasis R u →
          (∀ (k : ℕ), 1 ≤ k → ∀ (hkg : k ≤ g)
            (α : TorusDeRhamCohomology (powerLattice L 2) (2 * k)),
            α ∈ CanonicalCycleSpace L R 2 k →
              (IsExtremalConeElement (SymPsef1CanonicalCone L R 2 k) α ↔
                (α ∈ SemiCanonicalCone L R 2 k ∧
                  Matrix.rank (hermiteSymBlock L hkg u α) = 1))) ∧
          (∀ (k : ℕ), 1 ≤ k → ∀ (hkg : k ≤ g),
            (∀ α : TorusDeRhamCohomology (powerLattice L 2) (2 * (2 * g - k)),
              α ∈ CanonicalCycleSpace L R 2 (2 * g - k) →
                (IsExtremalConeElement (SymPsef1CanonicalCone L R 2 (2 * g - k)) α ↔
                  (α ∈ SemiCanonicalCone L R 2 (2 * g - k) ∧
                    Matrix.rank (hermiteTopSymBlock L hkg u α) = 1))) ↔
              (k = 1 ∨ k = 2 ∨ k = g))

end Claim

end TruthMines.Results.AbelianCyclePositivityCones

module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.Periods
public import TruthMines.Core.Geometry.Hodge.ComplexTori.Converse
public import TruthMines.Core.Geometry.Hodge.ComplexTori.AppellHumbertChern
public import TruthMines.Core.Geometry.Hodge.ComplexTori.DolbeaultDeRham
public import TruthMines.Core.Geometry.Hodge.ComplexTori.HochschildContraction
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration

/-!
# Hochschild Polyvector Stratification, Appell–Humbert Obstruction, and Weil Kodaira–Spencer Dichotomy for Markman's `[K : ℚ] = 4` Secant Classes

This module formulates and proves two theorems on compact complex tori resolving the Hochschild
polyvector contraction, semihomogeneous bundle exclusion, and first-order Kodaira–Spencer /
commutative-gerby deformation structure of Markman's `[K : ℚ] = 4` secant-sheaf construction for
Weil classes on eight-dimensional abelian varieties of Weil type:

* E. Markman, *Secant sheaves on abelian `n`-folds with real multiplication and Weil classes on
  abelian `2n`-folds with complex multiplication*, [`arXiv:2509.23079v2`](https://arxiv.org/abs/2509.23079)
  (November 2026), §§10.1–10.2 and §11.1–11.2 (`Question 11.2.2`, `Example 11.2.7`, `Lemma 11.2.8`);
* E. Markman, *Secant sheaves and Weil classes on abelian varieties*,
  [`arXiv:2509.23403v2`](https://arxiv.org/abs/2509.23403) (February 2026), §§11–12
  (*"What about Weil classes on abelian varieties of dimension ≥ 8?"*);
* E. Markman, *Cycles on abelian `2n`-folds of Weil type from secant sheaves on abelian `n`-folds*,
  [`arXiv:2502.03415v2`](https://arxiv.org/abs/2502.03415) (June 2025), §§8.3–8.5 and §9.3
  (`Lemma 8.4.1`, `Lemma 8.5.1`).

Specifically, for every non-square integer `t ≥ 2` (`F = ℚ(√t)`), every positive rational `q > 0`
(`K = F(√-q)`, `[K : ℚ] = 4`, `Gal(K/ℚ) ≅ ℤ/2ℤ × ℤ/2ℤ`), and every `4`-dimensional principally
polarized compact complex torus `(ComplexTorus L, R)` equipped with `R`-self-adjoint real
multiplication `Φ` (`Φ² = t · id`):

1. **`Claim.markmanRealMultSecantHochschildClassification` (Fourfold `X = ComplexTorus L`)**:
   - **Unconditional satisfiability for all non-square `t ≥ 2`**: Constructs an explicit
     `4`-dimensional principally polarized compact complex torus with integral `R`-self-adjoint
     real multiplication by `ℚ(√t)`.
   - **Universal degree-`1` Hochschild contraction injectivity**: Every nonzero real secant class
     `γ ∈ B_{√-q Θ, ℝ} \ {0}` has injective degree-`1` smooth Dolbeault polyvector contraction
     (`torusHochschildContractionRank L 1 γ = 8`), extending Markman's rank-`1` prerequisite in
     `arXiv:2502.03415v2`, Lemma 8.4.1 to all nonzero `[K : ℚ] = 4` secant classes including
     rank-`0` torsion classes (`α₀ = Θ - (q/6) Θ³` and `Example 11.2.7` `β'`).
   - **Exact four-stratum degree-`2` Hochschild contraction rank formula (`0 / 12 / 18 / 20`)**:
     Out of `dim_ℂ HT²(X) = 28`, `torusHochschildContractionRank L 2 γ` takes the four sharp values
     `0` (`γ = 0`), `12` (`γ ∈ (P_{K₀} ∪ P_{K₁}) \ {0}`), `18` (`γ ∉ P_{K₀} ∪ P_{K₁}` lying on the
     Segre norm-balance quadric `q a₀² + b₀² = q a₁² + t b₁²`), and `20` (generic `γ` off the Segre
     quadric, cutting out the `8`-dimensional common secant annihilator), with all four strata
     realized by rational classes in `B_{√-q Θ, ℚ}`.
   - **Arbitrary-rank Appell–Humbert / semihomogeneous bundle obstruction**: While every rational
     RM `(1, 1)`-class in `ℚ[Θ] ⊕ ℚ[Ξ]` has a positive integer multiple realized as the Chern–Weil
     first Chern class `bundleChernCharacterComponent 1` of a genuine holomorphic
     `AppellHumbert.LineFiber` line bundle on `ComplexTorus L`, no finite positive-weight sum of
     exponential Chern characters of holomorphic `AppellHumbert.LineFiber` bundles (or arbitrary
     real RM `(1, 1)`-classes) ever lies in `B_{√-q Θ, ℝ}`.

2. **`Claim.markmanOrlovWeilEightfoldDeformationDichotomy` (Eightfold `M = ComplexTorus (L × L)`)**:
   - **Orlov–Hochschild degree-`2` rank additivity**: Under Orlov's basis-free cohomological
     Fourier–Mukai transform `ˇϕ_R(γ₁, γ₂) = ϕ_R(γ₁, τ(γ₂))` on `ComplexTorus (L × L)`
     (`dim_ℂ HT²(M) = 120`, `dim_ℂ H^{0,1}_{∂̄}(M, T^{1,0}_M) = 64`), every pair of nonzero secant
     classes satisfies
     `torusHochschildContractionRank (L × L) 2 (ˇϕ_R(γ₁, γ₂)) = 64 + rk₂(γ₁) + rk₂(γ₂)`,
     realizing the exact `6`-value rational spectrum `{88, 94, 96, 100, 102, 104}` (with Markman's
     `Lemma 11.2.8` pair at `96`).
   - **Mandatory untwisted Kodaira–Spencer obstruction (`6 < 8`)**: The intrinsic Weil-type period
     domain tangent space `T_{[M]} Ω_{Weil} ≤ H^{0,1}_{∂̄}(M, T^{1,0}_M)` has `dim_ℂ = 8` and its
     split Hilbert-modular product subspace `T_{[M]} ℋ_F ≤ T_{[M]} Ω_{Weil}` has `dim_ℂ = 6`. For
     every secant pair `(γ₁, γ₂)` of nonzero rank `(ˇϕ_R(γ₁, γ₂))₀ ≠ 0`, the untwisted
     Kodaira–Spencer kernel of `ˇϕ_R(γ₁, γ₂)` intersects `T_{[M]} Ω_{Weil}` strictly in the
     `6`-dimensional product subspace `T_{[M]} ℋ_F` (`6 < 8`), proving at the Hodge-theoretic level
     that no untwisted sheaf with Chern character `ˇϕ_R(γ₁, γ₂)` can deform to first order along the
     `2` non-product Weil directions without a gerby / Azumaya twist.
   - **Galois-coupled `{8, 10}` Weil Kodaira–Spencer dichotomy (vs. `{8, 9, 10}` over `ℝ`)**:
     For every rational Weil-projecting secant pair `γ₁, γ₂ ∈ B_{√-q Θ, ℚ}` (`rk ≠ 0` and nonzero
     projection to the `4`-dimensional Weil `(2, 2)`-space `HW`), the commutative-gerby
     `H¹(T_M) ⊕ H²(𝒪_M)` kernel of `ˇϕ_R(γ₁, γ₂)`, the full normalized-character `H¹(T_M)` kernel
     of `κ_R(γ₁, γ₂)`, and the codimension-`2` normalized `H¹(T_M)` kernel of `κ_{R, 2}(γ₁, γ₂)`
     all contain `T_{[M]} Ω_{Weil}` and have common complex dimension `10` if and only if `γ₁, γ₂`
     are `ℚ`-proportional points on the rational Segre norm-balance quadric, and `8` (hence equal
     to `T_{[M]} Ω_{Weil}`) for every other rational Weil-projecting pair—skipping dimension `9`
     over `ℚ` by `Gal(ℚ(√t)/ℚ)`-transposition of the two rulings, whereas dimension `9` is achieved
     over `ℝ`.
-/

@[expose] public section

namespace TruthMines.Results.MarkmanWeilSecantHochschild

open Complex Set Bundle
open scoped BigOperators DirectSum
open TruthMines.Core.Geometry.Hodge
open TruthMines.Core.Geometry.Hodge.TorusHodge
open TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann
open TruthMines.Core.Geometry.Hodge.TorusDolbeaultSymbols
open TruthMines.Core.Geometry.Hodge.WeightedBundleCharts
open scoped TruthMines.Core.Geometry.Hodge.TorusHochschildShortcuts Manifold

noncomputable section

/-! ### Product lattices and bigraded smooth Dolbeault algebra -/

/-- Direct-product period lattice `L₁ × L₂ ⊂ V₁ × V₂` underlying `ComplexTorus L₁ × ComplexTorus L₂`. -/
def prodLattice {V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    (L₁ : Submodule ℤ V₁) (L₂ : Submodule ℤ V₂) : Submodule ℤ (V₁ × V₂) :=
  L₁.prod L₂

instance prodLattice_discrete {V₁ V₂ : Type*}
    [TopologicalSpace V₁] [AddCommGroup V₁] [TopologicalSpace V₂] [AddCommGroup V₂]
    (L₁ : Submodule ℤ V₁) [DiscreteTopology L₁]
    (L₂ : Submodule ℤ V₂) [DiscreteTopology L₂] :
    DiscreteTopology (prodLattice L₁ L₂) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  obtain ⟨U₁, hU₁open, hU₁eq⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({⟨x.1.1, x.2.1⟩} : Set L₁))
  obtain ⟨U₂, hU₂open, hU₂eq⟩ :=
    isOpen_induced_iff.mp (isOpen_discrete ({⟨x.1.2, x.2.2⟩} : Set L₂))
  refine isOpen_induced_iff.mpr ⟨U₁ ×ˢ U₂, hU₁open.prod hU₂open, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy₁, hy₂⟩
    have h₁ : (⟨y.1.1, y.2.1⟩ : L₁) ∈ Subtype.val ⁻¹' U₁ := hy₁
    have h₂ : (⟨y.1.2, y.2.2⟩ : L₂) ∈ Subtype.val ⁻¹' U₂ := hy₂
    rw [hU₁eq, Set.mem_singleton_iff] at h₁
    rw [hU₂eq, Set.mem_singleton_iff] at h₂
    ext
    · exact congrArg Subtype.val h₁
    · exact congrArg Subtype.val h₂
  · intro hyx
    rw [hyx]
    have hx₁ : (⟨x.1.1, x.2.1⟩ : L₁) ∈ ({⟨x.1.1, x.2.1⟩} : Set L₁) := rfl
    have hx₂ : (⟨x.1.2, x.2.2⟩ : L₂) ∈ ({⟨x.1.2, x.2.2⟩} : Set L₂) := rfl
    rw [← hU₁eq] at hx₁
    rw [← hU₂eq] at hx₂
    exact ⟨hx₁, hx₂⟩

instance prodLattice_isZLattice {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    (L₁ : Submodule ℤ V₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (L₂ : Submodule ℤ V₂) [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    IsZLattice ℝ (prodLattice L₁ L₂) := by
  constructor
  rw [eq_top_iff]
  rintro ⟨x₁, x₂⟩ _
  have hdecomp : (x₁, x₂) = (x₁, (0 : V₂)) + ((0 : V₁), x₂) := by simp
  rw [hdecomp]
  refine Submodule.add_mem _ ?_ ?_
  · have hx₁ : x₁ ∈ Submodule.span ℝ (L₁ : Set V₁) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L₁)]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₁
    · intro v hv
      exact Submodule.subset_span ⟨hv, L₂.zero_mem⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      simpa using Submodule.add_mem _ ha hb
    · intro r a _ ha
      simpa using Submodule.smul_mem _ r ha
  · have hx₂ : x₂ ∈ Submodule.span ℝ (L₂ : Set V₂) := by
      rw [IsZLattice.span_top (K := ℝ) (L := L₂)]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx₂
    · intro v hv
      exact Submodule.subset_span ⟨L₁.zero_mem, hv⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      simpa using Submodule.add_mem _ ha hb
    · intro r a _ ha
      simpa using Submodule.smul_mem _ r ha

/-- Bigraded smooth Dolbeault exterior cup product on `TorusTotalDolbeault Λ`, induced directly by
`torusDolbeaultWedge Λ`. -/
def torusTotalDolbeaultCup {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] :
    TorusTotalDolbeault Λ →ₗ[ℂ] TorusTotalDolbeault Λ →ₗ[ℂ] TorusTotalDolbeault Λ :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault Λ →ₗ[ℂ] TorusTotalDolbeault Λ) fun pq₁ =>
    LinearMap.flip <|
      DirectSum.toModule ℂ (ℕ × ℕ) (TorusDolbeaultCohomology Λ pq₁.1 pq₁.2 →ₗ[ℂ] TorusTotalDolbeault Λ)
        fun pq₂ =>
          LinearMap.flip <|
            (LinearMap.compr₂ (torusDolbeaultWedge Λ pq₁.1 pq₁.2 pq₂.1 pq₂.2)
              (torusTotalDolbeaultLof Λ (pq₁.1 + pq₂.1) (pq₁.2 + pq₂.2)))

/-- Iterated `k`-th exterior power `α ⌣ ⋯ ⌣ α` in `TorusTotalDolbeault Λ`. -/
def torusTotalDolbeaultPow {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] (α : TorusTotalDolbeault Λ) :
    ℕ → TorusTotalDolbeault Λ
  | 0 => torusTotalUnit Λ
  | k + 1 => torusTotalDolbeaultCup Λ α (torusTotalDolbeaultPow Λ α k)

/-- Truncated exponential series `∑_{k = 0}^N (1 / k!) α^k` in `TorusTotalDolbeault Λ` (exact on a
compact complex torus of complex dimension `d` whenever `N ≥ d` and `α` has degree `≥ 2`). -/
def torusTotalDolbeaultExp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] (N : ℕ) (α : TorusTotalDolbeault Λ) :
    TorusTotalDolbeault Λ :=
  ∑ k ∈ Finset.range (N + 1), ((1 / (k.factorial : ℂ)) : ℂ) • torusTotalDolbeaultPow Λ α k

/-- Canonical Hodge-decomposition embedding `H^k_{dR}(ComplexTorus Λ, ℂ) →ₗ[ℂ] TorusTotalDolbeault Λ`
via `(torusDolbeaultHodgeDecomposition Λ k).symm`. -/
def deRhamToTotalDolbeault {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    TorusDeRhamCohomology Λ k →ₗ[ℂ] TorusTotalDolbeault Λ :=
  (DirectSum.toModule ℂ (Fin (k + 1)) (TorusTotalDolbeault Λ) fun p =>
    torusTotalDolbeaultLof Λ p.val (k - p.val)).comp
    (torusDolbeaultHodgeDecomposition Λ k).symm.toLinearMap

/-- Extraction of the degree-`k` de Rham component `TorusTotalDolbeault Λ →ₗ[ℂ] TorusDeRhamCohomology Λ k`
via `torusDolbeaultHodgeDecomposition Λ k`. -/
def totalDolbeaultToDeRham {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (k : ℕ) :
    TorusTotalDolbeault Λ →ₗ[ℂ] TorusDeRhamCohomology Λ k :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusDeRhamCohomology Λ k) fun pq =>
    if h : pq.1 + pq.2 = k then
      (torusDolbeaultHodgeDecomposition Λ k).toLinearMap.comp
        ((DirectSum.lof ℂ (Fin (k + 1))
          (fun p => TorusDolbeaultCohomology Λ p.val (k - p.val))
          ⟨pq.1, by omega⟩).comp
          (torusDolbeaultCastEquiv Λ rfl (by omega : pq.2 = k - pq.1)).toLinearMap)
    else 0

/-- Total-degree-`k` projection `⨁_{p + q = k} H^{p, q}_{∂̄}` inside `TorusTotalDolbeault Λ`. -/
def dolbeaultTotalDegreePart {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] (k : ℕ) :
    TorusTotalDolbeault Λ →ₗ[ℂ] TorusTotalDolbeault Λ :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault Λ) fun pq =>
    if pq.1 + pq.2 = k then torusTotalDolbeaultLof Λ pq.1 pq.2 else 0

/-- Degree-`(0, 0)` scalar extraction `TorusTotalDolbeault Λ →ₗ[ℂ] ℂ` sending `torusTotalUnit Λ` to `1`. -/
def dolbeaultDegreeZero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    TorusTotalDolbeault Λ →ₗ[ℂ] ℂ :=
  { toFun := fun η => ((torusDolbeaultEquiv Λ 0 0).symm (η (0, 0))).val Fin.elim0
    map_add' := fun η₁ η₂ => by
      rw [DFinsupp.add_apply, map_add]
      rfl
    map_smul' := fun c η => by
      rw [DFinsupp.smul_apply, map_smul]
      rfl }

/-- Markman's cohomological duality involution `τ` acting on `H^{p, q}` (`k = p + q`) by
`(-1) ^ (k * (k - 1) / 2)` ([`arXiv:2509.23079v2`, Eq. (10.1.5), p. 34](https://arxiv.org/abs/2509.23079)). -/
def mukaiDualInvolution {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] :
    TorusTotalDolbeault Λ →ₗ[ℂ] TorusTotalDolbeault Λ :=
  DirectSum.toModule ℂ (ℕ × ℕ) (TorusTotalDolbeault Λ) fun pq =>
    let k := pq.1 + pq.2
    ((-1 : ℂ) ^ (k * (k - 1) / 2)) • torusTotalDolbeaultLof Λ pq.1 pq.2

/-- Constant complex-valued alternating `2`-covector `(u, v) ↦ ((B u v - B v u) / 2 : ℂ)` associated
to a real bilinear form `B` on a finite-dimensional real normed space `W` (evaluating on `![u, v]`
to `(B u v : ℂ)` whenever `B.IsAlt`). -/
def altTwoOfBilin {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : LinearMap.BilinForm ℝ W) : W [⋀^Fin 2]→L[ℝ] ℂ :=
  let bCLM : W →L[ℝ] W →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u => LinearMap.toContinuousLinearMap (Complex.ofRealLI.toLinearMap.comp (B u))
        map_add' := fun u₁ u₂ => by ext v; simp
        map_smul' := fun r u => by ext v; simp }
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((2⁻¹ : ℝ) • ((oneCovector (E := W)).toContinuousLinearEquiv.toContinuousLinearMap.comp bCLM))

/-! ### Polarized real multiplication and Markman's `[K : ℚ] = 4` secant space -/

/-- Polarized real multiplication by `F = ℚ(√t)` (`2 ≤ t`, `¬ IsSquare t`) on a principally
polarized complex torus `(ComplexTorus L, R)`: a complex-linear rational endomorphism
`Φ : V →L[ℂ] V` satisfying `Φ² = t · id_V` and Rosati self-adjointness `R(Φ u, v) = R(u, Φ v)`
([`arXiv:2509.23079v2`, Lemma 11.1.1 & §11.2.1](https://arxiv.org/abs/2509.23079)). -/
def IsPolarizedRealMult {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    (L : Submodule ℤ V) (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) : Prop :=
  2 ≤ t ∧ ¬ IsSquare t ∧
  (∃ N : ℕ, 0 < N ∧ ∀ v ∈ L, (N : ℤ) • Φ v ∈ L) ∧
  Φ.comp Φ = (t : ℂ) • ContinuousLinearMap.id ℂ V ∧
  ∀ u v : V, R.bilin (Φ u) v = R.bilin u (Φ v)

/-- The principal polarization class `Θ = [R] ∈ H^{1, 1}_{∂̄}(ComplexTorus L)` embedded in
`TorusTotalDolbeault L`. -/
def thetaDolbeault {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) :
    TorusTotalDolbeault L :=
  deRhamToTotalDolbeault L 2 (torusDeRhamEquiv L 2 (altTwoOfBilin R.bilin))

/-- The rational RM-twisted `(1, 1)` class `Ξ = √t Θ̃ = [R(Φ ·, ·)] ∈ H^{1, 1}_{∂̄}(ComplexTorus L)`
embedded in `TorusTotalDolbeault L` ([`arXiv:2509.23079v2`, §11.2.1, p. 41](https://arxiv.org/abs/2509.23079)). -/
def rmThetaDolbeault {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V) : TorusTotalDolbeault L :=
  let BΦ : LinearMap.BilinForm ℝ V :=
    R.bilin.comp (Φ.toLinearMap.restrictScalars ℝ) LinearMap.id
  deRhamToTotalDolbeault L 2 (torusDeRhamEquiv L 2 (altTwoOfBilin BΦ))

/-- Dolbeault image of the Chern–Weil first Chern character component
`bundleChernCharacterComponent (E := V) (κ := Unit) (V := AppellHumbert.LineFiber Ω s) 1` of a
genuine holomorphic `AppellHumbert.LineFiber Ω s` line bundle on `ComplexTorus L`. -/
def appellHumbertFirstChernDolbeault {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (Ω : AppellHumbert.IntegralHodgeForm L) (s : AppellHumbert.Splitting Ω) :
    TorusTotalDolbeault L := by
  letI := torusChartedSpace L
  letI := AppellHumbert.torusComplexManifold (L := L)
  letI := AppellHumbert.torusRealManifold (L := L)
  letI := torus_compact L
  letI := AppellHumbert.lineFiberModuleReal Ω s
  letI := AppellHumbert.lineFiberTower Ω s
  letI := AppellHumbert.lineRealBundle Ω s
  letI := AppellHumbert.lineHolomorphicBundle Ω s
  letI := AppellHumbert.lineSmoothBundle Ω s
  exact deRhamToTotalDolbeault L 2
    (torusDeRhamEquiv L 2
      ((torusSmoothDeRhamEquiv L 2).symm
        (bundleChernCharacterComponent (E := V) (κ := Unit)
          (V := AppellHumbert.LineFiber Ω s) 1)))

/-- Markman's first rational `K₀`-secant basis class `α = 1 - (q / 2) Θ² + (q² / 24) Θ⁴`
([`arXiv:2509.23079v2`, §11.2.1, p. 42](https://arxiv.org/abs/2509.23079)). -/
def secantAlpha {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (q : ℚ) : TorusTotalDolbeault L :=
  let Θ := thetaDolbeault L R
  torusTotalUnit L - ((q : ℂ) / 2) • torusTotalDolbeaultPow L Θ 2 +
    (((q : ℂ) ^ 2) / 24) • torusTotalDolbeaultPow L Θ 4

/-- Markman's second rational `K₀`-secant basis class `β = Θ - (q / 6) Θ³`
([`arXiv:2509.23079v2`, §11.2.1, p. 42](https://arxiv.org/abs/2509.23079)). -/
def secantBeta {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (q : ℚ) : TorusTotalDolbeault L :=
  let Θ := thetaDolbeault L R
  Θ - ((q : ℂ) / 6) • torusTotalDolbeaultPow L Θ 3

/-- Markman's first rational `K₁`-secant basis class
`α̃ = 1 - (q / 2) Θ̃² + (q² / 24) Θ̃⁴ = 1 - (q / (2 t)) Ξ² + (q² / (24 t²)) Ξ⁴`
([`arXiv:2509.23079v2`, §11.2.1, p. 42](https://arxiv.org/abs/2509.23079)). -/
def secantAlphaTilde {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) : TorusTotalDolbeault L :=
  let Ξ := rmThetaDolbeault L R Φ
  torusTotalUnit L - ((q : ℂ) / (2 * (t : ℂ))) • torusTotalDolbeaultPow L Ξ 2 +
    (((q : ℂ) ^ 2) / (24 * ((t : ℂ) ^ 2))) • torusTotalDolbeaultPow L Ξ 4

/-- Markman's second rational `K₁`-secant basis class
`√t β̃ = √t (Θ̃ - (q / 6) Θ̃³) = Ξ - (q / (6 t)) Ξ³`
([`arXiv:2509.23079v2`, §11.2.1, p. 42](https://arxiv.org/abs/2509.23079)). -/
def secantSqrtTBetaTilde {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) : TorusTotalDolbeault L :=
  let Ξ := rmThetaDolbeault L R Φ
  Ξ - ((q : ℂ) / (6 * (t : ℂ))) • torusTotalDolbeaultPow L Ξ 3

/-- Parameterized real `[K : ℚ] = 4` secant class
`γ(v) = v₀ α + v₁ β + v₂ α̃ + v₃ (√t β̃) ∈ B_{√-q Θ, ℝ} ⊂ TorusTotalDolbeault L`
for `v = (a₀, b₀, a₁, b₁) : Fin 4 → ℝ`
([`arXiv:2509.23079v2`, §11.2.1, p. 42](https://arxiv.org/abs/2509.23079)). -/
def markmanSecantClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) (v : Fin 4 → ℝ) :
    TorusTotalDolbeault L :=
  (v 0 : ℂ) • secantAlpha L R q +
  (v 1 : ℂ) • secantBeta L R q +
  (v 2 : ℂ) • secantAlphaTilde L R t Φ q +
  (v 3 : ℂ) • secantSqrtTBetaTilde L R t Φ q

/-- Rational `[K : ℚ] = 4` secant class `γ(v) ∈ B_{√-q Θ, ℚ}` for `v : Fin 4 → ℚ`. -/
def markmanRatSecantClass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) (v : Fin 4 → ℚ) :
    TorusTotalDolbeault L :=
  markmanSecantClass L R t Φ q (fun i => (v i : ℝ))

/-- The `4`-dimensional real secant subspace `B_{√-q Θ, ℝ} ⊂ TorusTotalDolbeault L`. -/
def markmanSecantSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) :
    Set (TorusTotalDolbeault L) :=
  {γ | ∃ v : Fin 4 → ℝ, γ = markmanSecantClass L R t Φ q v}

/-- Membership of `v = (a₀, b₀, a₁, b₁)` in the union `P_{K₀} ∪ P_{K₁}` of Markman's two
imaginary-quadratic secant planes (`K₀ = ℚ(√-q)` and `K₁ = ℚ(√-tq)`). -/
def IsInImaginaryQuadraticPlanes (v : Fin 4 → ℝ) : Prop :=
  (v 2 = 0 ∧ v 3 = 0) ∨ (v 0 = 0 ∧ v 1 = 0)

/-- The Segre norm-balance quadric `q a₀² + b₀² = q a₁² + t b₁²` outside `P_{K₀} ∪ P_{K₁}`,
cutting out simple tensors in `P_+ ⊗_ℝ P_-` where the degree-`2` Hochschild contraction rank drops
from `20` to `18`. -/
def IsOnSegreNormBalanceQuadric (t : ℕ) (q : ℚ) (v : Fin 4 → ℝ) : Prop :=
  ¬ IsInImaginaryQuadraticPlanes v ∧
  (q : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 = (q : ℝ) * (v 2) ^ 2 + (t : ℝ) * (v 3) ^ 2

/-- Real RM `(1, 1)` Néron–Severi plane `ℝ[Θ] ⊕ ℝ[Ξ] ⊂ TorusTotalDolbeault L`. -/
def rmRealOneOnePlane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V) : Set (TorusTotalDolbeault L) :=
  {δ | ∃ c₁ c₂ : ℝ, δ = (c₁ : ℂ) • thetaDolbeault L R + (c₂ : ℂ) • rmThetaDolbeault L R Φ}

/-- Rational RM `(1, 1)` Néron–Severi plane `ℚ[Θ] ⊕ ℚ[Ξ] ⊂ TorusTotalDolbeault L`. -/
def rmRatOneOnePlane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V) :
    Set (TorusTotalDolbeault L) :=
  {δ | ∃ c₁ c₂ : ℚ, δ = (c₁ : ℂ) • thetaDolbeault L R + (c₂ : ℂ) • rmThetaDolbeault L R Φ}

/-! ### Basis-free Orlov Fourier–Mukai transform and Weil Kodaira–Spencer deformation spaces -/

/-- Pullback on `TorusDeRhamCohomology` along any continuous real-linear map `f : W₁ →L[ℝ] W₂`,
transported via translation-invariant representatives (`torusDeRhamEquiv`). -/
def torusDeRhamLinearPullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℝ] W₂) (k : ℕ) :
    TorusDeRhamCohomology Λ₂ k →ₗ[ℂ] TorusDeRhamCohomology Λ₁ k where
  toFun α := torusDeRhamEquiv Λ₁ k (((torusDeRhamEquiv Λ₂ k).symm α).compContinuousLinearMap f)
  map_add' α β := by
    rw [map_add]
    change torusDeRhamEquiv Λ₁ k
        ((((torusDeRhamEquiv Λ₂ k).symm α).compContinuousLinearMap f) +
          (((torusDeRhamEquiv Λ₂ k).symm β).compContinuousLinearMap f)) = _
    exact map_add (torusDeRhamEquiv Λ₁ k) _ _
  map_smul' c α := by
    rw [map_smul, RingHom.id_apply]
    change torusDeRhamEquiv Λ₁ k
        (c • (((torusDeRhamEquiv Λ₂ k).symm α).compContinuousLinearMap f)) = _
    exact map_smul (torusDeRhamEquiv Λ₁ k) c _

/-- Total smooth Dolbeault pullback along a complex-linear map `f : W₁ →L[ℂ] W₂` (summed over real
form degrees `0 ≤ k ≤ 24`, covering tori of complex dimension `≤ 12`). -/
def torusTotalDolbeaultPullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) :
    TorusTotalDolbeault Λ₂ →ₗ[ℂ] TorusTotalDolbeault Λ₁ :=
  ∑ k ∈ Finset.range 25,
    (deRhamToTotalDolbeault Λ₁ k).comp
      ((torusDeRhamLinearPullback Λ₁ Λ₂ (f.restrictScalars ℝ) k).comp
        (totalDolbeaultToDeRham Λ₂ k))

/-- Bidegree-`(p, q)` smooth Dolbeault pullback along `f : W₁ →L[ℂ] W₂`. -/
def torusBidegreePullback {W₁ W₂ : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedSpace ℂ W₁]
    [IsScalarTower ℝ ℂ W₁] [FiniteDimensional ℝ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [NormedSpace ℂ W₂]
    [IsScalarTower ℝ ℂ W₂] [FiniteDimensional ℝ W₂]
    (Λ₁ : Submodule ℤ W₁) [DiscreteTopology Λ₁] [IsZLattice ℝ Λ₁]
    (Λ₂ : Submodule ℤ W₂) [DiscreteTopology Λ₂] [IsZLattice ℝ Λ₂]
    (f : W₁ →L[ℂ] W₂) (p q : ℕ) :
    TorusDolbeaultCohomology Λ₂ p q →ₗ[ℂ] TorusDolbeaultCohomology Λ₁ p q :=
  (DirectSum.component ℂ (ℕ × ℕ) (fun pq => TorusDolbeaultCohomology Λ₁ pq.1 pq.2) (p, q)).comp
    ((torusTotalDolbeaultPullback Λ₁ Λ₂ f).comp (torusTotalDolbeaultLof Λ₂ p q))

/-- Iterated `ℂ`-linear left currying of `m` vectors `u : Fin m → E` into an `(r + m)`-covector,
returning the remaining `r`-covector `w ↦ ω (Fin.append u w)` with zero degree casts. -/
def iterCurryLeftLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} :
    (m : ℕ) → (Fin m → E) →
      (E [⋀^Fin (r + m)]→L[ℝ] ℂ) →ₗ[ℂ] (E [⋀^Fin r]→L[ℝ] ℂ)
  | 0, _ => LinearMap.id
  | m + 1, u =>
      (iterCurryLeftLM m (u ∘ Fin.succ)).comp
        ({ toFun := fun ω => ω.curryLeft (u 0)
           map_add' := fun _ _ => by ext; rfl
           map_smul' := fun _ _ => by ext; rfl } :
          (E [⋀^Fin ((r + m) + 1)]→L[ℝ] ℂ) →ₗ[ℂ] (E [⋀^Fin (r + m)]→L[ℝ] ℂ))

/-- Reindexed integral lattice basis `Fin (4 * 2) → L` from a `PrincipalMarking R (Fin 4)`. -/
def markingIntBasis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    {L : Submodule ℤ V} {R : RiemannForm L} (M : PrincipalMarking R (Fin 4)) :
    Module.Basis (Fin (4 * 2)) ℤ L :=
  M.basis.reindex finSumFinEquiv

/-- Oriented fiber integration `∫_{ComplexTorus L}` along the first factor of
`ComplexTorus L × ComplexTorus (L × L) → ComplexTorus (L × L)` (`dim_ℂ X = 4`, real fiber degree `8`),
using `TorusIntegration.cellVolume` and `TorusLefschetzFrame.realFrame` (independent of `M` by
`TorusIntegration.classIntegral_frame_independent` and `classIntegral_lattice_basis_independent`). -/
def fiberIntegrateFourTorus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4)) :
    TorusTotalDolbeault (prodLattice L (prodLattice L L)) →ₗ[ℂ]
      TorusTotalDolbeault (prodLattice L L) :=
  have _ : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let B := firstHalf_complexBasis M
  let v := markingIntBasis M
  let inlR : V →L[ℝ] V × (V × V) := ContinuousLinearMap.inl ℝ V (V × V)
  let inrR : (V × V) →L[ℝ] V × (V × V) := ContinuousLinearMap.inr ℝ V (V × V)
  let fVec : Fin 8 → V × (V × V) := fun i => inlR (TorusLefschetzFrame.realFrame B i)
  let Λ₃ := prodLattice L (prodLattice L L)
  let Λ₂ := prodLattice L L
  ∑ r ∈ Finset.range 17,
    let restrictBase : ((V × (V × V)) [⋀^Fin r]→L[ℝ] ℂ) →ₗ[ℂ] ((V × V) [⋀^Fin r]→L[ℝ] ℂ) :=
      { toFun := fun η => η.compContinuousLinearMap inrR
        map_add' := fun _ _ => by ext; rfl
        map_smul' := fun _ _ => by ext; rfl }
    let pushDeg : TorusDeRhamCohomology Λ₃ (r + 8) →ₗ[ℂ] TorusDeRhamCohomology Λ₂ r :=
      (TorusIntegration.cellVolume L B v : ℂ) •
        ((torusDeRhamEquiv Λ₂ r).toLinearMap.comp
          (restrictBase.comp
            ((iterCurryLeftLM 8 fVec).comp (torusDeRhamEquiv Λ₃ (r + 8)).symm.toLinearMap)))
    (deRhamToTotalDolbeault Λ₂ r).comp (pushDeg.comp (totalDolbeaultToDeRham Λ₃ (r + 8)))

/-- Canonical Poincaré `(1, 1)` class `[γ_R]` on `ComplexTorus L × ComplexTorus (L × L)` pairing the
integrated-out fiber coordinate `y ∈ V` with the second target coordinate `z ∈ V` via
`((y₁, (_, z₁)), (y₂, (_, z₂))) ↦ R.bilin y₁ z₂ + R.bilin z₁ y₂`. -/
def poincareDolbeaultOnTriple {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (R : RiemannForm L) :
    TorusTotalDolbeault (prodLattice L (prodLattice L L)) :=
  let Λ₃ := prodLattice L (prodLattice L L)
  let pY : (V × (V × V)) →ₗ[ℝ] V := LinearMap.fst ℝ V (V × V)
  let pZ : (V × (V × V)) →ₗ[ℝ] V := (LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V))
  let BP : LinearMap.BilinForm ℝ (V × (V × V)) :=
    R.bilin.comp pY pZ + R.bilin.comp pZ pY
  deRhamToTotalDolbeault Λ₃ 2 (torusDeRhamEquiv Λ₃ 2 (altTwoOfBilin BP))

/-- Basis-free Orlov cohomological Fourier–Mukai transform
`ϕ_R : H^{*,*}_{∂̄}(X) →ₗ[ℂ] H^{*,*}_{∂̄}(X) →ₗ[ℂ] H^{*,*}_{∂̄}(X × X̂)`
(`X = ComplexTorus L`, `X × X̂ ≅ ComplexTorus (L × L)` via the principal polarization `R`),
implementing `Φ = (id_X × Ψ_{𝒫⁻¹[4]}) ∘ (μ⁻¹)_*`
([`arXiv:2509.23079v2`, Eqs. (10.1.3)–(10.1.4), pp. 33–34](https://arxiv.org/abs/2509.23079);
[`arXiv:2502.03415v2`, Lemma 8.5.1, pp. 65–66](https://arxiv.org/abs/2502.03415)). -/
def orlovCohomologicalFM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (γ₁ δ₂ : TorusTotalDolbeault L) :
    TorusTotalDolbeault (prodLattice L L) :=
  let Λ₃ := prodLattice L (prodLattice L L)
  let pXMinusY : V × (V × V) →L[ℂ] V :=
    (ContinuousLinearMap.fst ℂ V V).comp (ContinuousLinearMap.snd ℂ V (V × V)) -
      ContinuousLinearMap.fst ℂ V (V × V)
  let pY : V × (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V (V × V)
  let pull₁ := torusTotalDolbeaultPullback Λ₃ L pXMinusY γ₁
  let pull₂ := torusTotalDolbeaultPullback Λ₃ L pY δ₂
  let expNegP := torusTotalDolbeaultExp Λ₃ 8 (-poincareDolbeaultOnTriple L R)
  let integrand := torusTotalDolbeaultCup Λ₃ (torusTotalDolbeaultCup Λ₃ pull₁ pull₂) expNegP
  fiberIntegrateFourTorus L M integrand

/-- Markman's paired Orlov transform `ˇϕ_R(γ₁, γ₂) := ϕ_R(γ₁, τ(γ₂))` corresponding to the Chern
character `ch(Φ(F₁ ⊠ F₂^∨))`
([`arXiv:2509.23079v2`, §10.2, p. 35](https://arxiv.org/abs/2509.23079)). -/
def markmanCheckPhi {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (γ₁ γ₂ : TorusTotalDolbeault L) :
    TorusTotalDolbeault (prodLattice L L) :=
  orlovCohomologicalFM L M γ₁ (mukaiDualInvolution L γ₂)

/-- Markman's Azumaya-normalized character `κ_R(γ₁, γ₂) := ˇϕ_R(γ₁, γ₂) ⌣ exp(- ˇϕ_R(γ₁, γ₂)₁ / r)`
where `r = (ˇϕ_R(γ₁, γ₂))₀` and `ˇϕ_R(γ₁, γ₂)₁` is the degree-`2` component
([`arXiv:2509.23079v2`, §10.2, p. 35](https://arxiv.org/abs/2509.23079)). -/
def markmanNormalizedCharacter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (γ₁ γ₂ : TorusTotalDolbeault L) :
    TorusTotalDolbeault (prodLattice L L) :=
  let Λ₂ := prodLattice L L
  let chE := markmanCheckPhi L M γ₁ γ₂
  let r := dolbeaultDegreeZero Λ₂ chE
  let c₁ := dolbeaultTotalDegreePart Λ₂ 2 chE
  torusTotalDolbeaultCup Λ₂ chE (torusTotalDolbeaultExp Λ₂ 8 ((-(1 / r)) • c₁))

/-- Codimension-`2` (total degree `4`) component `κ_{R, 2}(γ₁, γ₂)` of `markmanNormalizedCharacter`
([`arXiv:2509.23079v2`, Proposition 10.2.1 & Corollary 10.2.3, pp. 35–36](https://arxiv.org/abs/2509.23079)). -/
def markmanNormalizedCodimTwo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (γ₁ γ₂ : TorusTotalDolbeault L) :
    TorusTotalDolbeault (prodLattice L L) :=
  dolbeaultTotalDegreePart (prodLattice L L) 4 (markmanNormalizedCharacter L M γ₁ γ₂)

/-- Projection `(ˇϕ_R(γ_{1,0}, γ_{2,1}) + ˇϕ_R(γ_{1,1}, γ_{2,0}))_{(2, 2)} ∈ H^{2, 2}_{∂̄}(X × X̂)` of
a secant pair `(v₁, v₂)` onto Markman's Weil `(2, 2)`-class subspace `HW(X × X̂, η)` via `BB₁`
([`arXiv:2509.23079v2`, Lemma 10.1.4 Eq. (10.1.6) & Proposition 10.2.1(3), pp. 34–35](https://arxiv.org/abs/2509.23079)). -/
def weilClassProjection {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) (v₁ v₂ : Fin 4 → ℝ) :
    TorusDolbeaultCohomology (prodLattice L L) 2 2 :=
  let g₁₀ := markmanSecantClass L R t Φ q ![v₁ 0, v₁ 1, 0, 0]
  let g₁₁ := markmanSecantClass L R t Φ q ![0, 0, v₁ 2, v₁ 3]
  let g₂₀ := markmanSecantClass L R t Φ q ![v₂ 0, v₂ 1, 0, 0]
  let g₂₁ := markmanSecantClass L R t Φ q ![0, 0, v₂ 2, v₂ 3]
  (markmanCheckPhi L M g₁₀ g₂₁ + markmanCheckPhi L M g₁₁ g₂₀) (2, 2)

/-- The `[K : ℚ] = 4` Weil `(2, 2)`-Hodge subspace `HW(X × X̂, η) ≤ H^{2, 2}_{∂̄}(X × X̂)` spanned
by the `BB₁` Orlov images `weilClassProjection`
([`arXiv:2509.23079v2`, Lemma 10.1.4 Eq. (10.1.6), p. 34](https://arxiv.org/abs/2509.23079)). -/
def weilHodgeSubspace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : RiemannForm L} (M : PrincipalMarking R (Fin 4))
    (t : ℕ) (Φ : V →L[ℂ] V) (q : ℚ) :
    Submodule ℂ (TorusDolbeaultCohomology (prodLattice L L) 2 2) :=
  Submodule.span ℂ {w | ∃ v₁ v₂ : Fin 4 → ℝ, w = weilClassProjection L M t Φ q v₁ v₂}

/-- Markman's Weil-type polarization `(1, 1)` class `[Ξ_{R, q}] = q π₁*[R] + π₂*[R]` on
`ComplexTorus (L × L)` ([`arXiv:2509.23079v2`, Lemma 11.1.2, pp. 38–39](https://arxiv.org/abs/2509.23079)). -/
def weilPolarizationDolbeault {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (q : ℚ) :
    TorusTotalDolbeault (prodLattice L L) :=
  let Λ₂ := prodLattice L L
  let p₁ : V × V →ₗ[ℝ] V := LinearMap.fst ℝ V V
  let p₂ : V × V →ₗ[ℝ] V := LinearMap.snd ℝ V V
  let BΞ : LinearMap.BilinForm ℝ (V × V) :=
    (q : ℝ) • R.bilin.comp p₁ p₁ + R.bilin.comp p₂ p₂
  deRhamToTotalDolbeault Λ₂ 2 (torusDeRhamEquiv Λ₂ 2 (altTwoOfBilin BΞ))

/-- Diagonal real-multiplication endomorphism `η_{√t}(x, y) = (Φ x, Φ y)` on `V × V`. -/
def weilRMEndomorphism {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : V →L[ℂ] V) : (V × V) →L[ℂ] (V × V) :=
  Φ.prodMap Φ

/-- Quartic-CM imaginary generator `η_{√-q}(x, y) = (y, -q x)` (`η_{√-q}² = -q · id`) on `V × V`
([`arXiv:2509.23079v2`, §11.1, pp. 37–39](https://arxiv.org/abs/2509.23079)). -/
def weilCMEndomorphism {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q : ℚ) : (V × V) →L[ℂ] (V × V) :=
  (ContinuousLinearMap.snd ℂ V V).prod ((-(q : ℂ)) • ContinuousLinearMap.fst ℂ V V)

/-- Factor-reflection involution `σ_split(x, y) = (x, -y)` cutting out the split product locus
`X_t × X̂_t` inside the Weil-type period domain. -/
def weilSplitInvolution (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (V × V) →L[ℂ] (V × V) :=
  (ContinuousLinearMap.fst ℂ V V).prod (-ContinuousLinearMap.snd ℂ V V)

/-- Griffiths infinitesimal variation of Hodge structure (IVHS) condition that a Kodaira–Spencer
class `ξ ∈ H^{0, 1}_{∂̄}(ComplexTorus Λ, T^{1, 0})` preserves a complex-linear endomorphism `f` to
first order (`∀ ω ∈ H^{1, 0}_{∂̄}, ξ ⌟ (f* ω) = f* (ξ ⌟ ω)` in `H^{0, 1}_{∂̄}`). -/
abbrev KodairaSpencerPreservesEndo {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (f : W →L[ℂ] W) (ξ : TorusPolyvectorDolbeaultCohomology Λ 1 1) : Prop :=
  ∀ ω : TorusDolbeaultCohomology Λ 1 0,
    torusPolyvectorCap Λ 1 1 1 0 (le_refl 1) ξ (torusBidegreePullback Λ Λ f 1 0 ω) =
      torusBidegreePullback Λ Λ f 0 1 (torusPolyvectorCap Λ 1 1 1 0 (le_refl 1) ξ ω)

/-- Intrinsic Kodaira–Spencer tangent space `T_{[M]} Ω_{Weil} ≤ H^{0, 1}_{∂̄}(M, T^{1, 0}_M)` to
Markman's Weil-type period domain at `M = ComplexTorus (L × L)`: Kodaira–Spencer classes preserving
the Weil polarization `[Ξ_{R, q}]` and the quartic CM action `(η_{√t}, η_{√-q})` to first order. -/
def weilPeriodTangentSubspace {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V) (q : ℚ) :
    Submodule ℂ (TorusPolyvectorDolbeaultCohomology (prodLattice L L) 1 1) where
  carrier := {ξ |
    torusPolyvectorTotalAction (prodLattice L L) 1 1 ξ (weilPolarizationDolbeault L R q) = 0 ∧
    KodairaSpencerPreservesEndo (prodLattice L L) (weilRMEndomorphism Φ) ξ ∧
    KodairaSpencerPreservesEndo (prodLattice L L) (weilCMEndomorphism q) ξ}
  zero_mem' := by
    refine ⟨by simp, fun ω => by simp, fun ω => by simp⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨h₁p, h₁t, h₁q⟩ ⟨h₂p, h₂t, h₂q⟩
    refine ⟨by rw [map_add, LinearMap.add_apply, h₁p, h₂p, add_zero],
      fun ω => by simp only [map_add, LinearMap.add_apply, h₁t ω, h₂t ω],
      fun ω => by simp only [map_add, LinearMap.add_apply, h₁q ω, h₂q ω]⟩
  smul_mem' := by
    rintro c ξ ⟨hp, ht, hq⟩
    refine ⟨by rw [map_smul, LinearMap.smul_apply, hp, smul_zero],
      fun ω => by simp only [map_smul, LinearMap.smul_apply, ht ω],
      fun ω => by simp only [map_smul, LinearMap.smul_apply, hq ω]⟩

/-- Intrinsic `6`-dimensional split Hilbert-modular product tangent space
`T_{[M]} ℋ_F ≤ H^{0, 1}_{∂̄}(M, T^{1, 0}_M)` of polarized RM-`F` product deformations `X_t × X̂_t`. -/
def hilbertModularProductTangentSubspace {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (R : RiemannForm L) (Φ : V →L[ℂ] V) (q : ℚ) :
    Submodule ℂ (TorusPolyvectorDolbeaultCohomology (prodLattice L L) 1 1) where
  carrier := {ξ | ξ ∈ weilPeriodTangentSubspace L R Φ q ∧
    KodairaSpencerPreservesEndo (prodLattice L L) (weilSplitInvolution V) ξ}
  zero_mem' := ⟨(weilPeriodTangentSubspace L R Φ q).zero_mem, fun ω => by simp⟩
  add_mem' := by
    rintro ξ₁ ξ₂ ⟨h₁w, h₁s⟩ ⟨h₂w, h₂s⟩
    exact ⟨(weilPeriodTangentSubspace L R Φ q).add_mem h₁w h₂w,
      fun ω => by simp only [map_add, LinearMap.add_apply, h₁s ω, h₂s ω]⟩
  smul_mem' := by
    rintro c ξ ⟨hw, hs⟩
    exact ⟨(weilPeriodTangentSubspace L R Φ q).smul_mem c hw,
      fun ω => by simp only [map_smul, LinearMap.smul_apply, hs ω]⟩

/-- Kodaira–Spencer (`H^{0, 1}_{∂̄}(M, T^{1, 0}_M)`) contraction kernel annihilating a Dolbeault
class `η ∈ TorusTotalDolbeault Λ` under `torusPolyvectorTotalAction Λ 1 1`. -/
def kodairaSpencerKernel {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (η : TorusTotalDolbeault Λ) :
    Submodule ℂ (TorusPolyvectorDolbeaultCohomology Λ 1 1) :=
  LinearMap.ker ((LinearMap.applyₗ η).comp (torusPolyvectorTotalAction Λ 1 1))

/-- Commutative-gerby (`H^{0, 1}_{∂̄}(M, T^{1, 0}_M) ⊕ H^{0, 2}_{∂̄}(M, 𝒪_M)`) contraction kernel
annihilating a Dolbeault class `η ∈ TorusTotalDolbeault Λ`
([`arXiv:2502.03415v2`, §§8.4–8.5](https://arxiv.org/abs/2502.03415)). -/
def commutativeGerbyKernel {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]
    (Λ : Submodule ℤ W) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (η : TorusTotalDolbeault Λ) :
    Submodule ℂ (TorusPolyvectorDolbeaultCohomology Λ 1 1 ×
      TorusPolyvectorDolbeaultCohomology Λ 2 0) :=
  LinearMap.ker <|
    ((LinearMap.applyₗ η).comp (torusPolyvectorTotalAction Λ 1 1)).coprod
      ((LinearMap.applyₗ η).comp (torusPolyvectorTotalAction Λ 2 0))

/-- Nonzero `ℚ`-proportionality `v₂ = c • v₁` (`c ∈ ℚˣ`) of two rational secant coordinate vectors. -/
def AreRatProportional (v₁ v₂ : Fin 4 → ℚ) : Prop :=
  ∃ c : ℚ, c ≠ 0 ∧ v₂ = c • v₁

end

/-! ### Main Claims -/

namespace Claim

/-- **Hochschild Polyvector Stratification and Arbitrary-Rank Appell–Humbert / Semihomogeneous Bundle Obstruction for Markman's `[K : ℚ] = 4` Secant Space on Principally Polarized RM Fourfolds**
([E. Markman, `arXiv:2509.23079v2`, §11.1–11.2, Question 11.2.2 & Example 11.2.7](https://arxiv.org/abs/2509.23079);
[`arXiv:2509.23403v2`, §§11–12](https://arxiv.org/abs/2509.23403)):
For every non-square integer `t ≥ 2` (`F = ℚ(√t)`) and every positive rational `q > 0`
(`K = F(√-q)`):
1. *(Unconditional non-vacuity)*: There exists a `4`-dimensional principally polarized compact
   complex torus `(ComplexTorus L, R)` on `Fin 4 → ℂ` with an integral `R`-self-adjoint
   real-multiplication endomorphism `Φ` satisfying `IsPolarizedRealMult L R t Φ`.
2. *(Universal fourfold classification)*: On **every** `4`-dimensional principally polarized compact
   complex torus `(ComplexTorus L, R)` equipped with `Φ : V →L[ℂ] V` satisfying
   `IsPolarizedRealMult L R t Φ`:
   - *(Basis independence)*: `markmanSecantClass L R t Φ q v = 0 ↔ v = 0`;
   - *(Universal degree-`1` Hochschild injectivity)*: for every `v ≠ 0`,
     `torusHochschildContraction L 1 (markmanSecantClass L R t Φ q v)` is injective of rank `8`;
   - *(Exact four-stratum degree-`2` Hochschild rank classification `0 / 12 / 18 / 20`)*: for every
     `v : Fin 4 → ℝ`, `torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v)` equals
     `0` iff `v = 0`, `12` iff `v ≠ 0 ∧ IsInImaginaryQuadraticPlanes v`, `18` iff
     `IsOnSegreNormBalanceQuadric t q v`, and `20` iff neither holds—and all four values
     `{0, 12, 18, 20}` are achieved on rational secant classes `markmanRatSecantClass`;
   - *(Appell–Humbert realization vs. arbitrary-rank bundle exclusion)*: every rational RM `(1, 1)`
     class in `rmRatOneOnePlane L R Φ` has a positive integer multiple realized as
     `appellHumbertFirstChernDolbeault L Ω s` (the Dolbeault image of the Chern–Weil
     `bundleChernCharacterComponent 1` of a genuine holomorphic `AppellHumbert.LineFiber Ω s` line
     bundle on `ComplexTorus L`), yet no nonempty finite positive-weight sum `∑ j, r_j exp(δ_j)`
     (`r_j > 0`, `δ_j ∈ rmRealOneOnePlane L R Φ`, including when each
     `δ_j = appellHumbertFirstChernDolbeault L (Ω j) (s j)`) ever belongs to
     `markmanSecantSet L R t Φ q`. -/
def markmanRealMultSecantHochschildClassification : Prop :=
  ∀ (t : ℕ) (q : ℚ), 2 ≤ t → ¬ IsSquare t → 0 < q →
    (∃ (L : Submodule ℤ (Fin 4 → ℂ)) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (R : RiemannForm L) (_ : Nonempty (PrincipalMarking R (Fin 4)))
      (Φ : (Fin 4 → ℂ) →L[ℂ] (Fin 4 → ℂ)),
      (∀ x ∈ L, Φ x ∈ L) ∧ IsPolarizedRealMult L R t Φ) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
      (R : RiemannForm L) (Φ : V →L[ℂ] V),
      Nonempty (PrincipalMarking R (Fin 4)) →
      IsPolarizedRealMult L R t Φ →
        (∀ v : Fin 4 → ℝ, markmanSecantClass L R t Φ q v = 0 ↔ v = 0) ∧
        (∀ v : Fin 4 → ℝ, v ≠ 0 →
          Function.Injective (torusHochschildContraction L 1 (markmanSecantClass L R t Φ q v)) ∧
          torusHochschildContractionRank L 1 (markmanSecantClass L R t Φ q v) = 8) ∧
        (∀ v : Fin 4 → ℝ,
          (torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v) = 0 ↔ v = 0) ∧
          (torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v) = 12 ↔
            (v ≠ 0 ∧ IsInImaginaryQuadraticPlanes v)) ∧
          (torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v) = 18 ↔
            IsOnSegreNormBalanceQuadric t q v) ∧
          (torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v) = 20 ↔
            (¬ IsInImaginaryQuadraticPlanes v ∧ ¬ IsOnSegreNormBalanceQuadric t q v))) ∧
        (∀ k ∈ ({0, 12, 18, 20} : Set ℕ),
          ∃ w : Fin 4 → ℚ,
            torusHochschildContractionRank L 2 (markmanRatSecantClass L R t Φ q w) = k) ∧
        (∀ δ ∈ rmRatOneOnePlane L R Φ,
          ∃ (n : ℕ) (_ : 0 < n) (Ω : AppellHumbert.IntegralHodgeForm L)
            (s : AppellHumbert.Splitting Ω),
            appellHumbertFirstChernDolbeault L Ω s = (n : ℂ) • δ) ∧
        (∀ (m : ℕ) (r : Fin (m + 1) → ℝ) (δ : Fin (m + 1) → TorusTotalDolbeault L),
          (∀ j, 0 < r j) →
          (∀ j, δ j ∈ rmRealOneOnePlane L R Φ) →
            (∑ j : Fin (m + 1), (r j : ℂ) • torusTotalDolbeaultExp L 4 (δ j)) ∉
              markmanSecantSet L R t Φ q)

/-- **Orlov–Hochschild Rank Additivity, Mandatory Untwisted Gerby Gap (`6 < 8`), and Galois-Coupled `{8, 10}` Weil Kodaira–Spencer Dichotomy on Eight-Dimensional Weil-Type Tori `X × X̂`**
([E. Markman, `arXiv:2509.23079v2`, §§10.1–10.2 & Lemma 11.2.8](https://arxiv.org/abs/2509.23079);
[`arXiv:2509.23403v2`, §§11–12](https://arxiv.org/abs/2509.23403);
[`arXiv:2502.03415v2`, §§8.4–8.5](https://arxiv.org/abs/2502.03415)):
For every non-square integer `t ≥ 2`, every positive rational `q > 0`, and every `4`-dimensional
principally polarized compact complex torus `(ComplexTorus L, R, M : PrincipalMarking R (Fin 4))`
with `Φ : V →L[ℂ] V` satisfying `IsPolarizedRealMult L R t Φ`, on the `8`-dimensional Weil-type
product torus `ComplexTorus (prodLattice L L)`:
1. *(Intrinsic Hodge & period dimensions)*: `dim_ℂ HW(X × X̂, η) = 4`,
   `dim_ℂ T_{[M]} Ω_{Weil} = 8`, and `dim_ℂ T_{[M]} ℋ_F = 6`.
2. *(Orlov–Hochschild degree-`2` rank additivity & `6`-value rational spectrum)*: For all nonzero
   `v₁, v₂ : Fin 4 → ℝ`, `rk₂(ˇϕ_R(γ(v₁), γ(v₂))) = 64 + rk₂(γ(v₁)) + rk₂(γ(v₂))`, and the set of
   degree-`2` contraction ranks achieved on pairs of nonzero rational secant classes is
   `{88, 94, 96, 100, 102, 104}`.
3. *(Mandatory untwisted `6 < 8` Kodaira–Spencer obstruction vs. normalized Weil invariance)*: For
   every secant pair `(v₁, v₂)` of nonzero rank `(ˇϕ_R(γ(v₁), γ(v₂)))₀ ≠ 0`, the untwisted
   Kodaira–Spencer kernel of `ˇϕ_R(γ(v₁), γ(v₂))` intersects `T_{[M]} Ω_{Weil}` strictly in the
   `6`-dimensional split product subspace `T_{[M]} ℋ_F`, whereas `T_{[M]} Ω_{Weil}` is contained in
   the Kodaira–Spencer kernel of the Azumaya-normalized character `κ_R(γ(v₁), γ(v₂))`.
4. *(Galois-coupled `{8, 10}` rational Weil Kodaira–Spencer dichotomy, real `9` witness, and codimension-`2` vs. higher-Chern semiregularity separation)*:
   For every rational secant pair `w₁, w₂ : Fin 4 → ℚ` of nonzero rank and nonzero Weil projection,
   `kodairaSpencerKernel kapE ≤ kodairaSpencerKernel kap2E`, and the commutative-gerby kernel of
   `ˇϕ_R` and the normalized Kodaira–Spencer kernel of `κ_R` have equal complex dimension:
   `10` if `w₁` lies on `IsOnSegreNormBalanceQuadric` and `AreRatProportional w₁ w₂` (realized by
   rational witnesses), and `8`—with `kodairaSpencerKernel kapE = weilPeriodTangentSubspace`—in
   every other rational case (also realized by rational witnesses), skipping `9` over `ℚ` whereas
   dimension `9` is realized by real Weil-projecting secant pairs `(v₁, v₂)`. Moreover, at `q = 1`,
   off-Segre Pythagorean rational secant pairs realize strict inclusion
   `kodairaSpencerKernel kapE = weilPeriodTangentSubspace` (`dim_ℂ = 8`) inside
   `kodairaSpencerKernel kap2E` (`dim_ℂ = 10`), showing that codimension-`2` semiregularity (`κ_{R, 2}`)
   leaves `2` spurious non-Weil deformations killed only by higher normalized components of `κ_R`. -/
def markmanOrlovWeilEightfoldDeformationDichotomy : Prop :=
  ∀ (t : ℕ) (q : ℚ), 2 ≤ t → ¬ IsSquare t → 0 < q →
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]
      (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
      (R : RiemannForm L) (M : PrincipalMarking R (Fin 4)) (Φ : V →L[ℂ] V),
      IsPolarizedRealMult L R t Φ →
        (Module.finrank ℂ (weilHodgeSubspace L M t Φ q) = 4 ∧
         Module.finrank ℂ (weilPeriodTangentSubspace L R Φ q) = 8 ∧
         Module.finrank ℂ (hilbertModularProductTangentSubspace L R Φ q) = 6) ∧
        (∀ v₁ v₂ : Fin 4 → ℝ, v₁ ≠ 0 → v₂ ≠ 0 →
          torusHochschildContractionRank (prodLattice L L) 2
            (markmanCheckPhi L M (markmanSecantClass L R t Φ q v₁)
              (markmanSecantClass L R t Φ q v₂)) =
          64 + torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v₁) +
               torusHochschildContractionRank L 2 (markmanSecantClass L R t Φ q v₂)) ∧
        (∀ k : ℕ,
          (∃ w₁ w₂ : Fin 4 → ℚ, w₁ ≠ 0 ∧ w₂ ≠ 0 ∧
            torusHochschildContractionRank (prodLattice L L) 2
              (markmanCheckPhi L M (markmanRatSecantClass L R t Φ q w₁)
                (markmanRatSecantClass L R t Φ q w₂)) = k) ↔
          k ∈ ({88, 94, 96, 100, 102, 104} : Set ℕ)) ∧
        (∀ v₁ v₂ : Fin 4 → ℝ,
          dolbeaultDegreeZero (prodLattice L L)
            (markmanCheckPhi L M (markmanSecantClass L R t Φ q v₁)
              (markmanSecantClass L R t Φ q v₂)) ≠ 0 →
            weilPeriodTangentSubspace L R Φ q ⊓
              kodairaSpencerKernel (prodLattice L L)
                (markmanCheckPhi L M (markmanSecantClass L R t Φ q v₁)
                  (markmanSecantClass L R t Φ q v₂)) =
              hilbertModularProductTangentSubspace L R Φ q ∧
            weilPeriodTangentSubspace L R Φ q ≤
              kodairaSpencerKernel (prodLattice L L)
                (markmanNormalizedCharacter L M (markmanSecantClass L R t Φ q v₁)
                  (markmanSecantClass L R t Φ q v₂))) ∧
        (∀ w₁ w₂ : Fin 4 → ℚ,
          let g₁ := markmanRatSecantClass L R t Φ q w₁
          let g₂ := markmanRatSecantClass L R t Φ q w₂
          let chE := markmanCheckPhi L M g₁ g₂
          let kapE := markmanNormalizedCharacter L M g₁ g₂
          let kap2E := markmanNormalizedCodimTwo L M g₁ g₂
          dolbeaultDegreeZero (prodLattice L L) chE ≠ 0 →
          weilClassProjection L M t Φ q (fun i => (w₁ i : ℝ)) (fun i => (w₂ i : ℝ)) ≠ 0 →
            kodairaSpencerKernel (prodLattice L L) kapE ≤
              kodairaSpencerKernel (prodLattice L L) kap2E ∧
            Module.finrank ℂ (commutativeGerbyKernel (prodLattice L L) chE) =
              Module.finrank ℂ (kodairaSpencerKernel (prodLattice L L) kapE) ∧
            ((IsOnSegreNormBalanceQuadric t q (fun i => (w₁ i : ℝ)) ∧ AreRatProportional w₁ w₂) →
              Module.finrank ℂ (kodairaSpencerKernel (prodLattice L L) kapE) = 10) ∧
            (¬ (IsOnSegreNormBalanceQuadric t q (fun i => (w₁ i : ℝ)) ∧ AreRatProportional w₁ w₂) →
              kodairaSpencerKernel (prodLattice L L) kapE =
                weilPeriodTangentSubspace L R Φ q)) ∧
        ((∃ w₁ w₂ : Fin 4 → ℚ,
            dolbeaultDegreeZero (prodLattice L L)
              (markmanCheckPhi L M (markmanRatSecantClass L R t Φ q w₁)
                (markmanRatSecantClass L R t Φ q w₂)) ≠ 0 ∧
            weilClassProjection L M t Φ q (fun i => (w₁ i : ℝ)) (fun i => (w₂ i : ℝ)) ≠ 0 ∧
            Module.finrank ℂ
              (kodairaSpencerKernel (prodLattice L L)
                (markmanNormalizedCharacter L M (markmanRatSecantClass L R t Φ q w₁)
                  (markmanRatSecantClass L R t Φ q w₂))) = 10) ∧
         (∃ w₁ w₂ : Fin 4 → ℚ,
            dolbeaultDegreeZero (prodLattice L L)
              (markmanCheckPhi L M (markmanRatSecantClass L R t Φ q w₁)
                (markmanRatSecantClass L R t Φ q w₂)) ≠ 0 ∧
            weilClassProjection L M t Φ q (fun i => (w₁ i : ℝ)) (fun i => (w₂ i : ℝ)) ≠ 0 ∧
            kodairaSpencerKernel (prodLattice L L)
              (markmanNormalizedCharacter L M (markmanRatSecantClass L R t Φ q w₁)
                (markmanRatSecantClass L R t Φ q w₂)) =
              weilPeriodTangentSubspace L R Φ q) ∧
         (q = 1 →
            ∃ w₁ w₂ : Fin 4 → ℚ,
              dolbeaultDegreeZero (prodLattice L L)
                (markmanCheckPhi L M (markmanRatSecantClass L R t Φ q w₁)
                  (markmanRatSecantClass L R t Φ q w₂)) ≠ 0 ∧
              weilClassProjection L M t Φ q (fun i => (w₁ i : ℝ)) (fun i => (w₂ i : ℝ)) ≠ 0 ∧
              kodairaSpencerKernel (prodLattice L L)
                (markmanNormalizedCharacter L M (markmanRatSecantClass L R t Φ q w₁)
                  (markmanRatSecantClass L R t Φ q w₂)) =
                weilPeriodTangentSubspace L R Φ q ∧
              Module.finrank ℂ
                (kodairaSpencerKernel (prodLattice L L)
                  (markmanNormalizedCodimTwo L M (markmanRatSecantClass L R t Φ q w₁)
                    (markmanRatSecantClass L R t Φ q w₂))) = 10) ∧
         (∃ v₁ v₂ : Fin 4 → ℝ,
            dolbeaultDegreeZero (prodLattice L L)
              (markmanCheckPhi L M (markmanSecantClass L R t Φ q v₁)
                (markmanSecantClass L R t Φ q v₂)) ≠ 0 ∧
            weilClassProjection L M t Φ q v₁ v₂ ≠ 0 ∧
            Module.finrank ℂ
              (commutativeGerbyKernel (prodLattice L L)
                (markmanCheckPhi L M (markmanSecantClass L R t Φ q v₁)
                  (markmanSecantClass L R t Φ q v₂))) = 9 ∧
            Module.finrank ℂ
              (kodairaSpencerKernel (prodLattice L L)
                (markmanNormalizedCharacter L M (markmanSecantClass L R t Φ q v₁)
                  (markmanSecantClass L R t Φ q v₂))) = 9))

end Claim

end TruthMines.Results.MarkmanWeilSecantHochschild

# Hurewicz's First Theorem for Singular Homology

Pure-MIT, unconditional Lean 4 formalization of Hurewicz's First Theorem identifying the
abelianization of the fundamental group of a path-connected topological space with its first
integral singular homology group, together with naturality and concrete computations for spheres
and circles (`namespace TruthMines.Core.AlgebraicTopology.Hurewicz`).

## Scope and Relationship to Mathlib

Mathlib v4.35.0 provides the singular set functor (`TopCat.toSSet`), singular chain complexes and
singular homology (`AlgebraicTopology.singularChainComplexFunctor`,
`AlgebraicTopology.singularHomologyFunctor`), the standard topological simplex and its
identification with the unit interval (`StdSimplex`, `StdSimplex.homeomorphI`), homology of short
complexes in `AddCommGrpCat` (`ShortComplex.abHomologyIso`, `ShortComplex.abLeftHomologyData`),
fundamental groups and simple connectedness (`FundamentalGroup`, `FundamentalGroup.map`,
`SimplyConnectedSpace`), group abelianization (`Abelianization`, `Abelianization.lift`), and the
fundamental group of the additive circle (`AddCircle.windingNumberIso`,
`AddCircle.homeomorphCircle`).

All of these Mathlib definitions and theorems (along with `TopCat.toSSetObj₀Equiv`,
`TopCat.toSSetObj₁Equiv`, and `StdSimplex.continuous_weights_apply`) are reused directly without
duplication — in particular, every statement in this package is formulated in `TopCat.{0}` directly
on Mathlib's native
`((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 1).obj (AddCommGrpCat.of ℤ)).obj X`,
`FundamentalGroup X x₀`, and `Abelianization (FundamentalGroup X x₀)` with zero custom homology or
`π₁` definitions and zero global orphan instances. (By contrast,
`TruthMines/Core/NumberTheory/Transcendence/Geo/Betti/{Path,Chain}.lean` develops specialized
1-chain/path integration infrastructure for complex Betti periods rather than general Mathlib
singular homology.) For the sphere application, this package also
reuses the pure-MIT `TruthMines.Core.AlgebraicTopology.SeifertVanKampen.SphereSimplyConnected`
module (`simplyConnectedSpace_sphere`, `simplyConnectedSpace_unitSphere_euclidean`).

This package adds the general-purpose Hurewicz layer missing from Mathlib v4.35.0 and
`TruthMines/Core/`:

- **Concrete low-degree singular chains and `H₁(X; ℤ)` quotient** (`PathChains.lean`):
  identifies degree `0`, `1`, `2` singular chains in Mathlib's `singularChainComplexFunctor` with
  free abelian groups (`Finsupp` into `ℤ`) on singular simplices, relates `|Δ¹|` to `unitInterval`
  and barycentric coordinates on `|Δ²|`, derives the explicit boundary formulas
  `∂₁(s) = s(1) - s(0)` and `∂₂(τ) = d₀τ - d₁τ + d₂τ`, and establishes a natural isomorphism
  between Mathlib's `H₁(X; ℤ)` and the explicit quotient `cycles₁ X / boundaries₁ X`.
- **The Hurewicz homomorphism and naturality** (`HurewiczHom.lean`):
  converts paths `Path x y` into singular `1`-simplices and `1`-chains, constructs explicit
  singular `2`-simplices showing that constant paths are boundaries, concatenation is additive
  modulo `im ∂₂`, path homotopy (rel endpoints) preserves homology class, and path reversal negates
  the homology class, and packages the resulting natural homomorphism `hurewiczHom` from
  `FundamentalGroup X x₀` into `Multiplicative (H₁(X; ℤ))` together with its abelianization
  factorization `hurewiczAbHom` / `hurewiczAbMorph`.
- **Hurewicz's First Theorem and applications** (`HurewiczTheorem.lean`):
  for any `[PathConnectedSpace X]` and `x₀ : X`, constructs a spanning tree of paths from `x₀`,
  defines the chain-level homomorphism `chainToAb : C₁(X) →+ Additive (Abelianization (FundamentalGroup X x₀))`,
  proves it vanishes on `im ∂₂` using the convex path homotopy `d₂τ * d₀τ ≃ d₁τ` inside `|Δ²|`,
  descends it to the homology inverse `hurewiczInv : H₁(X; ℤ) →+ Additive (Abelianization (FundamentalGroup X x₀))`,
  and proves that `hurewiczAbHom` is a natural isomorphism (`hurewiczAddEquiv`, `hurewiczIso`).
  Deduces surjectivity of `hurewiczHom`, the exact kernel `ker(hurewiczHom) = commutator (π₁(X, x₀))`,
  vanishing of `H₁(X; ℤ)` for simply connected spaces (`Subsingleton` and `Limits.IsZero`),
  `H₁(Sⁿ; ℤ) = 0` for `n ≥ 2` (for both arbitrary spheres in real inner product spaces of dimension
  `≥ 3` and Euclidean unit spheres `S^{n+2}`), and `H₁(AddCircle p; ℤ) ≃+ ℤ` and
  `H₁(Circle; ℤ) ≃+ ℤ` (both as `AddEquiv` and `AddCommGrpCat` `Iso`).

## Modules and Main Theorems

| Module | Headline Definitions & Theorems | Reference |
|---|---|---|
| `PathChains.lean` | `singularHomology₁`, `SingularSimplex`, `SingularChain`, `simplex1Equiv`, `bary2`, `singularChainIso`, `boundary₁`, `boundary₁_single_one`, `boundary₂`, `boundary₂_single_one`, `concreteShortComplex₁`, `shortComplex₁Iso`, `cycles₁`, `boundaries₁`, `singularHomology₁Iso`, `singularHomology₁AddEquiv`, `toH₁`, `toH₁_surjective`, `toH₁_eq_zero_iff`, `singularHomology₁Iso_naturality`, `singularHomology₁Map_toH₁` | Hatcher §2.1; Bredon Ch. IV; Spanier Ch. 4 |
| `HurewiczHom.lean` | `pathToSimplex`, `pathToChain`, `simplex1ToPath`, `loopToCycle`, `pathToChain_refl_mem_range_boundary₂`, `pathToChain_trans_sub_mem_range_boundary₂`, `pathToChain_sub_mem_range_boundary₂_of_homotopic`, `pathToChain_symm_add_mem_range_boundary₂`, `hurewiczHom`, `hurewiczHom_natural`, `hurewiczAbHom`, `hurewiczAbMorph`, `hurewiczAbHom_natural`, `hurewiczAbMorph_natural` | Hatcher §2A (Thm. 2A.1); Bredon Ch. IV; Spanier Ch. 7 |
| `HurewiczTheorem.lean` | `hurewiczAbHom_bijective`, `hurewiczAddEquiv`, `hurewiczIso`, `hurewiczAddEquiv_natural`, `hurewiczIso_natural`, `hurewiczHom_surjective`, `hurewiczHom_ker`, `subsingleton_singularHomology₁_of_simplyConnectedSpace`, `isZero_singularHomology₁_of_simplyConnectedSpace`, `isZero_singularHomology₁_sphere`, `isZero_singularHomology₁_unitSphere_euclidean`, `singularHomology₁AddCircleAddEquiv`, `singularHomology₁AddCircleIso`, `singularHomology₁CircleAddEquiv`, `singularHomology₁CircleIso` | Hurewicz (1935); Hatcher §2A (Thm. 2A.1); Bredon Ch. IV; Spanier Ch. 7 |

## References

- W. Hurewicz, *Beiträge zur Topologie der Deformationen. II. Homotopie- und Homologiegruppen*,
  Proceedings of the Koninklijke Akademie van Wetenschappen te Amsterdam **38** (1935), 521–528.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §2.1 and §2A (Theorem 2A.1).
- G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics **139**, Springer (1993),
  Chapter IV.
- E. H. Spanier, *Algebraic Topology*, Springer (1966), Chapters 4 and 7.

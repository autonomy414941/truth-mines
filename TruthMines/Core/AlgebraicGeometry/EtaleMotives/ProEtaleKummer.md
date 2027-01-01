# Integral Kummer exactness on the genuine pro-étale site

This package uses the same small pro-étale site and native Ext-defined
cohomology as [AdicCohomology.md](AdicCohomology.md), and the actual root
sheaves and comparison of [GeometricTateCoefficients.md](GeometricTateCoefficients.md).
It proves the exact sequence
\[
0 \longrightarrow \varprojlim_n \mu_{l^n}
\longrightarrow \varprojlim_{x\mapsto x^l}\mathbb G_m
\xrightarrow{\pi_0} \mathbb G_m \longrightarrow 0
\]
of abelian sheaves on the small pro-étale site of any scheme on which
the positive integer \(l\) is invertible. Here both limits are actual
category-theoretic limits of sheaves. The power transitions are the
actual power maps on the units of the scheme structure sheaf.

## Geometric proof

- [DirectLimitFlat.lean](DirectLimitFlat.lean) proves flatness of native
  module and algebra direct limits from the equational criterion, including
  flatness over the limit when a compatible module is flat at each stage.
- [WeaklyEtaleSequential.lean](WeaklyEtaleSequential.lean) proves the
  sequential case of Stacks Project [Tag 092N](https://stacks.math.columbia.edu/tag/092N):
  the actual direct limit of sequential étale algebras is weakly étale.
  This includes flatness of the genuine diagonal algebra map and the
  resulting affine scheme morphism.
- [AffineKummerRootTower.lean](AffineKummerRootTower.lean) constructs the
  actual direct limit of the standard étale algebras adjoining \(l^n\)-th
  roots of a given unit, with the correct intermediate power maps. The
  resulting affine morphism is weakly étale, quasi-compact and surjective.
  Surjectivity is proved pointwise by compatible roots in an algebraic
  closure of the actual residue field. On this cover the original unit has
  a genuine family of compatible roots.
- [ProEtaleKummerLimit.lean](ProEtaleKummerLimit.lean) constructs the
  compatible-unit limit and proves that its actual projection has kernel
  the existing integral Tate sheaf, using the universal properties.
- [ProEtaleKummerExact.lean](ProEtaleKummerExact.lean) uses an affine open
  refinement and the compatible-root covers to prove that the projection
  is locally surjective, hence epic. The resulting short exactness is
  `integralProEtaleKummer_shortExact`. In particular, epimorphicity of the
  limit projection is proved, not inferred merely from stagewise
  epimorphicity.

## Cohomology

[ProEtaleKummerConnecting.lean](ProEtaleKummerConnecting.lean) obtains the
true connecting homomorphism in every degree and native long exactness.
All reductions to finite Kummer sequences and all finite power
transitions commute with the connecting maps. The rational class uses
the existing actual localization of the integral Tate coefficient sheaf.

[ProEtaleKummerFunctoriality.lean](ProEtaleKummerFunctoriality.lean) constructs
the actual short-complex morphism under the exact inverse-image functor
and proves naturality of the integral and rational connecting classes in
every degree, using native Ext extension classes.

[GeometricKummerClass.lean](GeometricKummerClass.lean) gives the genuine
geometric rational Kummer class and proves that base-defined classes
belong to the fixed submodule in the existing twist-one geometric
representation. In particular, in cohomological degree one this maps
multiplicative-group cohomology to the arithmetic invariant module of
degree two, through the actual rational Tate coefficient comparison.

These constructions do **not** yet identify line bundles with
multiplicative-group cohomology or construct a map from general Chow
groups, prove comparison with ordinary finite-level étale cohomology,
proper/smooth base change or Poincaré duality, or assert descent by
numerical equivalence.

## References

- Stacks Project, [Tag 092N](https://stacks.math.columbia.edu/tag/092N),
  filtered colimits of étale algebras, and
  [Tag 03PL](https://stacks.math.columbia.edu/tag/03PL), finite Kummer theory.
- U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988),
  207–245, (3.27), the compatible Kummer sequences.
- B. Bhatt and P. Scholze, *The pro-étale topology for schemes*,
  Astérisque **369** (2015), §§3–5 (replete topoi, pro-étale sites and
  cohomology).
- G. Dorfsman-Hopkins, *Projective geometry for perfectoid spaces*,
  Münster J. Math. **14** (2021), 445–484, §5, the corresponding
  compatible-unit sequence in the perfectoid setting.
- S. Schreieder, *Refined unramified cohomology of schemes*,
  Compos. Math. **159** (2023), §6.1.1, (6.2)–(6.3), and §6.1.2,
  connecting classes and pro-étale cohomology.

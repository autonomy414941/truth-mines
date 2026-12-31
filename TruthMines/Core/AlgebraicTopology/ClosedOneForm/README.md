# Closed 1-Form Integration, Poincaré Lemma, Periods, and Exactness on Simply Connected Manifolds

Pure-MIT, unconditional Lean 4 formalization of the Poincaré lemma for closed `1`-forms on
star-shaped open sets in arbitrary real normed spaces, subdivision line integration of locally exact
systems and closed `1`-forms along continuous paths, homotopy invariance, the period homomorphism
on the fundamental group (factoring through abelianization), and global exactness on simply
connected smooth manifolds and open subsets
(`namespace TruthMines.Core.AlgebraicTopology.ClosedOneForm`).

## Scope and Relationship to Mathlib

Mathlib v4.35.0 provides curve integrals along `C¹` paths in normed spaces, `C¹`-homotopy
invariance on normed spaces, and the convex `1`-form Poincaré lemma
(`Mathlib.MeasureTheory.Integral.CurveIntegral.Basic`: `curveIntegral`, `curveIntegral_trans`,
`curveIntegral_segment`; `Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare`:
`ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt`,
`Convex.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric`,
`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`), the exterior derivative on alternating
forms (`Mathlib.Analysis.Calculus.DifferentialForm.Basic`: `extDeriv`, `extDeriv_pullback`),
symmetry of second Fréchet derivatives (`ContDiffAt.isSymmSndFDerivAt`), parametric differentiation
under the interval integral (`intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`),
the 1D and 2D Lebesgue-number interval/square partition lemmas
(`exists_monotone_Icc_subset_open_cover_unitInterval`,
`exists_monotone_Icc_subset_open_cover_unitInterval_prod_self`), fundamental groups and path
homotopy (`Path.Homotopic`, `FundamentalGroup`, `SimplyConnectedSpace`), group abelianization
(`Abelianization`), and smooth manifold calculus (`IsManifold`, `ContMDiff`, `HasMFDerivAt`,
`mfderiv`, `extChartAt`). In `TruthMines/Core/`, continuous square boundary paths (`squareTop`,
`squareBottom`, `squareLeft`, `squareRight`) are reused from
`TruthMines.Core.AlgebraicTopology.SeifertVanKampen.Subdivision`, and `C^∞` alternating
differential forms on `𝓘(ℝ, E)`-modeled manifolds (`CoefficientFormField`, `chartForm`,
`coefficientSmoothFormSubmodule`, `CoefficientSmoothForm`, `exteriorDerivative`) live in
`TruthMines.Core.AlgebraicGeometry.Hodge.ChernWeil.SmoothForm`.

All of these Mathlib and `Core` definitions and theorems are reused directly (with an explicit
equivalence bridge to `SmoothForm.lean` when `I = 𝓘(ℝ, E)` and `n = ∞`, while keeping the covector
section representation for arbitrary boundaryless models `I` and finite `C^n` regularity). This
package builds the continuous-path integration, homotopy invariance (for arbitrary continuous paths
and homotopies on topological spaces and manifolds, beyond Mathlib's `C¹` normed-space homotopy
lemma), period homomorphism, and simply-connected exactness layer missing from Mathlib v4.35.0 and
`TruthMines/Core/`:

- **Star-shaped Poincaré lemma & higher regularity on top of Mathlib `CurveIntegral`**
  (`PoincareLemma.lean`): explicit isometric bridge (`toAltOneForm`, `fromAltOneForm`) between
  `E → (E →L[ℝ] ℝ)` and Mathlib's alternating `1`-forms `E → E [⋀^Fin 1]→L[ℝ] ℝ`, equivalence
  between `extDeriv (toAltOneForm ω) x = 0` and symmetry of `fderiv ℝ ω x`, converse closedness of
  exact `C¹` `1`-forms, star-shaped extension and `C^n → C^{n+1}` / `C^∞` regularity for Mathlib's
  segment curve integral `fun x => ∫ᶜ y in Path.segment x₀ x, ω y` on arbitrary star-shaped open
  sets in real normed spaces (without `[FiniteDimensional]` assumptions), smooth convex/ball
  upgrades derived from Mathlib's `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`, and
  uniqueness of primitives up to constants on connected open sets.
- **Line integrals, homotopy invariance, and periods of locally exact systems**
  (`LocallyExact.lean`): abstract `LocallyExactSystem X` on an arbitrary topological space `X`,
  Lebesgue-number adapted path partitions (`AdaptedPartition`) with common-refinement independence,
  `pathIntegral` along arbitrary continuous paths (`Path.refl`, `Path.trans`, `Path.symm`),
  2D grid homotopy invariance (`pathIntegral_eq_of_homotopic`, `pathIntegral_eq_of_freeLoopHomotopy`),
  the period homomorphism `periodHom : FundamentalGroup X x₀ →* Multiplicative ℝ`, its unique
  factorization `periodHomAb` through `Abelianization (FundamentalGroup X x₀)`, basepoint
  invariance, path-independence characterization, and construction of the global primitive
  `globalPrimitive` when periods vanish.
- **Closed `1`-forms and exactness criterion on smooth manifolds** (`ManifoldOneForm.lean`):
  chart pullbacks `chartOneForm`, chart-independent smoothness (`IsSmoothOneForm`) and closedness
  (`IsClosedOneForm`, bridged to `extDeriv_pullback`), converse closedness of exact `C¹` `1`-forms,
  local exactness (Lee, Cor. 11.50), `manifoldPathIntegral`, the Fundamental Theorem for Line
  Integrals (`integral_mfderiv_comp_eq_sub`, Lee, Thm. 11.39), agreement with classical `C¹` line
  integrals `∫ t in 0..1, ω (Γ t) (mfderiv 𝓘(ℝ, ℝ) I Γ t ...)` (`manifoldPathIntegral_eq_integral`, for `C¹` curves on `[0, 1]`),
  the manifold period homomorphism `manifoldPeriodHom` / `manifoldPeriodHomAb`, and the closed-form exactness
  criterion `isExact_iff_periodHom_eq_one` / `isExact_iff_pathIndependent` (closed-form / period variant of Lee, Thm. 11.42 & Thm. 17.17).
- **Exactness on simply connected manifolds and open sets** (`SimplyConnected.lean`):
  uniqueness of primitives up to constants on connected manifolds (`exists_const_sub_of_hasMFDerivAt`,
  `sub_eq_const_of_mfderiv_eq`), global exactness of smooth and `C¹` closed `1`-forms on simply
  connected boundaryless smooth manifolds (`exists_primitive_of_simplyConnected`,
  `exists_unique_primitive_of_simplyConnected`, `exists_primitive_of_simplyConnected_C1`), and the
  full open-set / real normed space specialization (`openLocallyExactSystem`, `openPathIntegral`,
  `openPathIntegral_eq_integral`, `openPathIntegral_eq_curveIntegral`, `openPeriodHom`, `isExactOn_iff_openPeriodHom_eq_one`,
  `exists_primitive_on_simplyConnected_open`, `exists_primitive_on_simplyConnected_open_of_contDiffOn`,
  `exists_primitive_altOneForm_on_simplyConnected_open`).

## Modules and Main Theorems

| Module | Headline Definitions & Theorems | Reference |
|---|---|---|
| `PoincareLemma.lean` | `toAltOneForm`, `fromAltOneForm`, `extDeriv_toAltOneForm_eq_zero_iff`, `extDeriv_toAltOneForm_eq_zero_of_hasFDerivAt`, `hasFDerivAt_curveIntegral_segment_of_starConvex`, `contDiffOn_curveIntegral_segment_of_starConvex`, `contDiffOn_infty_curveIntegral_segment_of_starConvex`, `poincareLemma_starConvex`, `poincareLemma_convex`, `poincareLemma_ball`, `poincareLemma_altOneForm_starConvex`, `isLocallyConstant_sub_of_hasFDerivAt` | Lee, Ch. 11 (Thm. 11.49) |
| `LocallyExact.lean` | `LocallyExactSystem`, `AdaptedPartition`, `exists_adaptedPartition`, `pathIntegral`, `pathIntegral_refl`, `pathIntegral_trans`, `pathIntegral_symm`, `pathIntegral_eq_of_homotopic`, `pathIntegral_eq_of_freeLoopHomotopy`, `periodHom`, `periodHomAb`, `periodHomAb_unique`, `periodHom_comp_fundamentalGroupMulEquivOfPath`, `periodHom_eq_one_of_simplyConnected`, `pathIndependent_iff_periodHom_eq_one`, `globalPrimitive`, `globalPrimitive_eq_local_add_const` | Fulton, Ch. 3–4; Lee, Ch. 11, 16 (Thm. 16.26), 17 (Thm. 17.17) |
| `ManifoldOneForm.lean` | `chartOneForm`, `IsSmoothOneForm`, `IsClosedOneForm`, `isSmoothOneForm_iff_contDiffAt`, `isClosedOneForm_iff_at`, `isClosedOneForm_of_hasMFDerivAt`, `exists_smooth_localPrimitive_of_isClosedOneForm`, `exists_localPrimitive_of_isClosedOneForm`, `manifoldLocallyExactSystem`, `manifoldPathIntegral`, `manifoldPathIntegral_eq_of_homotopic`, `integral_mfderiv_comp_eq_sub`, `manifoldPathIntegral_eq_integral`, `manifoldPeriodHom`, `manifoldPeriodHomAb`, `isExact_iff_periodHom_eq_one`, `isExact_iff_pathIndependent`, `toAltOneForm_chartOneForm_eq_chartForm`, `isSmoothOneForm_iff_mem_coefficientSmoothFormSubmodule`, `isClosedOneForm_iff_exteriorDerivative_eq_zero` | Lee, Ch. 11 (Thms. 11.39, 11.42; Cor. 11.50), Ch. 16 (Thm. 16.26), Ch. 17 (Thm. 17.17) |
| `SimplyConnected.lean` | `exists_const_sub_of_hasMFDerivAt`, `sub_eq_const_of_mfderiv_eq`, `exists_primitive_of_simplyConnected`, `exists_unique_primitive_of_simplyConnected`, `exists_primitive_of_simplyConnected_C1`, `exists_primitive_of_simplyConnected_coefficientSmoothForm`, `openLocallyExactSystem`, `openPathIntegral`, `openPathIntegral_eq_of_homotopic`, `openPathIntegral_eq_integral`, `openPathIntegral_eq_curveIntegral`, `openPeriodHom`, `openPeriodHomAb`, `isExactOn_iff_openPeriodHom_eq_one`, `isExactOn_contDiffOn_iff_openPeriodHom_eq_one`, `exists_primitive_on_simplyConnected_open`, `exists_primitive_on_simplyConnected_open_of_contDiffOn`, `exists_primitive_altOneForm_on_simplyConnected_open` | Lee, Ch. 11 (Thms. 11.39, 11.42, 11.49; Cor. 11.50), Ch. 16 (Thm. 16.26; Cor. 16.27), Ch. 17 (Thm. 17.17) |

## References

- J. M. Lee, *Introduction to Smooth Manifolds* (2nd ed.), GTM 218, Springer (2013), Chapter 11
  (Theorem 11.39, Theorem 11.42, Theorem 11.49, Corollary 11.50), Chapter 16 (Theorem 16.26,
  Corollary 16.27), and Chapter 17 (Theorem 17.17).
- W. Fulton, *Algebraic Topology: A First Course*, GTM 153, Springer (1995), Chapters 3–4.

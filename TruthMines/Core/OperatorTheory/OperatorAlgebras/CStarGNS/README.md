# GNS representation and Stinespring dilation for C*-algebras

Classical C*-algebra representation theory for the `operator-algebras-ktheory` track, built on
Mathlib's `CStarAlgebra`, `PositiveLinearMap`, `PositiveContinuousLinearMap`, `GNS`,
`CStarMatrix`, and `CompletelyPositiveMap`, and integrated with
[Bicommutant.lean](../Bicommutant.lean) and
[OsterwalderSchrader](../../OsterwalderSchrader/).

| Module | Main results |
| --- | --- |
| [States.lean](States.lean) | Positive linear functionals and states on unital C*-algebras: automatic continuity with norm formula `‖toCLM f‖ = (f 1).re` (`opNorm_toCLM_eq_map_one_re`, via `PositiveContinuousLinearMap.ofClass`), real-part Cauchy–Schwarz inequality (`norm_map_star_mul_sq_le_re`), convexity and weak*-compactness of `stateSet A` (`stateSet_convex`, `stateSet_isClosed`, `isCompact_stateSet_weakDual`), vector states (`vectorStateMap`, `isState_vectorStateMap`), norm-attaining states (`exists_state_map_eq_norm_of_nonneg`, `exists_state_map_star_mul_self_eq_norm_sq`, `stateSet_nonempty`), and the shared operator-positivity characterization `isPositive_iff_inner_right` (also reused by `CompactGroupBochnerOperator.lean`) |
| [GNS.lean](GNS.lean) | Left kernel `leftKernel f` as a left ideal (`mul_mem_leftKernel`, `mem_leftKernel_iff_forall_mul_eq_zero`), dense embedding of `A ⧸ leftKernel f` into `f.GNS` that is isometric for the induced GNS pre-Hilbert inner product `gnsQuotientInner f` (`gnsQuotientMap_injective`, `denseRange_gnsQuotientMap`, `gnsQuotientInner_mk`; not the C*-algebra quotient norm), cyclic vector `gnsCyclicVector f` with `⟪ξ, f.gnsStarAlgHom a ξ⟫_ℂ = f a` (`inner_gnsStarAlgHom_cyclicVector`), contractivity and continuity of `f.gnsStarAlgHom` (`norm_gnsNonUnitalStarAlgHom_le`, `norm_gnsStarAlgHom_le`, `gnsStarAlgHom_continuous`), packaged GNS theorem (`exists_gns_representation`), and uniqueness up to unique unitary equivalence of cyclic representations (`gns_unitary_equiv_of_cyclic`, via `OsterwalderSchrader.EuclideanDilation.Total.unitary` and `Total.ext`) |
| [CompletePositivity.lean](CompletePositivity.lean) | Unital `*`-algebra isomorphism `cstarMatrixCLMEquiv` between `CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)` and bounded operators on `PiLp 2 (fun _ : Fin k => H)` (reusing `entry`, `entry_apply`, and `apply_eq_sum_entry` from [Bicommutant.lean](../Bicommutant.lean)), positivity criterion `cstarMatrix_clm_nonneg_iff`, `k`-positivity and complete positivity (`IsNPositive`, `IsCompletelyPositive`), exact equivalence with Mathlib's `CompletelyPositiveMap` (`isCompletelyPositive_iff_exists_cpMap`), sum-of-inner-products characterization (`isCompletelyPositive_iff_sum_inner_nonneg`), and embedding of positive linear functionals (`cpOfPositiveLinearMap`) |
| [Stinespring.lean](Stinespring.lean) | Canonical Stinespring dilation `(StinespringSpace Φ, stinespringRep Φ, stinespringMap Φ)` for `Φ : A →CP (H →L[ℂ] H)` (reusing `OsterwalderSchrader.FormDomain` / `PhysicalHilbert`) with `V† (π a) V = Φ a` (`stinespring_eq`), `‖V‖ ^ 2 = ‖Φ 1‖` (`norm_stinespringMap_sq`), isometric dilation when `Φ 1 = 1` (`isometry_stinespringMap_of_map_one`), automatic boundedness `‖Φ a‖ ≤ ‖Φ 1‖ * ‖a‖` (`cpMap_norm_apply_le_norm_one_mul`), minimality (`stinespring_minimal`), converse (`cpMapOfDilation`) and characterization (`isCompletelyPositive_iff_exists_stinespring_dilation`), uniqueness up to unique unitary equivalence of minimal dilations (`stinespring_unitary_equiv_of_minimal`, via `OsterwalderSchrader.EuclideanDilation.Total.unitary` and `Total.ext`), general and unital Kadison–Schwarz inequalities (`kadison_schwarz_general`, `kadison_schwarz`; Kadison 1952, Choi 1974), and GNS recovery from `cpOfPositiveLinearMap` (`stinespring_of_positiveLinearMap_equiv_gns`) |
| [Representation.lean](Representation.lean) | Universal GNS representation `universalGNSRep A` on `UniversalGNSSpace A = lp (StateGNSSpace (A := A)) 2` with isometry and faithfulness (`norm_universalGNSRep`, `isometry_universalGNSRep`, `injective_universalGNSRep`); strong and weak operator topology closures of `f.gnsStarAlgHom.range` equal to its bicommutant (`gns_closure_strong_eq_bicommutant`, `gns_closure_weak_eq_bicommutant`) via [Bicommutant.lean](../Bicommutant.lean); and characterization of pure states as states whose GNS representation has scalar commutant (`IsPureState`, `HasScalarCommutant`, `isPureState_iff_commutant_eq_scalars`; equivalence with having no nontrivial closed invariant subspace is not formalized here) |

## Integration and scope

- **Mathlib reuse:** Built directly on Mathlib's `PositiveLinearMap` (`A →ₚ[ℂ] ℂ`),
  `PositiveContinuousLinearMap` (`A →P[ℂ] ℂ`), `PositiveContinuousLinearMap.ofClass`,
  `PositiveLinearMap.cauchy_schwarz_star_mul`,
  `PositiveContinuousLinearMap.ofReal_opNorm_eq_map_one`,
  `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`, `PositiveLinearMap.PreGNS`,
  `PositiveLinearMap.GNS`, `PositiveLinearMap.leftMulMapPreGNS`,
  `PositiveLinearMap.gnsNonUnitalStarAlgHom`, `PositiveLinearMap.gnsStarAlgHom`, `CStarMatrix`,
  `CompletelyPositiveMap`, `CStarAlgebra.norm_mem_spectrum_of_nonneg`, `CStarAlgebra.nonneg_iff_eq_star_mul_self`, `spectrum.add_mem_add_iff`, `spectrum.smul_eq_smul`, `LinearMap.liftOfSurjective`, `WeakDual`,
  `Set.extremePoints`, `map_star`, `map_nonneg`, `map_le_map_iff`, `map_continuous`,
  `NonUnitalStarAlgHom.norm_apply_le`, `ContinuousLinearMap.norm_adjoint_comp_self`,
  `norm_sq_eq_re_inner`, `lp.mapCLM`, `lp.norm_mapCLM_le`, `TensorProduct.exists_sum_tmul_eq`, `TensorProduct.mk`, `Module.End.rTensorAlgHom`, `Algebra.lmul`, `nullSubmodule`, `Submodule.ker_liftQ_eq_bot'`, `Submodule.range_liftQ`, `Set.star_mem_centralizer'`, `IsPositive.inner_nonneg_right`, `IsPositive.re_inner_nonneg_right`, `realPart`, `imaginaryPart`, and `realPart_add_I_smul_imaginaryPart`.
- **Core reuse and track integration:**
  - [CompletePositivity.lean](CompletePositivity.lean) reuses `entry`, `entry_apply`, and
    `apply_eq_sum_entry` from [Bicommutant.lean](../Bicommutant.lean).
  - [Representation.lean](Representation.lean) applies `closure_strong_eq_bicommutant` and
    `closure_weak_eq_bicommutant` from [Bicommutant.lean](../Bicommutant.lean) directly to GNS
    images.
  - [GNS.lean](GNS.lean) and [Stinespring.lean](Stinespring.lean) reuse
    `Total`, `Total.unitary`, and `Total.ext` from
    [EuclideanDilation/Unitary.lean](../../OsterwalderSchrader/EuclideanDilation/Unitary.lean),
    and [Stinespring.lean](Stinespring.lean) reuses `FormDomain`, `PhysicalHilbert`, and
    `denseRange_quantize` from [Completion.lean](../../OsterwalderSchrader/Completion.lean).
  - The Track 11 modules `TruthMines.Core.OperatorTheory.Resolvent` and
    `TruthMines.Core.LinearAlgebra.Unitary` address resolvent calculus and finite-dimensional
    unitaries, which are not needed for GNS or Stinespring and are therefore not imported here.
- **Comparison with finite-dimensional quantum channels:**
  [Quantum/Stinespring.lean](../../../InformationTheory/Quantum/Stinespring.lean) proves
  Stinespring dilation for finite-dimensional matrix maps `M_ι(ℂ) → M_κ(ℂ)` with explicit
  environment dimension bound `r ≤ |ι| * |κ|`. The modules here treat arbitrary unital C*-algebras
  and possibly infinite-dimensional complex Hilbert spaces.

Not covered here: non-unital approximate-unit GNS/Stinespring, equivalence between scalar
commutant and topological irreducibility, Choi–Effros lifting, completely positive approximation
property (CPAP) / nuclearity, exactness, and $K$/$KK$-theory.

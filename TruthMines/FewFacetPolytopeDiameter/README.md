# Few-Facet Polytope Diameter: Chirotope Pseudomanifold Soundness, Polarity-Perturbation Transfer, and Unconditional $n - d \le 5$ Hirsch Bounds

This package formalizes the oriented-matroid chirotope, vertex-figure link, and two-stage
perturbation/polarity pipeline behind
[`../../experiments/diameter-six-polytopes-thirteen-facets/`](../../experiments/diameter-six-polytopes-thirteen-facets/README.md)
for the Hirsch conjecture on convex polytopes with few facets (`hirsch-conjecture-few-facets`),
discharging vertex-figure link realizability, facet-ridge connectivity, **and** two-stage
H-polytope perturbation and polarity in Lean 4 to prove the entire classical $n - d \le 5$ Hirsch
range (including the $d \le 5$ Klee–Walkup $d$-step theorem) unconditionally on **arbitrary**
bounded convex H-polytopes in the Lean 4 kernel.

## Module overview

| Module | Role |
| :--- | :--- |
| [`ChirotopePseudomanifold.lean`](ChirotopePseudomanifold.lean) | Arbitrary-dimension three-term Grassmann–Plücker determinant identity (`three_term_det_identity`), uniform chirotopes (`UniformChirotope`), universal pseudomanifold ridge uniqueness (`UniformChirotope.ridge_unique_other_facet`), and strict supporting-hyperplane realization (`chirotopeOfPoints`, `exists_strict_supporting_hyperplane_iff_isFacet`). |
| [`CanonicalPathEncoding.lean`](CanonicalPathEncoding.lean) | Unary-fuel binary radix trie (`NatTrie`, `TrieFuel`) and pure-kernel RUP refutation checker (`checkRUP`, `checkRUP_sound`). |
| [`ChirotopeEncodingSoundness.lean`](ChirotopeEncodingSoundness.lean) | Facet-ridge reachability (`UniformChirotope.ReachWithin`), end-disjoint facet geodesics (`UniformChirotope.IsDisjointFacetGeodesic`), inversion-parity orientation law, and all 14 CNF clause schemas of `encode_path.py` (`ClauseRule`). |
| [`ClauseRuleSoundness.lean`](ClauseRuleSoundness.lean) | Complete semantic soundness (`ClauseRule.toClause?_sound`, `verifyPathRefutation_sound`) of all 14 clause schemas of `encode_path.py` (including `ridges=True`) with respect to every `UniformChirotope`. |
| [`CanonicalPathEnumeration.lean`](CanonicalPathEnumeration.lean) | Pure-Lean canonical end-disjoint geodesic path-type enumerator (`enumerateTypes`) matching `enumerate_paths.py`, with `decide +kernel` counts `(2,4,3)=0`, `(3,6,4)=0`, `(4,8,5)=1`, `(5,10,6)=4`, `(6,12,7)=10`, `(7,14,8)=20`. |
| [`CanonicalPathCompleteness.lean`](CanonicalPathCompleteness.lean) | Completeness of `enumerateTypes` up to vertex relabelling and path reversal (`exists_canonical_type_of_disjoint_geodesic`, `no_disjoint_geodesic_of_all_types_refuted`, `no_disjoint_geodesic_of_every_type_refuted`). |
| [`FiveDimDestinationReturnCertificates.lean`](FiveDimDestinationReturnCertificates.lean) & [`FiveStepTheorem.lean`](FiveStepTheorem.lean) | Pure-kernel proof of end-disjoint geodesic exclusion along the `(d, 2d, d + 1)` diagonal for all $d \le 5$ (`klee_walkup_d_step_no_disjoint_geodesic`, `klee_walkup_d_step_points`) via 5 trimmed pure-RUP certificates (`1,084` active clauses, `702` RUP steps). |
| [`ThreeDimFewFacetCertificates.lean`](ThreeDimFewFacetCertificates.lean) | Trimmed pure-RUP kernel refutations for the off-diagonal three-dimensional link configurations `(3, 7, 5)` (`2` types, `51` clauses, `47` RUP steps) and `(3, 8, 6)` (`21` types, `854` clauses, `777` RUP steps). |
| [`FourDimNineVertexRevisitRetainOriginCertificates.lean`](FourDimNineVertexRevisitRetainOriginCertificates.lean), [`FourDimNineVertexRevisitDropOriginCertificates.lean`](FourDimNineVertexRevisitDropOriginCertificates.lean), [`FourDimNineVertexFreshEarlyReturnCertificates.lean`](FourDimNineVertexFreshEarlyReturnCertificates.lean), [`FourDimNineVertexFreshForwardStepCertificatesA.lean`](FourDimNineVertexFreshForwardStepCertificatesA.lean), [`FourDimNineVertexFreshForwardStepCertificatesB.lean`](FourDimNineVertexFreshForwardStepCertificatesB.lean), [`FourDimNineVertexFreshForwardStepCertificatesC.lean`](FourDimNineVertexFreshForwardStepCertificatesC.lean), [`FourDimNineVertexFreshForwardStepCertificates.lean`](FourDimNineVertexFreshForwardStepCertificates.lean) | Trimmed pure-RUP kernel refutations for all `6 + 7 + 7 + 7 = 27` canonical `(4, 9, 6)` link path types. |
| [`FewFacetLinkCertificates.lean`](FewFacetLinkCertificates.lean) | Unified all-dimension geodesic exclusion `no_disjoint_geodesic_few_facets_le_five` across $1 \le n - d \le 5$ (`55` total trimmed pure-RUP certificates plus $n < 2d$, $d = 1$, and zero-type `(2, 5..7)` exclusions). |
| [`ChirotopeLinksAndConnectivity.lean`](ChirotopeLinksAndConnectivity.lean) | Universal facet-ridge graph connectivity on general-position point configurations via barycentric polar simplex pivots (`chirotopeOfPoints_facet_connected`), uniform-chirotope vertex contraction (`UniformChirotope.contract`), and central-projection link realizability (`exists_generalPosition_link_points`). |
| [`DiameterReductions.lean`](DiameterReductions.lean) | Bremner–Deza–Hua–Schewe common-vertex reduction (`bremner_deza_hua_schewe_diameter_reduction`), unconditional general-position diameter bounds `few_facet_hirsch_points_le_five` and `klee_walkup_five_step_points_unconditional`, and realizable $(6, 13) \to (5, 12)$ link/connectivity reduction (`six_dim_thirteen_facets_points_reduction`). |
| [`PolarityAndPerturbation.lean`](PolarityAndPerturbation.lean) | Two-stage perturbation (`b_i \mapsto b_i + t_1^{i + 1}`, moment-curve normal perturbation) and polarity transfer theorem `hPolytope_edgeReachWithin_of_generalPosition_bound`, proving **unconditional** 1-skeleton vertex-edge diameter bounds (`Set.extremePoints ℝ`, `IsPolytopeEdge`, `EdgeReachWithin`) on **arbitrary** bounded convex H-polytopes (`few_facet_hirsch_hPolytope_le_five`, `klee_walkup_five_step_hPolytope_unconditional`, `six_dim_thirteen_facets_hPolytope_reduction`). |
| [`Questions.lean`](Questions.lean) | `@[open_question]` frontier declarations for the two settled theorems (`ChirotopePseudomanifoldAndEncodingSoundness`, `KleeWalkupFiveStepTheorem`) and the two open conjectures (`SixDimThirteenFacetsDiameterSevenConjecture`, `SevenStepFourteenFacetsConjecture`). |

## Literature boundary: classical $n - d \le 5$, known $(6, 12)$ & $(5, 12)$, and open $(6, 13)$ & $(7, 14)$

1. **Classical $n - d \le 5$ and $d \le 5$ (Klee & Walkup, *Acta Math.* 117, 1967 — proved unconditionally in Lean 4)**:
   Every bounded convex H-polytope `hPolytope A b` in $\mathbb{R}^d$ ($d \ge 1$) defined by
   $n \le d + 5$ linear inequalities has 1-skeleton vertex-edge diameter at most $n - d$
   (`few_facet_hirsch_hPolytope_le_five`), and at most $d$ when $n = 2d, d \le 5$
   (`klee_walkup_five_step_hPolytope_unconditional`), with zero general-position, simplicity, or
   interior assumptions.
2. **Known $n - d = 6$ ($\Delta(6, 12) = 6$) and low-dimensional $n - d \in \{7, 8\}$**:
   - David Bremner & Lars Schewe ([`arXiv:0809.0915`](https://arxiv.org/abs/0809.0915),
     *Experimental Mathematics* 20(3), 259–268, 2011) proved the Hirsch bound for all $n - d \le 6$,
     including $\Delta(6, 12) = 6$ (`10` canonical `(6, 12, 7)` path types) and $\Delta(4, 11) = 6$.
   - David Bremner, Antoine Deza, William Hua, & Lars Schewe
     ([`arXiv:0911.4982`](https://arxiv.org/abs/0911.4982), *Optimization Methods and Software*
     28(3), 442–450, 2013) proved $\Delta(5, 12) = 7$ and $\Delta(4, 12) = 7$ (externally
     re-verified by `cake_lpr` LRAT certificates in `experiments/diameter-six-polytopes-thirteen-facets/`).
3. **Open targets $\Delta(6, 13) \stackrel{?}{=} 7$ and $\Delta(7, 14) \stackrel{?}{=} 7$**:
   - $\Delta(6, 13) \in \{7, 8\}$ is the smallest open case of the Hirsch bound (`486` canonical
     `(6, 13, 8)` path types; `414` refuted by `cake_lpr` in
     `experiments/diameter-six-polytopes-thirteen-facets/`, `72` open). By
     `six_dim_thirteen_facets_hPolytope_reduction` and the known $\Delta(5, 12) = 7$ bound, closing
     those remaining path types directly establishes $\Delta(6, 13) = 7$ for arbitrary bounded
     `6`-polytopes with `13` facets.
   - $\Delta(7, 14) \in \{7, 8, 9\}$ (`20` canonical `(7, 14, 8)` path types) is the smallest open
     case of the $d$-step conjecture.

## Verification

Cross-check all 12 canonical path-type counts and all 55 trimmed pure-RUP $n - d \le 5$ certificates
against `encode_path.py` and `enumerate_paths.py`:

```bash
python3 -E -B -O experiments/diameter-six-polytopes-thirteen-facets/verify_trimmed_rup_five_step.py
```

Verify the full formalization in the Lean 4 kernel:

```bash
check-lean-claim TruthMines/FewFacetPolytopeDiameter/Questions.lean --standalone --jobs 1
```

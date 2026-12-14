# Chromatic Number of Locally Sparse Graphs with Quadratic Small-Sparsity Error

A finite simple graph $G$ of maximum degree $\Delta = \Delta(G)$ is *locally $\sigma$-sparse* if
every vertex neighborhood induces at most $(1 - \sigma)\binom{\Delta}{2} = \frac{1}{2}(1 - \sigma)\Delta(\Delta - 1)$
edges (`IsLocallySparse G σ`), or under the slightly looser convention of Hurley,
de Joannis de Verclos, and Kang (2022), at most $\frac{1}{2}(1 - \sigma)\Delta^2$ edges
(`IsLocallySparseSq G σ`). Bounding the chromatic number $\chi(G)$ as a function of $\sigma \in [0, 1]$
interpolates between Brooks' $\Delta + 1$ bound ($\sigma = 0$) and Johansson–Molloy triangle-free
coloring ($\sigma = 1$, where Molloy 2019 established $(1 + o(1))\Delta / \ln \Delta$), and has
been studied by Molloy and Reed (1997), Alon, Krivelevich, and Sudakov (1999), Bruhn and Joos
(2015), Davies, Kang, Pirot, and Sereni (2020), Bonamy, Perrett, and Postle (2022), Hurley,
de Joannis de Verclos, and Kang (2022), and Uyar (2026).

Using a priority-ordered coupon-collector nibble, Hurley, de Joannis de Verclos, and Kang (2022)
established the optimal first-order slope $1 / 2$ as $\sigma \to 0^+$ via the saving curve

$$s_{\mathrm{HJK}}(\sigma) = \frac{\sigma}{2} - \frac{\sigma^{3/2}}{6},$$

giving $\chi(G) \le \lceil (1 - \frac{\sigma}{2} + \frac{1}{6}\sigma^{3/2} + \iota)\Delta(G) \rceil$.
Uyar (December 2026) subsequently improved the saving curve across all $\sigma \in (0, 1)$ (achieving
stronger constants at moderate and large $\sigma$), while retaining the fractional-power small-$\sigma$
expansion $\frac{\sigma}{2} - \frac{1}{6}\sigma^{3/2} + O(\sigma^2)$ as $\sigma \to 0^+$.

This module family provides a self-contained, axiom-clean formalization in Lean 4 that
**improves the small-$\sigma$ second-order error from $O(\sigma^{3/2})$ to $O(\sigma^2)$** across
both local-sparsity conventions:

1. **General reusable probabilistic-combinatorics and extremal-graph-theory foundations** under
   `TruthMines/Core/`:
   - the general (asymmetric) and symmetric Lovász Local Lemma on finite product probability spaces
     (`LovaszLocalLemma.lean`),
   - Talagrand's product-space convex-distance moment generating function and asymmetric
     upward-certificate concentration inequalities (`Talagrand.lean`), and
   - the Ahlswede–Katona star–clique extremal degree-square envelope (`AhlswedeKatona.lean`).
2. **A 3-branch priority-sampled semi-random nibble** (`Defs.lean`, `PrioritySampler.lean`,
   `IteratedNibble.lean`) whose closed-form saving curve `prioSaving σ` cancels the induced-cherry
   $(1 - \sigma)^{3/2}$ loss against the Ahlswede–Katona complement branch
   $2\sigma - 1 + (1 - \sigma)^{3/2}$ for $\sigma \le 1 / 2$:
   - `prioSaving_ge_half_sub_431_1512_sq_on_half`: for all $\sigma \in [0, 1 / 2]$,
     $$\mathrm{prioSaving}(\sigma) \ge \frac{\sigma}{2} - \frac{431}{1512}\sigma^2 - \frac{1}{24}\sigma^3,$$
   - `prioSaving_ge_half_sub_quadratic`: for all $\sigma \in [0, 1]$,
     $$\mathrm{prioSaving}(\sigma) \ge \frac{\sigma}{2} - \frac{1}{3}\sigma^2,$$
   - **$\sigma$-uniform coloring bounds under both local-sparsity conventions**
     (`colorable_of_isLocallySparse`, `chromaticNumber_le_of_isLocallySparse`,
     `chromaticNumber_le_quadratic_of_isLocallySparse`, `colorable_of_isLocallySparseSq`,
     `chromaticNumber_le_of_isLocallySparseSq`): for every $\iota > 0$, there exists $\Delta_0(\iota) \ge 16$
     (independent of $\sigma$) such that every finite simple graph $G$ with $\Delta(G) \ge \Delta_0(\iota)$
     satisfying either `IsLocallySparse G σ` or `IsLocallySparseSq G σ` ($\sigma \in [0, 1]$) satisfies
     $$\chi(G) \le \left\lceil \bigl(1 - \mathrm{prioSaving}(\sigma) + \iota\bigr)\Delta(G) \right\rceil \le \left\lceil \left(1 - \frac{\sigma}{2} + \frac{1}{3}\sigma^2 + \iota\right)\Delta(G) \right\rceil,$$
     and under `IsLocallySparse G σ` with $\sigma \in [0, 1 / 2]$,
     $$\chi(G) \le \left\lceil \left(1 - \frac{\sigma}{2} + \frac{431}{1512}\sigma^2 + \frac{1}{24}\sigma^3 + \iota\right)\Delta(G) \right\rceil.$$

## Module Structure

### Reusable Core Foundations (`TruthMines/Core/`)

- `TruthMines/Core/ProbabilisticCombinatorics/LovaszLocalLemma.lean`:
  coordinate-dependency framework (`DependsOnCoords`, `unifProb_and_eq_mul_of_disjoint`) and the
  general asymmetric and symmetric Lovász Local Lemma on finite product probability spaces
  (`unifProb_forall_not_pos_of_general_lll`, `unifProb_forall_not_pos_of_symmetric_lll`,
  `exists_avoiding_of_symmetric_lll`).
- `TruthMines/Core/ProbabilisticCombinatorics/Talagrand.lean`:
  Talagrand's convex-distance moment bound (`talagrand_convex_distance_mgf`) on finite product
  spaces `Π i : ι, Ω i` via two-point induction, together with asymmetric weighted
  upward-certificate tail concentration (`HasUpwardCertificates`, `unifProb_upward_product_le`,
  `unifProb_abs_sub_expect_ge_le_of_upwardCertificates`).
- `TruthMines/Core/ExtremalGraphTheory/AhlswedeKatona.lean`:
  the Ahlswede–Katona (1978) piecewise convex degree-square upper bound
  `sum_degree_sq_le_ahlswedeKatona`
  ($\sum_{v \in V} d_G(v)^2 \le \max(E^{3/2}, 2 n E - n^3 + (n^2 - E)^{3/2})$ for $n = |V|$ and
  $E = 2|E(G)|$, proved by 1-edge degree-majorization switching and exact duality induction).

### Project Modules (`TruthMines/ReedLocalSparsity/`)

- `Defs.lean`:
  both local-sparsity predicates `IsLocallySparse G σ` ($\le \frac{1}{2}(1 - \sigma)\Delta(\Delta - 1)$)
  and `IsLocallySparseSq G σ` ($\le \frac{1}{2}(1 - \sigma)\Delta^2$), the HJK reference curve
  `hjkSaving`, the Ahlswede–Katona density envelope `akDensityEnv`, the 3-branch priority saving
  function `prioSaving` (`cherryCancelBranch`, `reedBarrierBranch`, `hjkPlusBranch`), quadratic
  lower bounds `prioSaving_ge_half_sub_quadratic` and `prioSaving_ge_half_sub_431_1512_sq_on_half`,
  monotonicity `prioSaving_mono`, and global $1$-Lipschitz continuity `prioSaving_lipschitz` on
  $[0, 1]$.
- `PrioritySampler.lean`:
  discrete uniform priority-permutation list-coloring sampler over finite grids, regular
  no-outside-common-neighbor embedding (`exists_noOutsideCommonNeighbor_regular`), exact single-,
  pair-, and triple-survival probabilities (`single_vertex_inIndepSet_prob_eq`,
  `pair_inIndepSet_prob_ge`, `triple_inIndepSet_prob_le`), simplex triple-to-pair cancellation
  (`delta8_triple_to_pair_le`) with Ahlswede–Katona non-edge savings, and the uniform
  neighborhood-emptiness ratio theorem (`priority_indep_nhbd_ratio_le_uniform`).
- `IteratedNibble.lean`:
  scale-explicit local sparsity (`IsLocallySparseAt`), degree-regular supergraph embedding
  (`regSuperGraph_properties`), quasirandomness preservation (`isLocallySparseAt_induce_of_quasirandom`),
  single-step semi-random nibble via Talagrand concentration and the Lovász Local Lemma
  (`exists_nibble_step_of_isLocallySparseAt`), multi-round nibble iteration, and the $\sigma$-uniform
  main coloring theorems (`colorable_of_isLocallySparse`, `chromaticNumber_le_of_isLocallySparse`,
  `chromaticNumber_le_quadratic_of_isLocallySparse`, `colorable_of_isLocallySparseSq`,
  `chromaticNumber_le_of_isLocallySparseSq`).
- `Questions.lean`:
  registers the settled quadratic second-order advance (`LocalSparsityQuadraticSecondOrder`,
  `localSparsityQuadraticSecondOrder_proved`) and the open positive-small-$\sigma$ second-order
  coefficient question (`LocalSparsityOneEighthQuadraticCoefficient`) with `@[open_question]`.

## References

- R. Ahlswede and G. O. H. Katona, *Graphs with maximal number of adjacent pairs of edges*,
  Acta Math. Acad. Sci. Hungar. **32** (1978), 97–120.
- N. Alon, M. Krivelevich, and B. Sudakov, *Coloring graphs with sparse neighborhoods*,
  J. Combin. Theory Ser. B **77** (1999), 73–82.
- M. Bonamy, T. Perrett, and L. Postle, *Colouring graphs with sparse neighbourhoods: Bounds and
  applications*, J. Combin. Theory Ser. B **155** (2022), 278–317 (`arXiv:1810.06704`).
- E. Davies, R. J. Kang, F. Pirot, and J.-S. Sereni, *Graph structure via local occupancy*,
  `arXiv:2003.14361` (2020).
- E. Hurley, R. de Joannis de Verclos, and R. J. Kang, *An improved procedure for colouring graphs
  of bounded local density*, Adv. Comb. (2022), Paper No. 7 (`arXiv:2007.07874`).
- M. Molloy, *The list chromatic number of graphs with small clique number*, J. Combin. Theory
  Ser. B **134** (2019), 264–284.
- M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. Inst. Hautes Études Sci. **81** (1995), 73–205.
- A. Uyar, *A universal Reed colouring coefficient of $41/250$*, Zenodo `10.5281/zenodo.24852161`,
  December 2026.

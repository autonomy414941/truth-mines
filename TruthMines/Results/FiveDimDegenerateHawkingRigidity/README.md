# Smooth five-dimensional local degenerate-horizon rigidity

This package concerns smooth, stationary, five-dimensional vacuum Einstein
metrics (zero cosmological constant) on the native Gaussian-null shells in
[Statement.lean](Statement.lean). It has three distinct mathematical claims.
The geometric result is **local**, not an exterior classification or a
general black-hole uniqueness theorem.

## Exact scope

1. **Diophantine-free reslicing and jets.**
   `Claim.diophantine_free_five_dim_degenerate_horizon_reslicing_and_jets`
   constructs a genuine equivariant Gaussian-null reslicing for every
   irrational angular ratio under the stated unadapted mean-degenerate
   horizon hypotheses. It derives affine horizon normalization, full
   intrinsic two-torus invariance of the section metric and twist, and
   all-order ambient Killing jets. No twist bound is imposed here.
2. **Off-horizon rigidity under strict subcritical twist.**
   `Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity`
   assumes the existence of the specified adapted reslicing satisfying
   the strict native lapse–twist inequality. The conclusion is on the
   **original unadapted metric**: a two-sided stationary-invariant open
   collar with a degenerate Killing horizon, its null Killing generator,
   and two commuting, effective, periodic Killing flows with faithful
   torus action. There is no Diophantine exponent, real analyticity, or
   positive-cosmological-constant graph condition.
3. **Scalar local continuation threshold.**
   `Claim.sharp_twist_ratio_degenerate_horizon_unique_continuation_dichotomy`
   concerns the particular doubly characteristic scalar operator with
   radial leading coefficients and two angular variables in Statement.
   Its subcritical theorem covers **every irrational** angular ratio
   and arbitrary smooth periodic lower-order coefficients. Its
   supercritical theorem constructs real smooth flat counterexamples
   on some positive local radius for **every** supercritical model.
   Its critical theorem constructs **one** critical model with such a
   counterexample for each nonzero angular pair. It does not assert
   failure for every critical model, nor uniqueness for rational
   subcritical slopes.

The irrational hypothesis limits the range of the geometric statements.
In particular, the physical asymptotically normalized extremal
Myers–Perry family with equal angular velocities is outside that range.
The strict twist condition also rules out a vanishing stationary angular
generator on the section; no claim is made to cover the supercritical
extremal black-ring regime. The explicit Ricci-flat near-horizon
Myers–Perry realization with angular pair `(1, sqrt 2)` in
`ExtremalMyersPerryWitness5.lean` (declaration
`claim2_premises_nonempty`) demonstrates joint satisfiability, not
asymptotically flat black-hole coverage. The scalar counterexamples are
not vacuum Einstein metrics and do not refute geometric Hawking
rigidity outside the subcritical regime.

## Proof structure

### Reslicing and intrinsic jets

- The reslicing development proves genuine smooth cohomological
  primitives over the compact section, including the collapsed axes.
  The second primitive uses the closed image of the native Hessian
  system and angular averaging (`ReslicingSecondPrimitive5.lean`);
  neither primitive is obtained by assuming that an arbitrary
  small-divisor Fourier series converges.
- `ReslicingFrontPoint5.lean` constructs the affine clock chart, then the
  geodesic tube and equivariant orbit chart produce a genuine invertible
  reslicing preserving the prescribed generator. The full horizon
  invariance and vacuum jet induction terminate in
  `TransverseKillingDriftReslicing5.lean`.

### Native coupled wave–transport continuation

- `GivenAffineReslicing5.lean`, `MeridianShearClosure5.lean` and
  `BoostMetricQuotients5.lean` retain the actual subcritical reslicing
  and construct a smooth two-circle-equivariant meridian shear,
  including the collapsed axes, and the smooth calibrated metric
  quotients. The smaller domains and strict inequality are carried
  through these operations, rather than assumed anew.
- `StationaryIKPreparation5.lean` constructs the auxiliary
  antisymmetric tensor and radial transport data in the true vacuum
  stationary chart. The mixed Ionescu–Klainerman modified curvature
  and deformation fields, including their radial/first covariant
  derivatives, satisfy the literal five-dimensional wave and
  transport equations. `NativeIKFrameWave5.lean`,
  `NativeIKTransportOrdinary5.lean` and the native stationary boost
  bounds transfer their full contractions, not just scalar models,
  to the moving frame and reference derivatives.
- The strict twist inequality supplies a quantitative multiplier
  coercivity on the compact horizon and its sufficiently small collar
  (`NativeHorizonRellichCoercivity5.lean` and subsequent native
  integrated estimates). The capped weight permits arbitrarily large
  frequencies selected by the actual irrational record-jump
  arithmetic. Its near-horizon angular control is on the full
  tensor bundle, with all four slots and true measure. The retained
  orbit mean is controlled by the **actual** deformation-curvature
  correction, not discarded. `NativePreparedIKCapArith5.lean`
  supplies the integrated cap bound with an arbitrarily small
  derivative/mass coefficient and a mean coefficient independent of
  that choice; the separate radial deformation transport controls
  the latter.
- The continuation proof works with finite regularity of the capped
  phase, smooth radial cutoffs, true signed log density and
  compact supports. `NativeLimitVanishing5.lean` removes the inner
  cutoff at fixed phase parameter using all-order decay, then uses
  the arbitrarily large admissible parameters to deduce zero energy
  on a strictly smaller signed collar. The fully instantiated
  analytic conclusion is `nativePreparedIK_field_vanishes5`.
- `NativePreparedIKKilling5.lean` turns zero field energy into the
  literal mixed deformation tensor zero, inverts the frame, and
  deduces the metric Killing identity by the symmetric deformation
  formula. Time invariance and the horizon jets include the whole
  collar. `NativeHawkingShearExit5.lean` then undoes the angular shear.
  `NativeHawkingClaim2Packaging5.lean` applies the already verified
  original-spacetime pushforward and the faithful torus-flow
  packaging. Thus the output is not a Killing field only for a
  near-horizon limit or a rescaled coordinate model.

### Scalar threshold

The independent scalar theorem joins
`RecordMinimizerSaturatedCarleman3.lean`
(`subcritical_model_unique_continuation3`) with the
`BackwardRiccati*` construction, terminating in
`BackwardRiccatiNodalCounterexample3.lean`. The subcritical proof
uses an admissible sequence of capped phases, localizes and absorbs
general smooth periodic lower-order terms, and removes both cutoffs.
The other two branches construct real Fourier-mode chains, with
backward Riccati estimates and smooth repair of nodal transitions;
the potential is shown smooth at the zeros and flat at the
degenerate boundary. Nontriviality is proved arbitrarily near that
boundary. This is a threshold for the specified singular operator,
not an equivalence between twist and nonlinear geometric rigidity.

## Literature and mathematical delta

- S. Hollands and A. Ishibashi, *Commun. Math. Phys.* **291**
  (2009), 403–441, [arXiv:0809.2659](https://arxiv.org/abs/0809.2659),
  Lemma 1, equations (19)–(30), Theorems 1–2 and §4: the higher
  dimensional extremal rigidity argument uses a Diophantine
  condition and analyticity. The open issue there is whether
  the restriction on angular velocities is intrinsic or an
  artifact of the construction. Claims 1 and 2 address those
  restrictions in the precise local irrational five-dimensional
  regime above, with strict subcriticality only for the second claim.
- A. Ionescu and S. Klainerman, *J. Amer. Math. Soc.* **26**
  (2013), [arXiv:1108.3575](https://arxiv.org/abs/1108.3575),
  Definition 2.3 and Lemmas 2.6–2.8: the modified-curvature
  coupled system is classical. The new analytic input here is
  continuation at the doubly characteristic zero-gravity collar
  with irrational torus frequencies and general strict
  subcritical twist, not the invention of that system. The smooth
  bifurcate-horizon result of Alexakis–Ionescu–Klainerman
  [arXiv:0902.1173](https://arxiv.org/abs/0902.1173) and
  nonzero-surface-gravity Cauchy-horizon results of Petersen and
  Petersen–Rácz [arXiv:1802.10057](https://arxiv.org/abs/1802.10057),
  [arXiv:1809.02580](https://arxiv.org/abs/1809.02580) do not
  establish this degenerate collar theorem. More recent preprints by
  Alexakis [arXiv:2612.32747](https://arxiv.org/abs/2612.32747), Radu
  [arXiv:2609.23872v3](https://arxiv.org/abs/2609.23872v3), and
  Huang–Li–Li–Zhu [arXiv:2611.16853](https://arxiv.org/abs/2611.16853)
  concern nondegenerate four-dimensional exterior rigidity or Kerr
  uniqueness, not the present irrational five-dimensional degenerate
  collar.
- R. A. Hounnonkpe and E. Minguzzi,
  [arXiv:2506.20004v3](https://arxiv.org/abs/2506.20004v3),
  Theorem 1.4 (and Theorem 4.4 for isometric flow), prove
  constant surface gravity and affine normalization in
  the complete-generator compact case under the null energy
  condition. A. Colling [arXiv:2512.10200v2](https://arxiv.org/abs/2512.10200v2)
  and W. Kamiński–A. Szereszewski
  [arXiv:2608.30759v1](https://arxiv.org/abs/2608.30759v1)
  establish intrinsic or near-horizon rigidity. These are
  distinguished from constructing the particular equivariant
  reslicing and extending its Killing field in the original metric.
  Y. Zhou [arXiv:2611.11495v2](https://arxiv.org/abs/2611.11495v2),
  Theorem 1.1, treats smooth finite determination at an already
  Killing degenerate horizon under the spacelike-graph condition
  (2.3), which forces a positive cosmological constant by the
  calculation following (2.4). This differs from the present
  original-stationary-field input at zero cosmological constant.
- The four-dimensional counterpart, T. Tanaka,
  *Smooth Hawking Local Rigidity at a Rotating Mean-Degenerate
  Horizon in Four-Dimensional Vacuum*, [Hexagon 2612.07325v1](https://hexagonmath.org/2612.07325v1)
  (24 December 2026), Theorems 1.3–1.4, reports a checked Lean
  formalization at commit `e7c02a210be88ba1a06b2aa71027ad1eb7e04066`.
  Its single-circle logarithmic Carleman estimate and tensor
  orbit-average cancellation directly overlap the motivating methods
  here. The 4D theorem concerns a two-sphere section and one angular
  frequency. It does not imply the present coupled two-torus proof
  with arbitrarily small irrational frequency combinations or the
  scalar subcritical/supercritical/critical threshold.
- For Claim 3, the real-valued gauge repair and noncharacteristic
  examples of Liao–Lü–Zhang–Zheng, Lemma 3.4 and Proposition 4.1
  [arXiv:2610.25327v3](https://arxiv.org/html/2610.25327v3),
  complement the classical Meshkov and Alinhac–Baouendi
  counterexamples. The delta here is the threshold tied to the
  singular degenerate principal symbol, the irrational
  subcritical continuation with arbitrary lower-order terms, and
  the real local flat counterexamples quantified above.
  Related repository packages are
  [four-dimensional smooth local rigidity](../RotatingDegenerateHawkingRigidity/README.md)
  and [SharpWaveThreshold](../SharpWaveThreshold/README.md).
  Those do not supply the specified five-dimensional coupled
  theorem or this scalar model's full threshold.

The closest cited primary source sections and topic-scoped searches
for smooth five-dimensional degenerate rigidity and singular
irrational-torus continuation were revisited on 2026-12-28. The
earlier specification received read-only feedback; this is not
independent verification of the completed proof. No matching general local five-dimensional theorem with these
hypotheses was identified in that scope. The searches
are not exhaustive across every registry, personal proof
repository or recent unpublished work.

## Verification

The public specifications are transparent definitions in `Statement.lean`.
`Solution.lean` is the only module exporting the three headline theorem
names, each with the exact corresponding `Claim.*` constant as its type.
At the complete author assembly, the scoped build of `Solution.lean`
passed (3,558 Lake jobs), with zero warnings or unproved holes. The
repository's compiled declaration audit verified all three exact
claim types; each has only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. Final integration against main `a1c2c53055525e861529800a22d894b98f7b773b`
selected all 345 Lean modules (345 reached by the Solution import graph;
no orphan or missing module). The complete build passed 3,559 jobs,
with no warnings. The compiled audit passed all 345 files and all
3,150 declaration axiom reports, with no missing reports, disallowed
axioms, or errors; the union of reported axioms is exactly the three
standard axioms above. The witness declarations
`claim2_premises_nonempty`,
`extremalMyersPerryCollar_subcriticalTwist_one_sqrt_two`, and
`satisfiesEinsteinVacuum5_nhempMetric5` were individually included in
that audit. All three Solution types are the exact frozen Claim
constants, with no external claim dependencies. The static submission
check also passed with zero errors or warnings. The verified Lean
source tree is unchanged from commit
`f8f9909a7ce35ef544b3efb23d3d0fc3cc200c14`, including the frozen
Statement (blob `c4e513bc2997bb6cbc601846abcfb541d536665b`). The author build does not substitute for independent review
of statement fidelity or novelty.

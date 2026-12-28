# Smooth five-dimensional local degenerate-horizon rigidity in prescribed torus shells

This package concerns smooth, stationary, five-dimensional vacuum Einstein
metrics (zero cosmological constant) on the native Gaussian-null shells in
[Statement.lean](Statement.lean). It has three distinct mathematical claims.
The geometric result is **local**, not an exterior classification or a
general black-hole uniqueness theorem.

## Exact scope

The entry is a **prescribed equivariant Gaussian-null normal form**,
not an arbitrary abstract stationary horizon. The structure
`CompactT2HorizonShell3` assumes a tubular shell in Euclidean
four-space, an invariant signed-distance coordinate, smooth meridian
data and the standard linear two-circle action (the documented shell
models are the three-sphere and circle times two-sphere; the latter
is intended but has no explicit shell instance or vacuum witness in
the current package).
`FiveDimUnadaptedDegenerateHorizonData` assumes the global product
collar, its Gaussian-null gauge, the combined stationary Killing
field `T = ∂_u + Ω₁ Z₁ + Ω₂ Z₂`, vacuum and the vanishing of the
**entire** tangential metric derivative in the horizon generator
direction (zero expansion and shear, not merely trace zero).
This last field is an explicit premise, not a result of this
package. Hollands–Ishibashi derive the corresponding zero-shear
condition in their geometric setup from the Raychaudhuri equation;
the frozen model starts after that step. No abstract horizon-to-shell
reduction, lens-space or general quotient extension, or
assumption-minimal claim is made. The prescribed angular actions are
diffeomorphisms, not assumed to be isometries separately off the
horizon. The second theorem produces the Killing fields obtained
by pushing forward the rotations of an adapted chart and conjugating
their flows, rather than asserting that the original coordinate
rotations are Killing. In particular the existence of an affine
reslicing from Claim 1 does not guarantee its subcriticality.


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
   concerns the particular characteristic scalar operator with
   **quadratically vanishing radial second-derivative coefficient**
   and two angular variables in Statement (not a double characteristic
   in the usual principal-symbol sense).
   Its subcritical theorem covers **every irrational** angular ratio
   and arbitrary smooth periodic lower-order coefficients of the
   exact form `V₀ r ∂ᵣ + V₁ ∂φ₁ + V₂ ∂φ₂ + W`, retaining the
   factor r in the radial perturbation. Its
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
generator on the section. The package does not establish applicability
to a full asymptotically flat black-ring family, boosted Kerr string
family, or arbitrary-spin Myers–Perry family. In particular, HI's
irrational black-ring branch motivates the problem but its purported
supercritical twist value in the old comments is not proved here;
Claim 2 must **not** be advertised as establishing that example.
Claim 1 imposes no twist restriction and applies to data satisfying
the specified shell normal form. No subcritical irrational
non-near-horizon vacuum family has been verified by this package.
It does not derive the normal form or subcriticality for the above
families. The explicit
Ricci-flat **equal-spin near-horizon** Myers–Perry realization with
angular pair `(1, sqrt 2)` in `ExtremalMyersPerryWitness5.lean`
(declaration `claim2_premises_nonempty`) demonstrates joint
satisfiability, not coverage of a previously unproved non-axisymmetric
solution: the example already has the indicated Killing symmetries.
The earlier declaration
`extremalMyersPerryCollar_hawking_rigidity_conclusion` gives a rational
one-circle alternative and conditional two-circle conclusions; it
does not by itself state every commutation/faithfulness clause of
Claim 2. The full conclusion for the joint premise witness follows
by applying the separately proved Claim 2. The explicit other
parameter example `(1, 10 + sqrt 2)` proves failure of the twist
predicate in the displayed chart; it does not rule out every possible
adapted reslicing. The scalar counterexamples are not vacuum Einstein
metrics and do not refute geometric Hawking rigidity outside the
subcritical regime.

### Geometric meaning and limitations of the twist condition

In an adapted Gaussian-null chart, write K for the null generator
and s for the prescribed stationary angular vector. With the sign
convention in Statement (the twist is the negative radial derivative
of the mixed component), the leading coefficients are
`g(K,K) = r² F₂ + O(r³)`, `g(K,s) = -r β(s) + O(r²)`,
`g(s,s) = γ(s,s) + O(r)`. Hence the Gram determinant of this plane is
`r² (F₂ γ(s,s) - β(s)²) + O(r³)`. The strict native predicate is
precisely negativity of this leading coefficient, giving a
Lorentzian plane just off the horizon. The theorem requires a
subcritical adapted reslicing; no invariance under every possible
reslicing is asserted or needed.

**Correction to the originally reviewed descriptive comments
(not to the formal claims).** The interval `5 - 2 sqrt 6 < Ω₂/Ω₁ <
5 + 2 sqrt 6` must not be advertised as uniform in unequal
Myers–Perry spins. The actual formal witness checks the two
particular pairs above in its equal-spin near-horizon model, not
that whole parameter interval. For example, the standard adapted
chart of the unequal-spin near-horizon solution in
[Kunduri–Lucietti, arXiv:0806.2051, Eqs. (22), (209)–(211)](https://arxiv.org/html/0806.2051)
gives the following paper-level check at a=4, b=1,
sin²θ=1/10 and cosmological constant zero: Γ=37/50,
A₀=-4/25, k=(1/25,4/25), and the two-angle metric matrix is
`[[82,18],[18,207]]/37`. In the standard Gaussian-null radius,
`F₂=(A₀ Γ+γ(k,k))/Γ²=3200/37³` and
`β(s)=-γ(k,s)/Γ`. For s=(1,sqrt 2/12),
`β(s)²-F₂ γ(s,s)=(2088 sqrt 2-3702)/37³<0` despite the slope
lying inside the advertised interval. This calculation illustrates
failure in that chart, not nonexistence of a different subcritical
reslicing. It is not an additional Lean headline. The original reviewed Statement's other descriptive coverage
numbers for Kerr strings and black rings were not verified
applicability statements of this package. With the owner's
approval its comments have now been corrected, including the
"assumption-minimal" description and double-characteristic
terminology. The three reviewed mathematical types and all
non-comment source text are unchanged.

## Proof structure

### Reslicing and intrinsic jets

- The reslicing development proves genuine smooth cohomological
  primitives over the compact section, including the collapsed axes.
  Hollands–Ishibashi already solve their equation (19) for affine
  normalization using elliptic regularity without a Diophantine
  bound. The essential new step is their equation (22) for the
  new time coordinate, `L_s ũ = 1 - exp(-F)`. In the given shell
  `exists_native_secondPrimitive` in
  `ReslicingSecondPrimitive5.lean` proves the exact section drift
  equation `ambientDrift Ω₁ Ω₂ w = 1 - radialConstantA S g`.
  It uses the full native Hessian system, angular averaging, a
  normalized closed-range argument and smoothness of the limit,
  rather than dividing an arbitrary zero-mean Fourier series by
  angular frequencies. This argument is for the actual geometric
  source, not surjectivity on all smooth zero-mean functions.
- `ReslicingFrontPoint5.lean` constructs the affine clock chart, then the
  geodesic tube and equivariant orbit chart produce a genuine invertible
  reslicing preserving the prescribed generator. The full horizon
  invariance and vacuum jet induction terminate in
  `TransverseKillingDriftReslicing5.lean`. The prior smooth all-order
  jet argument once an affine reslicing exists is due to
  Hollands–Ishibashi (Eq. (11) and §2). Claim 1 removes the
  second-primitive arithmetic restriction within the prescribed
  shell; Claim 2 extends the resulting jets to a neighborhood.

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
- **Quantitative dependency order.** In
  `nativePreparedIK_carleman_estimates5` choose the strict
  subcritical lower-bound constants b, δ, c from
  `nativeCappedReferenceRellich_lower4`, and fix the actual
  curvature-dependent mean coefficient Cmean and source coefficient
  Csrc from `nativePreparedIK_cap_estimate5` and
  `nativeWeightedIK_sources_uniform4`. Then
  `nativeWeightedIK_integral_absorb5` chooses ε>0, a rate floor L
  and the uniform absorption constant. Choose the outer radius
  using the minimum of the three cap/source/Rellich radii;
  `nativeLimit_outer_small_radius_exists5` and
  `nativeCappedRate_large_floor5` ensure its cutoff-band support and
  uniform rate floor. The arithmetic cap provides η and arbitrarily
  large τ. These choices are independent of the inner cutoff
  location N. The integrated Rellich, curvature wave, all six
  weighted transport equations, separate B equation, and angular
  mean estimate are combined in
  `nativeWeightedIK_cutoff_energy5`; the true transition-band
  remainder is bounded in `nativeWeightedRemainder_integral_le4`.
  No isolated angular absolute-value estimate substitutes for the
  coupled system.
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

### Core reuse and coordinate interfaces

The frozen definitions `pderiv5`, `christoffel5`, `riemann5`,
and `ricci5` are direct specializations of Core
`Coordinate.partialAlong`, `Coordinate.christoffel`,
`Coordinate.riemann`, and `Coordinate.ricci`.
In `IKMetricDeformation5.lean`, the determinant/inverse and
connection smoothness, partial symmetry, Christoffel symmetry and
lowered-connection formula are exact applications of
`Coordinate.smooth_det`, `smooth_inv`, `smooth_christoffel`,
`partial_symm`, `christoffel_symm` and `lower_christoffel`.
The local metric-compatibility identity
`covDerivSym2_5_metric_eq_zero` in
`IKVacuumCurvatureWave5.lean` combines that lowered-connection
formula and partial symmetry to express the result in the
literal (0,2)-component covariant derivative used here.
The actual native component wave proof specializes the repository's
MIT-licensed four-dimensional derivation (see the module header)
to rank-five fields. The abstract Core curvature-symmetry and
divergence interfaces use manifold tangent-bundle
`CovariantDerivative`, multilinear fields and traces; the Core
`CurvatureWaveAlgebra` weighted endomorphism contraction is not
itself the explicit full mixed-index coordinate IK wave and
transport formula. Connecting all those abstract definitions to
the literal finite-coordinate derivative, inverse-metric
pair-contractions and higher mixed slots used by this package
would require a separate exact comparison. We retain the directly
used coordinate lemmas here and do not claim these classical
identities as independent new results. There is no parallel new
Core definition; the public Result statement uses existing
classical Coordinate primitives.

### Scalar threshold

The scalar theorem addresses a distinct continuation problem, motivated
by the known failure of scalar uniqueness at zero surface gravity.
Its principal symbol is
`a(r) r² ξᵣ² + 2 ξᵣ (Ω + r b(r)) · ξφ + ξφᵀ γInv(r) ξφ`.
At the horizon conormal (ξᵣ,ξφ)=(1,0), the ξφ derivative of
that symbol is 2Ω ≠ 0. Thus the conormal is simple, although the
radial coefficient vanishes quadratically. The radial lower-order
factor r is essential: the quadratic case of
[Petersen, arXiv:1903.09135v2, Example 1.14](https://arxiv.org/html/1903.09135v2)
already has the flat solution of a wave equation with an unweighted
radial first-order term. In the normalized model a=1, b=0, c₀=0,
the identity is r²u''=(1-2r)u' for u=exp(-1/r) on r>0
(extended by zero for r≤0), so (2r-1)∂ᵣ cancels the radial
operator. This term is not of the allowed form V₀ r∂ᵣ with smooth
V₀. The point is the threshold under the *weighted* lower-order
condition, not novelty of Petersen's quadratic radial counterexample.

The theorem joins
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
boundary. `criticalModel3` and `criticalModel3_twist` in
`BackwardRiccatiGap3.lean` supply the exact existential critical
family for each nonzero angular-velocity pair. Its transverse drift
is proportional to 1+r, so the squared ratio evaluated with the
radial coefficients is exactly one at r=0 and exceeds one for
r>0. This is the special boundary-critical member used in the proof;
there is no classification of every critical model. The subcritical
estimate is used in the native bundle development through
`CappedTorusEnergy5.lean`; the supercritical and critical branches
are separate scalar advances, not hypotheses of the geometric proof. This is a threshold for the specified singular operator,
not an equivalence between twist and nonlinear geometric rigidity.

## Literature and mathematical delta

- S. Hollands and A. Ishibashi, *Commun. Math. Phys.* **291**
  (2009), 403–441, [arXiv:0809.2659](https://arxiv.org/abs/0809.2659),
  §2 equations (19), (22)–(30), Lemma 1, Theorems 1–2 and §4:
  equation (19) already has a smooth solution by elliptic
  regularity, but the second reslicing equation (22) is solved
  using the Diophantine condition. Their smooth jet conclusion
  after reslicing is not new. The open issue in §4 is whether
  the arithmetic restriction is intrinsic. Claim 1 supplies
  the second primitive and all-order jets for every irrational
  slope in the stated shells. Claim 2 supplies the genuinely
  off-horizon conclusion without analyticity, with strict
  subcriticality and the explicit normal-form assumptions.
- A. Ionescu and S. Klainerman, *J. Amer. Math. Soc.* **26**
  (2013), [arXiv:1108.3575](https://arxiv.org/abs/1108.3575),
  Definition 2.3 and Lemmas 2.6–2.8: the modified-curvature
  coupled system is classical. The new analytic input here is
  continuation at the characteristic zero-gravity collar with
  quadratic radial degeneracy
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
  condition. This addresses the first affine-normalization aspect,
  not the second time-coordinate primitive (22) or the ambient
  Killing jets. A. Colling [arXiv:2512.10200v2](https://arxiv.org/abs/2512.10200v2)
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
- The distinct external result advanced by Claim 3 is the
  degenerate-boundary continuation obstruction exhibited by
  [Petersen, arXiv:1903.09135v2, Example 1.14](https://arxiv.org/html/1903.09135v2)
  for every radial power m≥2: in particular m=2 gives a quadratic
  radial coefficient and a nontrivial infinite-order-flat solution
  in the presence of an unweighted first-order radial term.
  [Petersen, arXiv:1802.10057, Counter Example 2.6](https://arxiv.org/html/1802.10057)
  separately treats fourth-order radial degeneration with a smooth
  nonflat zeroth-order potential. The advance here is a positive
  continuation theorem for quadratic radial degeneration with
  weighted radial lower-order terms and two irrational torus
  frequencies, a quantitative boundary twist threshold for that
  class, and real flat *zeroth-order* potential counterexamples
  beyond it. This supplies a precise restricted positive result
  and a matching universal-supercritical/existential-critical
  obstruction where the earlier examples only obstruct general
  continuation at zero surface gravity. They do not imply this
  threshold. Theorem 1.4 of
  [Guisset–Shao, arXiv:2308.03525](https://arxiv.org/html/2308.03525)
  constructs complex-valued flat solutions and potentials for a
  critically singular geometric wave operator with an eikonal
  phase and a caustic-free trapped-null-geodesic family
  (conditions (1.5)–(1.6)). It does not provide the present
  universal real periodic supercritical construction, the
  existential critical family for each angular pair, or a
  subcritical continuation theorem. No reduction from one class
  to the other is asserted.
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
check also passed with zero errors or warnings. Those complete first-round checks used the Lean source tree at
`f8f9909a7ce35ef544b3efb23d3d0fc3cc200c14`. The original reviewed
Statement blob was `c4e513bc2997bb6cbc601846abcfb541d536665b`.
After the explicitly authorized comment correction, its blob is
`cd785a01e88844216acdb45afc4b3a750f6fa5c9`; equality of every byte
outside nested comments (including whitespace and the entire
mathematical specification) was checked, and all other Lean
source blobs are unchanged. A complete second verification on
the corrected source at `a860dc553d2d9606bca4b44ad84d10ed2e67e2c9`
passed 3,559 build jobs without warnings, all 345/345 compiled
files and all 3,150/3,150 axiom reports (standard axioms only).
Comparing the two complete audit results gave exact equality for
every theorem name, theorem type, axiom report, expanded claim body,
expanded claim definition and external claim-dependency report
in all 345 files. In particular the three headline bodies and all
82 expanded definitions, as well as the witness types and axioms,
are unchanged. The later ordinary synchronization with main
`7e4f9154212e0ab1feaeb81d33d5d9666f0b0fed` incorporated the unrelated
MetricVoting migration. Its official target plan is exactly identical
to the plan already audited, all 355 local transitive import blobs
are byte-identical, and the Lean toolchain, configuration and
verification infrastructure are unchanged. The complete selected
3559-job build and static checks were repeated successfully against
that newer base; the identical compiled audit remains applicable. The author build does not substitute for independent review
of statement fidelity or novelty.

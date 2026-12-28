# Smooth five-dimensional local degenerate-horizon rigidity in prescribed torus shells

This package concerns smooth, stationary, five-dimensional vacuum Einstein
metrics (zero cosmological constant) on the native Gaussian-null shells in
[Statement.lean](Statement.lean). It has two distinct mathematical claims (Claims 2 and 3 of the archived three-claim specification).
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
horizon. The geometric theorem produces the Killing fields obtained
by pushing forward the rotations of an adapted chart and conjugating
their flows, rather than asserting that the original coordinate
rotations are Killing. In particular, the prior existence of affine reslicing does not guarantee its subcriticality.


**Original Claim 2 — Off-horizon rigidity under strict subcritical twist.**
   `Claim.smooth_five_dim_subcritical_twist_degenerate_hawking_rigidity`
   assumes the existence of the specified adapted reslicing satisfying
   the strict native lapse–twist inequality. The conclusion is on the
   **original unadapted metric**: a two-sided stationary-invariant open
   collar with a degenerate Killing horizon, its null Killing generator,
   and two commuting, effective, periodic Killing flows with faithful
   torus action. There is no Diophantine exponent, real analyticity, or
   positive-cosmological-constant graph condition.
**Original Claim 3 — Scalar local continuation threshold.**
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

The irrational hypothesis limits the range of the geometric statement.
In fact, the whole regular, asymptotically normalized extremal
five-dimensional Myers–Perry family with two nonzero spins is outside
that range: the standard horizon angular velocities are
Ωₐ=a/(r₊²+a²), Ωᵦ=b/(r₊²+b²), and extremality gives r₊²=|ab|
([arXiv:1310.5716, Appendix C](https://arxiv.org/pdf/1310.5716#page=31)).
Consequently |Ωₐ|=|Ωᵦ| for both spins nonzero and their slope is ±1.
This is a paper-level substitution into the usual physical family,
not an additional formal claim.
The strict twist condition also rules out a vanishing stationary angular
generator on the section. The package does not establish applicability
to a full asymptotically flat black-ring family, boosted Kerr string
family, or arbitrary-spin Myers–Perry family. In particular, HI's
irrational black-ring branch motivates the problem but its purported
supercritical twist value in the old comments is not proved here;
Claim 2 must **not** be advertised as establishing that example.
No subcritical irrational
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
terminology. These earlier documentary corrections left all mathematical types unchanged. The two submitted mathematical types are exactly the corresponding types of the archived three-claim specification; the first headline is omitted on external-priority grounds, not modified into another theorem.

## Proof structure

### Intrinsic jets in the given affine reslicing

The geometric headline requires the actual subcritical adapted reslicing
as a premise; it does not prove the existence of a subcritical chart.
The Hessian, angular averaging, and intrinsic tensor identities give
the full torus invariance, including the collapsed axes.
The affine specialization in `AffineHorizonJetData5.lean`
uses the genuine intrinsic section metric/twist, and
`HorizonJetInduction5.lean` gives the true ambient Killing jets.
The smooth jet theorem after affine reslicing is due to
Hollands–Ishibashi (Eq. (11) and §2).
For the recent removal of the arithmetic obstruction in the smooth
second reslicing primitive and jet construction, see the PC-3475
comparison below; that earlier settled component is not a headline
in this submission.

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

### Short geometric proof map

1. `affineInput_jet_data` (`GivenAffineReslicing5.lean`) and
   `jet_data_of_affine` supply the intrinsic horizon tensors and all-order jet input
   in the given affine chart, with irrationality used for full torus invariance.
2. `NativeHawkingClaim2Packaging5.lean` constructs and propagates the adapted
   meridian shear, strict twist and stationary preparation on smaller collars.
3. `nativeIKFrameWave_eq5` and the native curvature bounds identify the genuine
   wave equation in the stationary moving frame.
4. `nativeIKTransport_ordinary_energy_le5` and
   `nativeStationaryBoost_uniform_transport_coefficients5` control all six
   weighted transport equations; `nativeIKTransport_ordinary_B_energy_le5`
   controls the separate deformation equation without paying the curvature term.
5. `nativeHorizonRellichCoercivity5` uses the strict subcritical condition to
   select the compact-section multiplier constants and positive lower bound.
6. `nativePreparedIK_cap_estimate5` first fixes the curvature-dependent mean
   coefficient independently of the small derivative/mass absorption coefficient,
   then supplies an unbounded sequence of admissible cap parameters using
   the irrational arithmetic. The orbit zero mode is controlled by the real B field.
7. `nativeWeightedIK_cutoff_energy5` and `nativePreparedIK_carleman_estimates5`
   combine the Rellich, wave, transport, zero-mode and cutoff estimates with
   uniform constants.
8. `nativeLimit_energy_vanishes5` removes the inner cutoff at fixed parameter
   using the all-order smooth horizon flatness, then sends the phase parameter
   to infinity on smaller positive-radius test bands.
9. `nativePreparedIK_field_vanishes5` instantiates vanishing of the physical
   deformation and curvature data; the exact stationary Killing and
   shear inverse steps in `NativePreparedIKKilling5.lean` and
   `NativeHawkingShearExit5.lean` remove the auxiliary frames.
10. `nativeHawking_claim2_of_vanishing5` takes the true vanishing theorem and
    yields the exact original-metric collar and all faithful torus-flow conclusions;
    `Solution.lean` applies it directly.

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

The initial proof included an independent affine-clock existence
construction. Its mathematical substance overlaps the prior PC-3475
result and is no longer a submitted headline. The complete earlier
proof is preserved separately. In response to review, this package
now omits the old second-primitive, affine-clock, geodesic-tube,
orbit-chart, and quotient-twist construction. A transitive analysis
of the compiled theorem proof bodies and types, rooted at both
headlines and the explicit witness module, guided removal of the
unused modules and declarations. The shared geometric material
needed in the actual given-chart proof is retained in modules
named for its content: `ReslicingRetractionDrift5.lean`
(`retractSection_drift`), `ReslicingRetractionJet5.lean`,
`ReslicingStationaryQuotient5.lean`,
`ReslicingStationaryFlowDifferential5.lean`,
`ReslicingMetricPair5.lean` (`metricPair_smooth`),
`ReslicingRadialCovector5.lean` (`radialCovector5` and its
evaluation), and `ReslicingPullbackVacuum5.lean`
(`bilinForm5_pullback` and actual pullback). Intrinsic section
tensor invariance and the first normalization used by the affine
jet input remain. The shared theorem and definition statements
and their existing proofs, the two headline specifications and
the complete witness are not weakened or changed by this cleanup.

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

The model isolates the transverse part of the degenerate rotating-horizon
principal symbol. At positive r, write t=log r, so r²∂ᵣ²=∂ₜ²−∂ₜ.
On the real angular covectors proportional to e=(-Ω₂, Ω₁), the singular
mixed term e⁻ᵗΩ·ξφ drops out. The remaining two-dimensional principal
quadratic form at the boundary is
`a(0) ξₜ² + 2 (b(0)·e) ξₜ λ + (eᵀ γInv(0) e) λ²`.
Its determinant is `a(0)(eᵀ γInv(0) e) − (b(0)·e)²`.
Thus the twist threshold is motivated by a canonical transverse
symbol transition, rather than by a freely selected lower-order
parameter. For irrational Ω the transverse *real* direction is not
an exact nonzero integer Fourier direction. This is why both the
subcritical arithmetic analysis and the rounded integer modes in
the counterexample have to control near-resonances. It does not
derive an equivalence between the model and every geometric horizon.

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
boundary. The known noncharacteristic annular counterexamples
motivate this mechanism but do not by themselves establish the
needed uniform control for the specified variable radial
coefficient functions, rounded periodic frequencies and degenerate
boundary. The construction here obtains a genuine mode chain for
every supercritical coefficient set
(`supercritical_native_chain`), uses `patchGood_exact` for the
real nodal repair, `patchW_small_symbol` and
`assembled_all_jets` for derivative estimates across every transition
and throughout the infinite chain, then applies
`smooth_flat_zero_extension` and `exists_flat_real_counterexample`
to obtain an actual smooth real potential and solution, identically
zero for r≤0 and nonzero arbitrarily close to the boundary.
Summing local annular examples without those global matching and
all-order uniform estimates would not prove this exact quantified
statement. We do not claim that other methods could never be adapted
to do so. `criticalModel3` and `criticalModel3_twist` in
`BackwardRiccatiGap3.lean` supply the exact existential critical
family for each nonzero angular-velocity pair. Its transverse drift
is proportional to 1+r, so the squared ratio evaluated with the
radial coefficients is exactly one at r=0 and exceeds one for
r>0. This is the special boundary-critical member used in the proof;
there is no classification of every critical model. The geometric proof reuses the capped Fourier and irrational-arithmetic
estimates (including the explicit zero mode) through
`CappedTorusEnergy5.lean`, not the complete scalar unique-continuation
headline. The scalar continuation theorem and the supercritical and
critical branches are assembled independently in
`BackwardRiccatiNodalCounterexample3.lean`; none is a hypothesis
of the geometric proof. This is a threshold for the specified singular operator,
not an equivalence between twist and nonlinear geometric rigidity.

## Literature and mathematical delta

- S. Hollands and A. Ishibashi, *Commun. Math. Phys.* **291**
  (2009), 443–471 ([author publication record](https://orca.cardiff.ac.uk/id/eprint/13176/)), [arXiv:0809.2659](https://arxiv.org/abs/0809.2659),
  §2 equations (19), (22)–(30), Lemma 1, Theorems 1–2 and §4:
  equation (19) already has a smooth solution by elliptic
  regularity, but the second reslicing equation (22) is solved
  using the Diophantine condition. Their smooth jet conclusion
  after reslicing is not new. The open issue in §4 is whether
  the arithmetic restriction is intrinsic. The work below credits
  the earlier smooth second-primitive proof; the geometric headline
  supplies the genuinely off-horizon conclusion without analyticity,
  with strict subcriticality and the explicit normal-form assumptions.
- B. Chen, *An elliptic equation for the affine cuts of a rotating
  degenerate horizon*, Physics Commons PC-3475,
  [pinned manuscript, §§2–5](https://github.com/bochencs/pc3475-degenerate-horizon-rotational-rigidity/blob/e28ff75d722f29d27e3a65f8922fe58a72f7214a/PROOF.md)
  (19 December 2026), with public review
  [#2502](https://github.com/OpenRSI-Foundation/physics-commons/issues/2502)
  and [#2509](https://github.com/OpenRSI-Foundation/physics-commons/issues/2509),
  supplies an earlier smooth solution of the second cohomological
  equation and the all-order horizon jet argument. The paper's global
  headline assumes real analyticity and asymptotic flatness, but its
  local §§2–5 use the smooth compact section with isometric drift,
  the mean-zero normalization and zero shear that are premises of
  our prescribed stationary normal form. In §3, the trace of the
  weighted vacuum equation produces the commuting elliptic operator
  `B = Δ + 2 W · D`. Its constant kernel and index-zero range
  yield a smooth `v` with `Bv = Q + c`; the normalized primitive
  `U = Av − v` solves the second drift equation. Sections 4–5
  give the affine synchronization and all-order jets. Compactness
  and stationary equivariance supply a uniform local collar in the
  prescribed shell. This earlier argument covers the mathematical
  substance of our archived affine-reslicing-and-jets headline.
  The full three-claim checked proof is therefore retained as research
  history, not offered as three new external results. The external
  manuscript has two checked abstract algebraic lemmas but not a
  full machine-checked geometric theorem; the comparison above is
  to its explicit mathematical proof.
  Its passage from vanishing jets to the actual metric in §6 uses
  analyticity. It does not imply the present smooth off-horizon
  original-metric theorem under the strict native twist assumption,
  nor the scalar threshold/counterexamples. Those two claims are
  the distinct submitted advances.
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
independent verification of the completed proof. No matching smooth off-horizon local five-dimensional theorem with these
hypotheses, or exact scalar threshold, was identified in that scope.
The overlapping smooth primitive and jet argument is credited explicitly above.
The PC-3475 repository and its public review issues were rechecked
on 28 December; the repository still ends at its 19 December proof
commit and no smooth follow-up was identified in that scope. The searches
are not exhaustive across every registry, personal proof
repository or recent unpublished work.

## Verification

`Solution.lean` proves the two exact public `Claim.*` definitions in
`Statement.lean`; there are no external claim dependencies. The full
three-claim archive with the previously settled affine construction
is preserved at commit `7918ca6395343fa2e1960313f9ff7ac9a44fee68`.
The new package contains only the two active results and their
supporting geometry. The earlier proof archive is not a claimed
third result or a substitute for verifying the present package.


The 28 December second Ready revision removes 42 wholly unused
modules and the withdrawn-claim declarations in 27 shared modules
(11 small shared modules renamed). A traversal of the actual compiled
types and proof bodies from both headline roots and the explicit
witness module has 407 starting entries and 4,417 distinct package
constants, both before and after the change. Every one of the
remaining 301 modules occurs in that dependency closure, including the
complete non-vacuity witness, and all 301 are reached by the Solution
import graph. The frozen Statement, Solution and witness source files
are byte-identical to the first Ready revision `c74312e318fa`.

The 301 scoped targets built successfully (3,515 jobs; no warnings
or errors) and all 301 passed the compiled-only axiom audit (2,737
reports, using only the standard axiom set). The two exact claim
bodies, types, axiom lists and 81 expanded reachable definitions,
the witness theorem types and axioms, and the empty external claim
dependency list agree exactly with the first Ready revision.
No unproved or externally assumed claim is used. The source revision
`4eccc0082288` contains the verified dependency cleanup.

The third Ready revision additionally audits each source-written declaration
against the actual compiled closure and retained source. It removes 92
unused declarations (including an obsolete conversion instance) across
40 files, including the separate non-Ricci-flatness positivity proof, the
alternative radial-gradient expansion, the former scalar/two-torus
Carleman alternatives, and their exclusive dependencies. The actual
Colling subcritical calibration and native cap estimates are retained.
The second revision's module-membership check alone was not evidence
that every declaration was used. After the declaration cleanup, the
entire compiled dependency graph is exactly the same: 407 starting
entries, the identical 4,417 package constants and dependency edges,
and all 301 modules. The only retained source-written declarations outside
this closure (apart from the protected headline, specification and witness
files) are 20 definitional simplification helpers explicitly used in
the retained source or required during elaboration: eleven coordinate
application lemmas, six transport contraction rewrites, the packed-tensor
and rotation application lemmas, and the radial-flow application simp
lemma (whose removal failed actual elaboration). Generated structure
projections, recursors and equation theorems are not independent results.

The 301 targets build successfully again (3,515 jobs, zero warnings/errors),
and all 301 pass the compiled-only kernel audit with 2,656 reports using
only the standard axioms. The two exact claims, 81 expanded definitions
and all witness theorem types and axioms remain unchanged. The three
protected source blobs remain byte-identical to the first Ready head.
The verified source revision is `76a1301962ab`.

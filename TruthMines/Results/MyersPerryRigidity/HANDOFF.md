# Myers–Perry rigidity: implementation handoff

**Work in progress, not a Result submission.** The public
`Claim.smoothRigidity` in Statement.lean is unchanged. It seeks an
effective global circle action on the open exterior of a sufficiently
close smooth stationary vacuum perturbation of each fixed rotating
subextremal 5D Myers–Perry member. It is not a classification, a
degenerate-horizon theorem, or an analyticity result. There is no
`Solution.lean`. The internal goals below have not been proved.

## Proven interfaces available to the next implementation

| Module | Exact public API and role |
| --- | --- |
| Statement | Frozen native Cartesian metric, derivatives, vacuum input, closeness and rotation claim. |
| VacuumBridge | `coords`, `coords_basis`, `partial_coords`, `christoffel_coords`, `ricci_coords`, `StationaryVacuum.toIK`: actual vacuum metric on the same chart, not a second geometric model. |
| Convexity | `radial_margin`, `strict_turn`, `uniform_shell`, `singular_block`, `singular_potential`, `absorb`, `inner_energy_zero`. The scalar `outer_timelike` belongs to the alternative Cauchy-development check. |
| ConvexityAudit | `mixed_hessian_bound`: correct uniform mixed term with independent M bound; `null_potential_expansion`: ring identity for the corrected logarithmic weight potential. Both are algebraic, not geometric estimates. |
| Continuation | `Gauge.transverseIdentities`, `Gauge.killing_of_B_zero`, and the precise one-sided/fuller-shell targets. |
| ContinuationIK | `Gauge.wave`, `Gauge.transport`, `Gauge.flatTensors`: direct applications of the existing, actual #1868 dimension-five IK equations. In particular transport ranges over all six `IKTransportEquation5` constructors; it incorporates the first-covariant-derivative equations. Flatness propagation requires independently established deformation and auxiliary jets. |
| ContinuationBounds | `Gauge.waveComponentBound`, `Gauge.transportComponentBound`: explicit pointwise contraction bounds on those actual PDE and transport components, with constants controlled by actual background data. No uniform compact-tube bound or cutoff inequality is assumed or proved here. |
| HandoffGoals | Exact *unproved* internal target definitions: `ReferenceVacuumGoal`, `UniformGeometryGoal`, `PeriodicCollar`, `TorusLiftGoal`, `GlobalRotationGoal`. None enters Statement's input. |

For the eventual compact-tube estimate, pick the fixed Cartesian basis
and scalar weight one in the transport theorem. In that case its
weight derivative is zero. The existing
`nativeIKTransport_ordinary_eq5` and
`nativeIKTransport_ordinary_energy_le5` from
NativeIKTransportOrdinaryPhysical5 and NativeIKTransportClosedBound5
supply the ordinary directional derivative and six-field energy
formula, once actual moving-frame connection and background bounds
are supplied. The latter is a generic theorem within the merged 5D
package; its other stationary boost lemmas are specific to the
degenerate torus chart and must not be assumed here. Expand the
covariant wave operator to separate scalar principal part using
`nativeTensorWave5`; bounded first-order terms in W and ∂W are then
accounted for. The desired compact-tube estimate is exactly, for the
same actual gauge and a single bound C independent of the fields,

    |box W| + |D b| ≤ C (|W| + |partial W| + |b|),

where D is the actual affine transport vector and
b=(B,Bdot,P,∇B,∇Bdot,∇P). The pointwise contraction theorems do
not themselves supply this entire scalar-principal-part estimate.

## Open proof graph

1. **Reference geometry**: prove `ReferenceVacuumGoal`, the literal
   Cartesian reference on all r>0. The exact polynomial audit
   `checks/reference.py` checks determinant, inverse, radial data and
   all 25 ordered Ricci entries on the free chart. Smooth Cartesian
   extension across axes, Lorentzian/spatial positivity, invariance
   and null boundary are arguments in Proof.md, not kernel-verified
   here. Use the inverse and Ricci comparison patterns in
   `ExtremalMyersPerryWitness5`, not its extremal parameter choice.
2. **Uniform geometry**: prove `UniformGeometryGoal` against the
   frozen tolerance. It returns positive horizon L⁰ and outward
   derivative of F, a point with g(T,T)>0, and strictLevel on the whole
   exterior. Separate the exact radial identity on the full stationary
   cotangent bundle, the collapsing null cone near the horizon and the
   compact radial complement. The scalar `mixed_hessian_bound` uses
   C*=C₁(2MC₂+C₂²), with M≥‖L−FN‖. Fix the initial C² ball and
   all uniform constants first, then the outer shell width, then ε,
   and only then the metric-dependent germ width. On the far region
   shrink ε if necessary to preserve the fixed entrywise Minkowski
   bound in `GlobalRotationGoal`.
3. **Nondegenerate horizon, null tube and jets**: derive total geodesy
   by Raychaudhuri and stationary first variation; normalize gravity
   to +1, derive the invariant transverse null vector and signed
   product tube. Use a genuine smooth Taylor remainder
   π=s^m(h+sR), eliminate h(V,·)=0 on the full flow box before the
   AB coefficient, and prove the new nondegenerate recurrence
   (Lie_V+m)h=0. Existing all-order ambient flatness calculus and
   finite jet identities in #1868 are useful, not substitutes for
   this recurrence. Construct actual affine Gauge and prove
   auxiliary jets flat; then `Gauge.flatTensors` applies.
4. **One-sided and regular Carleman**: formalize the exact variable
   coefficient stationary divergence identity for the four spatial
   variables, true density √(-det g), and a general R, w and γ
   from Analysis.md §4. Retain the actual metric in the second
   derivative term. Establish the uniform coefficient estimates,
   lower-order errors including the quotient identity
   s²□(p/s)=s□p−2Lp+(2f−□s)p, and cutoff/absorption limit.
   The scalar package is reusable, but the integrated estimate and
   vanishing have not been proved. Use the full compact stationary
   shell and no angular cutoff at the horizon. The merged
   `local_killing_extension_of_strict_T_null_convex` in
   DegenerateErgoregionKillingExtension is dimension four: reuse
   the proof strategy only, not its conclusion in dimension five.
   Discharge `ExteriorGermGoal` and `ShellGoal` exactly as stated.
5. **Torus and lift**: discharge `TorusLiftGoal`. A signed,
   stationary smooth vector field in the germ is only Killing on
   its positive side. Work in an invariant transverse product
   neighborhood (not an assumed invariant radial band). Preserve
   q+ω² on the horizon, construct the invariant transverse vector,
   take compact closure, and lift a primitive zero time-winding
   lattice vector. `PeriodicCollar` requires smooth action on
   the signed neighborhood, metric isometry only on the exterior,
   time-one identity, and exactly integer kernel already on the
   horizon. Those are obligations, not assumed torus symmetry.
6. **Global extension**: discharge `GlobalRotationGoal` using
   the verified Core KillingTransport coordinate-jet machinery,
   `ShellGoal` and the previous geometric interfaces. Prove
   radial uniqueness/gluing, continuation at a finite supremum,
   completeness using the far timelike reflected form and horizon
   tangency, and exact period by isometry uniqueness. Assemble only
   after all these targets are actually discharged:
   `public theorem smoothRigidity : Claim.smoothRigidity` in a
   genuine Solution.lean. No new public assumptions may enter it.

## Prior work and review boundary

The two early-feedback rounds (1472d89fdad3 and the later
8bce3269572a) support the mathematical direction, not a completed
formal proof or an acceptance verdict. The later round independently
checked the quoted leading algebra and identified the mixed
constant, differentiable remainder, quotient-rule and exterior-only
germ details addressed here. It also explicitly identified the large
remaining geometry and integrated-analysis obligations. The novelty
to review eventually is the all-parameter strict turning sign and
uniform collapsing-cone margin in the precise 5D perturbative setting,
together with the global effective circle action, not the classical
local continuation theorem by itself.

Relevant primary work: [Hollands–Ishibashi–Wald](https://arxiv.org/abs/gr-qc/0605106)
(analytic rigidity), [Petersen](https://arxiv.org/abs/1903.09135)
(nonzero surface gravity), [Petersen–Rácz, Lemma 2.10](https://arxiv.org/abs/1809.02580)
(jet recurrence comparison), [Ionescu–Klainerman, Theorems 2.3–2.4 and 2.22](https://arxiv.org/abs/1501.01587)
(conditional local extension and locality obstruction),
[Alexakis–Ionescu–Klainerman](https://arxiv.org/abs/0904.0982)
(4D perturbative rigidity). The #1868 merged degenerate 5D
theorem has different hypotheses and scope. Repeat the complete
prior-art and witness review before any eventual Ready PR.

## Verification checkpoint

The handoff was rebased onto upstream main
`058dcb1e1e76f00d748730895adb84798885f838`.
The original scope came from `8bce3269572a35a76dcb0db66f35794b01f60e10`;
Statement.lean keeps its exact original blob
`1ef734aa20be52b3f8f0a9c65d30a159249073a5`.

At source pin `d2b5877b732b07e1ded1c05e555b1736b5cc039f`,
all eight selected Lean modules built (3268 jobs), and the compiled
audit passed all eight files and 41 theorem reports, all with only
`[propext, Classical.choice, Quot.sound]`. The exact free-chart
reference audit was rerun successfully (determinant, inverse, radial
data, all 25 Ricci components). It is external mathematical evidence,
not a kernel proof of ReferenceVacuumGoal. The static submission
gate has exactly one error and no warnings: missing Solution.lean,
as expected for this explicitly incomplete architecture. No submission
gate is waived, and no Ready PR is opened.

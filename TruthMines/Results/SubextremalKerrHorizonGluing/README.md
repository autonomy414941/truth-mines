# Subextremal Kerr horizon gluing

[Statement.lean](Statement.lean) specifies the exact target.
[Solution.lean](Solution.lean) proves the unconditional claim
`subextremal_kerr_event_horizon_characteristic_gluing`.

## Scope

The target is the event-horizon case of Conjecture 1 in
[Kehle and Unger, *Advances in Mathematics* 452 (2024)](https://arxiv.org/abs/2304.08455).
For each fixed final spin ratio $|\chi_f|<1$ and sufficiently large final mass,
one asks for characteristic gluing from an exact exterior Boyer–Lindquist
sphere to $R_f=r_+(M_f,a_f)$. The starting data include Kerr, Schwarzschild
and Minkowski. Other final radii and the extremal target are outside this claim.

The specification requires a two-chart $C^k$ Lorentzian metric, $k\ge4$,
in double-null optical gauge. The Ricci tensor and its covariant derivative
vanish on the outgoing null hypersurface. The full spacetime two-jets must
match on collars at both ends. A vacuum development away from the
hypersurface is a separate characteristic initial value problem. See
[Luk (2012)](https://arxiv.org/abs/1107.0898) for local evolution.

Kehle and Unger treat very slow rotation. The extremal construction of
[Czimek](https://arxiv.org/abs/2610.35836), Theorem A and p. 4, has zero
surface gravity and explicitly excludes subextremal target spheres.
Here the normalized spin parameter is $b=a_f/r_+$, with
$\chi_f=2b/(1+b^2)$ and unit-mass surface gravity $\kappa=(1-b^2)/4>0$.

## Proof map

- [KerrHorizon](KerrHorizon.lean) proves the vacuum, transition and Killing
  horizon assertions. [PartialBridgeController](PartialBridgeController.lean)
  supplies an expanding initial collar. [JetUniqueness](JetUniqueness.lean)
  recovers the trace of the second transverse derivative from the normal
  constraint when the lower data agree.
- [FirstMomentEquiv](FirstMomentEquiv.lean) and
  [SecondMomentEquiv](SecondMomentEquiv.lean) give the coupled shear–lapse
  and fourth-order shear isomorphisms for every $|b|<1$. The proofs use
  [latitude equations](LatitudeKernel.lean), regularity at both poles,
  and finite normal jets for the transport calculations. The angular
  spaces are invariant under a half-turn, so all even azimuthal modes enter.
- [ClassicalFlow](ClassicalFlow.lean) realizes regular initial data satisfying
  the Raychaudhuri constraint by the vacuum transport hierarchy.
  [PulseOutput](PulseOutput.lean) identifies the terminal variations under
  explicit support and incident-field hypotheses.
- [TerminalCorrection](TerminalCorrection.lean) gives the local
  correction. NativePulseData discharges its pulse and regularity
  hypotheses for the actual history, making the first transverse defect
  vanish and the lapse-corrected second defect pure trace on both disks.
- [OpticalRicci](OpticalRicci.lean), [WindowGradient](WindowGradient.lean)
  and [WindowBalance](WindowBalance.lean) compute the angular constraint,
  its polarized forcing, and the time moments available for controlling it.

## Exact nonlinear assembly

- [EntranceSetup](EntranceSetup.lean) constructs the actual BL optical
  collar and connectors for every sufficiently small inverse final mass.
  [ConstituentHistories](ConstituentHistories.lean) supplies central control;
  [EarlyFullHistory](EarlyFullHistory.lean) realizes the full vacuum jet.
- [FinalAffineHistory](FinalAffineHistory.lean) constructs the affine
  terminal history; [NativePulseData](NativePulseData.lean) verifies all
  nonlinear pulse hypotheses for the actual history. Thus the endpoint
  correction in [TerminalCorrection](TerminalCorrection.lean) applies
  without assumed linear-response data.
- [PositiveNeckJoin](PositiveNeckJoin.lean) pastes the two 19-coefficient
  vacuum histories at a positive affine cut. [NativeTerminalFit](NativeTerminalFit.lean)
  recovers the exact first and lapse-corrected second tensors on the
  corrected cut, and [UnitEndCollar](UnitEndCollar.lean) identifies its
  full metric two-jet against unit-mass Kerr. [EntrancePhysical](EntrancePhysical.lean)
  undoes the entrance normalization and matches the original BL sphere.
- [AssembledPhysical](AssembledPhysical.lean) restores the physical
  final mass and Killing generator using exact positive coordinate
  transformations and Kerr homothety. It establishes both collar matches
  on a single characteristic vacuum bridge.
- [Solution](Solution.lean) uses the inverse final mass bound and a
  positive neck parameter selected inside the nonlinear correction
  neighborhood, with independent shear control directions. It applies
  the construction at each prescribed subextremal spin and every
  sufficiently large final mass.

This is the event-horizon subcase of Conjecture 1, not generic weak cosmic
censorship or a new proof of off-hypersurface Einstein evolution.

## Relation to geometric sphere data and local evolution

Kehle–Unger [Definitions 2.1–2.5](https://arxiv.org/pdf/2304.08455#page=9)
describe the sphere metric, null second fundamental forms, lapse, torsion,
connection derivatives, and transverse curvature in a chosen null frame.
Here the two stereographic charts supply the sphere identifications.
The lapse and angular metric are actual metric components; the connection
and curvature data are determined by their ambient first and second
derivatives. Equality of the full ambient metric two-jets under the
orientation-preserving collar maps matches these induced $C^2$ sphere
data in a common chart and in the corresponding null frames. The
vanishing Ricci tensor and its first covariant derivative on the
hypersurface encode the constraints used by the transport hierarchy.
The normal scaling and generator reparameterization have strictly
positive factors. At the initial cut the sphere embedding and positive
radial velocity are required, not a specified numerical normalization of
the radial derivative. At the terminal collar the generator is exactly
the physical horizon Killing field. In the initial two-dimensional
normal plane, the positive map determinant, angular cut identity and
negative mixed null product fix the orientation of the pair; together
with the positive radial derivative this selects the outgoing, rather
than the time-reversed ingoing, direction.

The construction is for each fixed finite regularity $k\ge4$ and fixed
strictly subextremal spin. The mass threshold may also depend on the
initial ingoing time $v_{K,1}$; no uniform estimate as $k$ grows or
$|\chi_f|\to1$ is stated. One can choose $k$ larger for a regularity
reserve. For an actual off-hypersurface development, the intersecting
transverse null segment can be taken from the initial Kerr side; the
matching metric two-jets provide the corner data at the matched order.
Higher-order characteristic regularity and the use of Luk's Theorem 1
on compatible intersecting data are separate geometric/PDE steps, as in
[Czimek, §12.4](https://arxiv.org/pdf/2610.35836#page=69).
The formal claim does not assert that this later development has already
been constructed or independently verified here.

## Adapted mechanisms and new steps

The construction builds on the nonperturbative rotating shear, scalar
area junction, and backward-solved focusing tail of
[Czimek, arXiv:2610.35836](https://arxiv.org/abs/2610.35836):
Lemma 5.2 and §6.1 for the area junction, §5.4 and Lemma 5.5 for
the tail, and §6 for the rotating shear. The tail equations here
also accommodate a prescribed nonzero terminal velocity
([GeneralBackwardOptics](GeneralBackwardOptics.lean)).
For the central torsion the proof uses the native local controls
in [TorsionInverse](TorsionInverse.lean) and
[LocalMomentAssembly](LocalMomentAssembly.lean):
two derivative-gaining windows and three annular correction windows
per chart, with four reservoir windows to balance the scalar optical
budget ([CentralExactControl](CentralExactControl.lean)).
This controls compatible covectors of either sign and does not
require a positive change in axial spin.

Czimek already proves an all-frequency fourth-order angular isomorphism
at the extremal horizon (Propositions 9.12–9.13 and Theorem 9.15) and
a simultaneous nonlinear endpoint correction (§§9–10).
The new nondegenerate target mechanism here extends the fourth-order
shear moment inverse to every fixed $|b|<1$ and establishes the coupled
shear–lapse inverse required at positive surface gravity. The exact
simultaneous correction must recover the prescribed first transverse
tensor as well as the second transverse data. The positive-neck
vacuum-jet pasting and physical collar matching then close the
characteristic bridge. The result is the fixed-spin,
sufficiently-large-final-mass characteristic-data subcase of
Conjecture 1; it does not assert a single mass threshold uniform
over all spin ratios.

## Why positive surface gravity is a different target

Czimek's extremal argument exploits the freedom in the incoming second
fundamental form when the horizon equation degenerates. For nonzero
surface gravity the analogous equation instead fixes that tensor in
terms of intrinsic data (Remark 4.4). Thus matching the intrinsic target
and invoking extremal gluing cannot supply the prescribed non-extremal
first transverse tensor. The present construction uses the coupled
shear–lapse and fourth-order shear moment inverses for each $|b|<1$,
the exact central torsion control, and a positive-surface-gravity neck.
The correction must eliminate both transverse defects for the genuine
nonlinear family; subsequent vacuum-jet uniqueness and a positive
physical generator change close the exact collar, rather than obtaining
it by a singular limit from the extremal construction.

## Existing library interfaces

The spherical analytic auxiliary spaces are the finite-order Hilbert
completion of smooth two-chart sphere functions with norms built from
the rotation vector fields, together with the half-turn and low-mode
subspaces used by the moment equations. They are not the Euclidean
Fourier Bessel potential spaces or periodic Sobolev spaces currently
provided by Mathlib and Core. The construction uses Mathlib's
`UniformSpace.Completion`, bounded linear maps, Lax–Milgram and compact
Fredholm alternative directly (see SphereCharts and SphereCompletion).
The Lorentzian calculations reuse the existing BlackHoleUniqueness
coordinate calculus, stereographic chart pullback and Bianchi
identities. The required finite-regularity nineteen-coefficient
double-null jet realization with the specified transverse normal data
is a separate, problem-specific construction from the intrinsic
open-set Raychaudhuri and horizon theorems in Core. These supporting
modules are included for the single characteristic-gluing proof, not
as new standalone foundation claims.

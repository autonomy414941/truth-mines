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
- [TerminalCorrection](TerminalCorrection.lean) gives a conditional local
  correction. For a compatible family with the stated regularity and pulse
  derivatives, it makes the first transverse defect vanish and the
  lapse-corrected second defect pure trace on both disks.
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

# Subextremal Kerr horizon gluing

**Open.** [Statement.lean](Statement.lean) specifies the target. The supporting
theorems below do not yet give the nonlinear bridge required by the claim.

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
[Czimek](https://arxiv.org/abs/2610.35836) has zero surface gravity.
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

## Remaining construction

The missing step is a family starting at the prescribed sphere that realizes
the incident fields and support conditions, has the stationary Kerr
reference jet in the limit, and retains the two-chart constraints.
One must then apply the local correction, identify the endpoint jets in
the required coordinates, and assemble the two collars for all sufficiently
large final masses. The public theorem in `Solution.lean` remains to be proved.

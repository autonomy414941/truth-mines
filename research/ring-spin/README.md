# Tests of a parallel spinor equality at a five-dimensional end

These are reproducible exact computations on the usual stationary time
sections. They test a proposed mechanism for smooth rigidity. Both the
spherical and ring metrics admit axial symmetries.

Write h for the four-dimensional spatial metric, β for the time-space
covector and f for minus the norm squared of the stationary Killing
field in signature −++++. For a regular finite-order spin connection
with zero flat part, a necessary condition for a parallel line is
proportionality between the projected leading angular coefficients
of h and those of β ⊗ β/(1−f). The two columns in each output row are
the corresponding coefficients on a complex null direction. The two
signs test the two chiralities. No angular averaging enters this test.

Use Python 3 with SymPy and python-flint. Tested with SymPy 1.12 and
python-flint 0.9.0. Run each file below in this directory.

| Script | Check |
|---|---|
| `spin_moment_mp.py` | Two-spin Myers–Perry, both leading minors vanish. |
| `spin_moment.py` | Balanced Emparan–Reall, both leading minors equal 165888/15625. |
| `spin_moment_ps.py` | Two-spin Pomeransky–Senkov, both leading minors are nonzero. |
| `spin_diagonal_check.py` | Independent calculation from the diagonal radial equation. |
| `raw_end.py` | Cleared physical components, both radial contractions and the diagonal reduction, including an extremal sample. |
| `symmetric_chart.py` | Axis identity for all parameters and the four radial cancellations in a symmetric chart. |
| `null_frame.py` | Clifford projection and the two boosts for all four sign choices. |
| `twistor_projection.py` | The projective divergence identity in a moving frame. |

For the parametric check, first run
`python3 spin_family_four.py >spin_family_four.txt`, then
`python3 spin_elim_four.py`. The resultant gcd is
(t³(t−1)¹²(t+1)²), nonzero in the balanced range 0 < t < 1.
The first script factors a large family of exact polynomial minors.
The second expects its own generated text file and the indicated
algebraic print format.

The source metric for the two-spin ring is
[Pomeransky–Senkov, (1)–(5)](https://arxiv.org/abs/hep-th/0612005).
The constant normalization is fixed separately for each metric.
Passing the finite test is only a necessary condition.

## Global stationary and twist transports

The following tests use mpmath as well as SymPy. The conventions of
`stationary_metrics.py` and `ring_metric.py` apply. Time, two orbit
coordinates and the two angles occur in that order. The four examples
are MP with (m,a,b) = (10,2,1), and balanced rings with (λ,ν) =
(1/2,0), (13/18,1/9) and (2/3,1/9), at unit length. The last ring is
extremal. The numerical advanced chart is used in a local collar only.

| Command | Test |
|---|---|
| `python3 crossing_test.py` | Physical twist and both horizontal metrics on the two sides of a stationary limit and an outer horizon. |
| `python3 horizontal_loops.py` | Singular values of the additive commutator of two closed transports with zero net stationary and circle translation. |
| `python3 infinitesimal_test.py` | Exact spin determinants of short angular commutators, including the cylindrical comparison metric. |
| `python3 check_horizontal.py` | Direct Clifford matrices against the independent real five-dimensional formula, precision convergence and a flat polar control. |

The spin laws here are the ordinary spatial spin connection and the
one obtained by adding Clifford multiplication by one quarter of the
contracted physical twist. The calculations test obstructions to
preserving a complex spin line. They do not test for a failure of
axisymmetry. Columns marked + and − refer to radial coordinate offsets.

Two additional exact calculations support the argument with an arbitrary
real two-form in the Clifford term. Run `python3 spin_bilinear.py` for
the normalized spin bilinear, the Spin(5) lift and its angular pencil.
Run `python3 cyl_killing.py` for the Gaussian curvature of the orbit
metric, the Jacobian coefficients at all balanced ring parameters
and the spherical angular block. The polynomial substitution outside
the chart in the Jacobian test checks nonidentity of a rational function.

## Spacetime spin connection on and across the horizon

These checks use the Lorentzian Levi-Civita spin connection along the
angular horizontal lifts. The physical twist acts by Clifford contraction.

| Command | Test |
|---|---|
| `python3 horizon_screen.py` | The angular metric derivative at the actual horizon for both full families, and the parallel direction and twist at extremality. |
| `python3 screen_determinants.py` | Exact rational coefficients of the spin bracket determinant computed in the positive quotient of the null tangent hyperplane by its generator. |
| `python3 lorentz_horizon.py` | Direct Lorentzian Dirac matrices on both sides of the horizon converging to the independent screen values, with end and stationary-limit controls. |

The untwisted extremal ring is a necessary negative control. Its
horizon admits a preserved spin line for intrinsic tangential transport.
This does not imply preservation on an open spacetime neighborhood.

## Eliminating an invariant complex coupling

Run `python3 spacetime_blocks.py` to check the complex two-by-two blocks,
the adjugate identity and the Lorentzian normalization. Run
`python3 spacetime_rank.py` to test the ranks and the exceptional
coefficient on circular sections and on stationary horizontal lifts.
These exact controls include equal and opposite spins, one vanishing
spin, the static spherical limit and all three earlier ring samples.

## Mixed two-forms and the projected connection

Run `python3 projected_clifford.py` for exact spin projector and
curvature identities. Run `python3 projected_spin.py` to test the
two predicted curvature scales with the actual metric derivatives
at three large radii. The latter covers five limiting directions,
including a complex combination, for ordinary and horizontal transport.
The flat control with at most one rotation vanishes in the unused
angular direction. With two rotations the projected connection can
have curvature even on a flat background.

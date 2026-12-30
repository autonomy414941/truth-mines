# Checks and limitations

## A flat obstruction even on null inputs

Use
$$
   g=(dt+2ds)^2-ds^2+dy^2+dz^2+dw^2,\qquad T=\partial_t.
$$
It is flat, $dt$ is temporal and $T$ is spacelike. On zero stationary
energy the inverse form is $-p_s^2+p_y^2+p_z^2+p_w^2$.
Follow $G/p_s$ near $p_s=1$, smoothly cut off elsewhere if needed.
This is a permitted rescaling in [Propagation](Propagation.md).
Take a large compact box containing the segments used below.
At base zero the pullback for duration $t_0$ of the norm
$F=e^{-b z^2}|p|_{\mathrm{Euclidean}}$ on $p_s=1$ is
$$
                     |p|_{\mathrm{Euclidean}} e^{-b t_0^2 p_z^2}.
$$
At $p=(1,1,0,0)$ the second derivative in $p_z$ equals
$(1-4bt_0^2)/\sqrt2$. This already rules out convexity when
$bt_0^2>1/4$.

In fact at $bt_0^2=1$ there is **no** symmetric convex norm
with those values even just on the null cone. Use the three
inputs of [Spread §4](Spread.md) with $\cos\theta=3/5$,
$\sin\theta=4/5$ in the $y,z$ plane. The ratio of the sum of
the three weighted norms to the norm of the output is
$$
              \frac{2 e^{-16/25}+1-3/5}{1+3/5}<1.
$$
Use $e^x>1+x+x^2/2$ for positive $x$. Thus even a modification
away from the cone cannot in general repair the long pullback.
This is a counterexample about the tests. The flat solution is
analytic and has no nonzero profile.

## What the tests check

[Growth.lean](Growth.lean) checks eight algebraic steps, including
the null cancellation in the energy identity, the two-line
restriction, signed angular balance, the sharp input bound and
its attaining weights, and the scaling of the spatial penalty.
[check.py](check.py) runs with Python and SymPy, including with
optimization enabled. It checks the cancellation of the connection
terms in the Hamiltonian formula with exact rational first jets,
the factorial ratios for the commutators through order 199,
the sharp three-input configurations and the flat obstruction
above. These are finite or algebraic checks. They do not verify
the PDE estimates, compactness argument or geometric conclusions.

## Comparisons

* [Stationary jets](../StationaryJets/README.md) uses an
  integration over tensor norms, giving a convex-hull test for
  active derivatives. Here a single compact set independent of
  the norm allows separate constraints on all ties, time
  pullbacks and comparison of multiple directions in a fiber.
  Analytic localization uses order-dependent cutoffs as in the
  analytic wavefront set construction (Hörmander, *The Analysis
  of Linear Partial Differential Operators I*, §8.4). We keep a
  sequence of numerical factorial radii. There is no identification
  with the analytic wavefront set or assertion that analytic
  singularities of general quasilinear equations propagate freely.
* [Wave packets](../WavePackets/README.md) gives a finite Gevrey
  order under nontrapping alone. The transport in the present
  note uses the elliptic gauge there but makes no such geometric
  assumption and no Gevrey hypothesis. A low rank conclusion
  about the profile would be a substantial extra input even in
  the nontrapping setting.
* Compare the semilinear results of
  [Laurent–Loyola](https://arxiv.org/abs/2407.02866) and
  [discussion of geometric control](https://arxiv.org/abs/2602.11240),
  and the four-dimensional rigidity result under nontrapping
  in [Radu v3](https://arxiv.org/abs/2609.23872v3). For the
  distinction from a high-frequency gravitational stress
  satisfying a full transport equation see
  [stationary jets, Tests](../StationaryJets/Tests.md) and
  [directional transport](../DirectionalTransport/README.md).
* The balanced ring trapping examples in
  [Timelike tubes](../TimelikeTubes/Rings.md) are genuine
  obstructions to assuming an escape weight on the whole
  zero-energy cone. They do not disprove any of the criteria
  here. For example a symmetric segment transported along a
  closed spatial orbit with returning momentum, zero over
  its complement and the convex hull at any multiple base
  point, is consistent with the maximum constraints. A
  strongly convex norm takes its positive maximum at one of
  the actual transported endpoints, even if a convex hull
  was necessary. This observation constructs a set satisfying
  the constraints, not a nonanalytic solution.

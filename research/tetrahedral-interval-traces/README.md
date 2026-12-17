# Tetrahedral negative endpoint: finite-box certificate

Research backup only. This verifies numerical inequalities, not the
analytic reduction to the endpoint Hessian or finite-correlation stability.
The supporting derivations and the remaining independent audit are recorded
in the shared negative-simplex-maxcut research card.

Build trace.cc with C++17, IEEE 754 long double, no fast math, and FMA
contraction disabled. Run the resulting executable with argument 97.
Argument 8 is a small smoke test, not a certificate. The first full run
returned success in 1122 seconds, with outward upper bounds
8.718109563387824, 0.137441051088456 and 0.087848695462239.

The ordered half-face uses ray coordinates a>=b in a square of side
97*0.33; equal-index squares receive half weight by reflection. All
known exponential factors have arguments in integer multiples of
0.33^2/48. A positive Taylor interval gives the base; multiplication
gives the exponential table. The sinhc table uses a rational grid of
spacing 1/4096, positive Taylor terms and a geometric remainder.
Monotonicity in the absolute argument permits directed table lookup.
Nextafter gives the outward elementary arithmetic bounds.

For every ordered pair of cells, the program evaluates a six-term
Gram form for two signed kernels and the weighted diagonal form
for the total. The diagonal weights and their gradients are finite
sums of positive exponentials. The additional explicit factors at
the end account for their analytic tangent lower bounds and for
the permissible quadratic remainder in the total. The signed bounds
refer to the linearized kernels, before the separate projection
error and Gaussian tail. Neither the whole proof nor the platform
rounding assumptions have been independently audited.

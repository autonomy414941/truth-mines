# Near-cone model for the d = 3 phase flow at finite p (work in progress, uncertified)

Question: does the one-phase limit `d_mu(h^(2a) d^mu theta) = 0`, `a = 2/(p-1)`, have a flow that is the radial one near the
centre of the backward cone and smooth across the cone (X = 0) at p = 7? Nothing here answers it yet.

## Equations (argument, by hand; the programs only test the discretisation)

* p -> infinity with `theta = tau + a Psi`, `r = -Psi_X`: `r_tau + (X - 1/(2r)) r_X = Lap Psi`. `r = 1/(2X)` is sonic everywhere, so p = infinity is marginal.
* Finite p is imitated by a deficit eta: `r_tau + (X - 1/(2r)) r_X + eta r = Lap Psi`. Matching the sonic value of the radial flow gives eta = 0.32 at p = 7
  (matching the linearised speed gives 0.47). This is a proxy, not the exact equation.
* `X = 1 + de*xi`, `w -> sqrt(de) w`, `Psi = -ln(X)/2 + de^2 f`, `u = f_xi`, `eta = 2 mu de`:
  `(u_tau - mu/X + 2 mu de u + Lap f)(1 - 2 X de u) - u (1 + 2 X^2 u_xi) = 0`.
  For de = 0: `u_tau - u - mu - 2 u u_xi + Lap f = 0`, with `u -> -mu` inside (xi -> +inf) and `u ~ -xi/2` outside (xi -> -inf).
* Balance of the mean: `U + mu + (U^2 + s^2)_xi = 0`, U the mean of u and s the rms of `u - U`. So a crossing needs `s >= mu` where U = 0.
* On the trapped surface (g the slope there, beta the phase of the waves): `<|grad b|^2 Lap b> = <|grad b|^2> + 2 mu`. Impossible for waves in one transverse direction.

## Programs

* `solver.py`: Fourier in the transverse variables, B-splines in xi, Gauss-Newton least squares. `latpat.py`: hexagonal (D6) and square (D4) patterns, periodic in tau.
  `fast.py`: matrix-free Gauss-Newton with a preconditioned conjugate gradient. Checked: adjoint test, Jacobian against finite differences, gradient.
* `dfun.py`, `scan2.py`, `lattice.py`, `dlat.py`, `merit.py`: largest value of `<|grad b|^2 Lap b> / <|grad b|^2>` over families of patterns.
* `ramp*.py`, `hex0.py`, `bl0.py`, `cont.py`, `target.py`, `resid.py`, `tfast.py`: drivers (wave data prescribed or free, artificial viscosity nu lowered to 0).

## Results so far (double precision, no error bounds)

* Largest cubic/quadratic ratio at g = 1: travelling (2,1) harmonics 0.5, (2,2) 0.6, (3,3) 1.15, (4,4) 1.8; hexagonal, periodic in tau: 1.3 to 4.9 with two and 2.6 to 9.3 with three time harmonics
  (2 to 6 shells). A crossing at mu = 0 needs ratio * g > 1, so a single triad cannot cross.
* mu = 0, hexagonal, omega = 5, g = 0.6: least-squares residual stays at 0.08 to 0.11 as nu -> 0 and the mean crosses. NOT converged in the number of harmonics.
* Controls where the condition on the surface fails (square omega = 2.5; hexagonal omega = 3, mu = 0.5, D = 0.25): the residual grows by a factor 3 to 7 as nu -> 0.
* mu = 1 (omega = 3) and mu = 2.3 (omega = 3.5) with free wave data: residual 0.02 and 0.07 at large nu, but 0.19 and 4 at small nu. No crossing found there.
* The residual is measured on the retained harmonics only, and the highest harmonics are not small. None of these runs is evidence for or against p = 7.
* **Correction (2026-12-24).** All runs above prescribed the frequency, the wavenumbers and mu together. By a count of conditions this is one condition too many, so no solution is expected and their failure says nothing about existence.
  The model also drops the spatially uniform part of theta_tau. The exact equation with a free growth exponent is treated in `../exact`.

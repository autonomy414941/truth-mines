# Transfer from spatial infinity through both Kerr horizons

The paper `kerr.tex` studies the noncompact spin +2 problem on each fixed rotating subextremal Kerr background and its relation to the proposed vacuum statement. For the selected weak extensions of the **background** the conclusion is about connection variations, even after a change of linearized gauge. The proof has not been independently reviewed. The step to an arbitrary nonlinear evolution remains open.

## Map of the argument

- Sections 1–4 deduce a time-domain formula from both levels of growing symbol data. The external inputs to the decay proof are specified by proposition and version. One must distinguish the two measures in the b spaces. The stationary polynomial agrees with the one in the Price-law problem.
- Section 5 propagates the remainder with the critical square weight, truncating before the opposite Cauchy horizon. Sections 6–7 give the arbitrary chart test. It uses a positive fraction of the angles, never a uniform bound on an entire change of chart.
- Sections 8–9 give genuine linearized constraint inputs and compare them with the end of a solution of the exact vacuum constraints. Section 10 records what follows for differentiable families of extensions. Category by itself does not give the differentiability.
- The adjacent folders `AxialTransfer` and `ExitSelection` contain the earlier data and phase-space arguments referenced in the paper.

## Reproduction

Run pdfLaTeX twice on `kerr.tex`. Run `python3 check_kerr.py` with SymPy and `python3 frequency.py` with SciPy and NumPy. These check the formulas and look for numerical counterexamples. They cannot validate an analytic estimate or a genericity argument. No Lean claims or changes to the proposed statement are included.

The second test uses the separated Laplace boundary problem with positive real frequency s. Its data are a spin-2 quadrupole times
`(r*f,g) (1-r0/r)_+^6 r^(i nu)`. In the spherical Galerkin basis the angular eigenvalue tends to zero, and its left eigenvector has first coefficient 1. Project onto that vector. If H denotes the resulting Laplace transform of the ingoing event-horizon trace, take

    s^(-2+i nu) (H(s) - 3 H(2s) + 3 H(3s) - H(4s)).

The prediction is

    ((2+i nu)f+g) P_m(r+)/5 * integral_0^infty exp(-z)(1-exp(-z))^3 z^(-3+i nu) dz.

This follows by applying the difference to the leading term, changing variables and using dominated convergence. The analytic variation of the left projection adds no leading term. Its difference from the zero-frequency projection is s times an analytic vector acting on a transform with a finite first derivative at zero. A smooth version of the cutoff gives the same prediction. The finite-regularity cutoff used for this numerical experiment only avoids a stiffness at the turn-on.

The solver uses the conjugated radial unknown Q in ingoing coordinates. For K = (r^2+a^2)s + iam and angular eigenvalue lambda the adjoint equation is

    Delta w'' + (3 Delta' - 2 K) w' + (lambda - 10 r s) w = 0.

Integrate inward using log radius and r^5 w, and accumulate the projected initial source paired with w. Divide by the flux on a regular homogeneous solution normalized at the horizon, found by Frobenius series. The normalization of the decaying adjoint cancels. No tail law or static polynomial enters this solver. The code varies angular truncation, outer radius, integration tolerance, source cutoff, rotation sign and both time levels. It also includes a leading-order cancellation test. Double precision eventually loses accuracy to subtraction at very small s.

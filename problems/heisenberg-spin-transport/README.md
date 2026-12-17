# KPZ spin transport in the isotropic quantum Heisenberg chain

Status: open

For the infinite spin-1/2 XXX chain in the normalized trace state, does the spin two-point function have the stationary KPZ scaling limit? [Problem #009](https://github.com/jgmcm/problems/blob/main/catalogue/problems/009_kpz_heisenberg_chain.txt) gives the precise conjecture and singles out the exponent 2/3 for the variance of spin transferred across a cut as an intermediate goal.

* Literature. [Prosen](https://doi.org/10.1103/PhysRevE.89.012142) uses a quadratically extensive almost-conserved operator for a diffusion bound. [Ilievski et al.](https://doi.org/10.1103/PhysRevLett.121.230602) and [the review](https://doi.org/10.1088/1742-5468/ac12c7) relate superdiffusion to the Drude weight and integrable hydrodynamics. Exact finite-time bounds from the microscopic evolution are the target here.
* **Lean, [PR #751](https://github.com/tomato414941/truth-mines/pull/751).** `TruthMines.SpinTransport.superdiffusive_moment` proves that for every r ≥ 100 there is r < j ≤ 10r such that at t=2^j,
  M₊(t) = ∑_{d≥1} d² max(C(d,t)+C(−d,t),0) ≥ 2^(2r) t/(2^50 r²) ≥ t^(6/5)/(2^50 (log₂ t)²).
  This excludes diffusive absolute second moment. Pauli normalization, H=½∑ σᵢ·σᵢ₊₁, normalized trace at zero field. The infinite two-point function is defined by a limit of open chains and its existence, translation invariance, moment summability and mass one are proved unconditionally. Local selected builds, compiled proof audit and static gate passed, submitted for independent review.
* **Lean method.** Average length-M ordered XY triangles over M translates. Subtract the same tensor smoothed independently in the two coordinates on scale L. The four strips give Hilbert cost O(√(ML)) after normalizing. The full charge has derivative of bounded tracial norm, while time increments of its smoothed component are bounded using shifted blocks via two cuts on the ordered tensor and a high-moment product bound. First estimates used fixed moments. Variable moment order and optimized scales M=b^12, L=b^8, T=b^10, b=2^r give the stated exponent via dyadic subdivision. See log for details.
* **Remaining question.** This does not resolve stationary KPZ scaling, the single-cut current variance, or the signed second moment. A diffusive central peak could coexist with substantial tails or signed cancellations. Full KPZ with moment control would suggest exponent 4/3 for M₊. A new approach to the boundary estimates or an independent bound on cancellations is needed.

## Current approach

**Independent check (computation).** Reconstructed the open-chain generator and Pauli current as dense complex matrices. The two-site continuity and contact identities and the two boundary terms plus end-spin difference for the ordered area were exact at lengths 2 through 5 inside two extra sites.

**Plan (argument to test).** Unlike the positive moment, the single-cut variance tests signed correlations. Try a two-scale Hilbert norm comparison, controlling the boundary currents in time by block transfer fluctuations and the remaining products by spatial localization. Explore a multilevel decomposition of the boundary cost inspired by the local estimates of Alpöge–Anonymous–Claude. Keep track of which time scales can be forced and whether rare high transfers invalidate the product bound.

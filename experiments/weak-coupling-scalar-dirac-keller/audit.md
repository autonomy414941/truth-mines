# Proof and source audit

## What the primary sources establish

| Primary text | Result used or compared |
| --- | --- |
| [Gontier–Van Den Bosch, v1](https://arxiv.org/html/2610.36240v1) | In (1.1)–(1.3) the budget is a ball of real potentials, the objective is distance to zero, and a zero mode has value zero. Theorem 1.1 supplies attainment and stationarity before the critical budget. Proposition 2.1 gives the $H^1$ domain in our range. Remark 2.3 relates the optimized signed edges by reflection. Proposition 4.5 gives the positive multiplier used to recover the rescaled potential. Remark 4.6 asks about weak-coupling positivity and singles out the uniform height bound. |
| [Gontier–Van Den Bosch, Theorem A.1](https://arxiv.org/html/2610.36240v1#A1) | The explicit one-dimensional budget gives an independent calibration of both the power and the first correction. Theorem 1.2 and Proposition 1.4 exclude zero modes in dimensions one and two, and for radial potentials in all dimensions. Conjecture 1.3 concerns general three-dimensional potentials. Appendix B reports numerical symmetry breaking. |
| [Carlen–Frank–Lieb, Theorem 4.1 and Lemma 4.2](https://arxiv.org/pdf/1301.5032) | For the subcritical scalar functional with unit $L^2$ norm, minimizers are translates and signs of a single positive radial profile and minimizing sequences are compact modulo translations in $H^1$. A unitary dilation and an overall factor restore the kinetic coefficient $a$. The passage to complex vector spinors in the Dirac argument uses the modulus inequality and its equality case. |
| [Dolbeault–Gontier–Pizzichillo–Van Den Bosch, Appendix C](https://arxiv.org/pdf/2210.03091) | Proposition C.1 treats the leading nonrelativistic Keller constant in the electrostatic model. The lower block of that model couples to $V$ with the opposite sign from the mass perturbation considered here. |
| [Boussaïd–Comech, Theorem 2.1](https://arxiv.org/pdf/1606.07308) | The solitary waves constructed near the mass edge have a nonrelativistic profile and component bounds. Such a construction alone cannot give a lower bound on the infimum over every signed potential of the prescribed norm. |

The new claim concerns the fourth-order coefficient **after optimization** in dimension at least two, and the $L^p$ and uniform convergence of arbitrary optimizing potentials at their natural scale. Its proof uses the existence and Euler–Lagrange theorems of the 2026 Gontier–Van Den Bosch preprint. It uses no assumption about simplicity or symmetry of the Dirac optimizer. The searches are archived in [opening-prior-work.md](opening-prior-work.md) and [prior-work.md](prior-work.md). The installed search tool calls its cache-bypass option `--no-cache`.

## Exact checks

Run `python3 -E -B -O verify_edge_correction.py` from this directory.

- For seventeen integer and three fractional exponents, compare inversion of the published one-dimensional budget to the independent integral of the scalar Schrödinger profile. The integer cases integrate polynomials over $[-1,1]$ exactly. The fractional cases use ratios of beta moments. Dropping the dispersion correction or reversing the scalar mass sign must change the answer.
- For twelve rational, spatially nonconstant two-site models, construct the upper scalar eigenvector first and its potential from the scalar equation. Substitute the predicted fourth-order eigenvalue into the full $4\times4$ characteristic polynomial. Its coefficients through degree six in $h$ vanish. Omitting, doubling or reversing the correction leaves a nonzero degree-six term. For three rational scales per model, also check both components of the trial residual, the normalized-trial numerator identity and the reciprocal remainder.

These are finite exact checks on the coefficient, the scaling algebra and the sign. The infinite-dimensional compactness and regularity arguments are in the [proof](README.md).

## Final manuscript review

One fresh read-only Codex referee received the entire README inline and returned **ACCEPT**. It checked the fourth-order sign from both the trial residual and the Schur identity, the nonnegative scalar variational deficit at moving optimizers, and the compactness and elliptic bootstrap at every finite exponent in the stated range. It also recovered the calibration ratio by expanding a beta integral in the exact one-dimensional budget. The referee relied on the cited existence and scalar minimization theorems. The archived starting and final registry checks each report twelve functioning venues. Registry search coverage is incomplete even when every venue responds.

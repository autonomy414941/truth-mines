# Mathematical audit

## Independent derivations

Gemini received the signed polynomial and questions about its roots, without the manuscript. It independently derived the strictly convex torus oval, both floor formulas for the unit-root count including tangencies, and the two endpoint densities. Its analysis at the degeneracy $X=-1$ gave the same additive Lambert $W$ law for the largest radius. We use only these comparisons from that run.

Another blind prompt supplied Claude with a regular centrally symmetric positively curved torus oval, the Haar normalization and a character fiber. It received no candidate formula or manuscript. It obtained the coefficient $-1/\sqrt{2\pi\kappa}$ at an individual lattice frequency, the $-\pi/4$ cosine phase, the full $j^{-3/2}$ harmonic sum after restriction, and the $O(|k|^{-5/2})$ remainder. Its formula allowed a translated center and specializes to equation (4) at the origin.

A separate reviewer given only Condon's polynomial and the subsequence of multiples of six derived the two coefficients from an endpoint expansion of the roots of the quadratic in the second variable. Its second coefficient was
\[
 \frac{3^{3/4}}{16\sqrt{2\pi}}\bigl(4\eta(1/2)-3\eta(5/2)\bigr),
\]
in agreement with the stationary-phase proof, including the negative sign. The endpoint calculation on its own left an interchange of an expansion with an infinite harmonic sum open. The proof in [the companion note](condon-specialization.md) instead sums a uniform stationary-phase remainder and expands the already summed series near phase $\pi$.

Two broader exploratory requests were closed without a result after the targeted blind derivations completed. They contribute no evidence to this audit.

## Manuscript reviews

Claude returned **ACCEPT** on the two mathematical manuscripts, including the reflected half-line periodization in (6). It independently recovered the Fourier normalization, both sharp-phase conclusions, the optimizer polynomial, the Lambert $W$ asymptotic and the companion coefficient. This review received the manuscripts inline and left the residue enumeration to the exact verifier.

Gemini returned **ACCEPT** on a separate reading of the directional and fixed-degree results and the Condon companion, before the phase-convexity refinement. It also checked the minimum 32 admissible classes by separating the modulus into 7 and 60.

A file-based Claude review requested clarification of the exponent domain, the audit link, and the overlap with previous results. The opening now specifies the positive representative and gives the Laurent symmetry reduction. The primary-source comparison gives the earlier error rates, identifies the relevant figures, and explains the failure of Condon's regularity hypothesis at the vertical tangent. That review had no access to primary-source downloads or to execution of the scripts. A follow-up check against the downloaded TeX requested explicit credit for the lower-envelope sign and exponent already proposed by Chervonyi, Gukov and Luong. The headline and comparison now give this credit. The final attribution review returned **ACCEPT** after checking Appendix A.4 and the actual statement of Condon's Theorem 1.

## Exact arithmetic and reproducibility

Run the following from the experiment directory.

```sh
python3 -E -B -O verify_oval_counts.py
python3 -E -B -O verify_cyclotomic_residues.py
python3 -E -B -O verify_stationary_coefficients.py
```

- The oval check computes rational lower and upper support bounds from cosine enclosures. An independent Sturm computation on the integer trace polynomials agrees for all 52 signed specializations tested. A repeated root tests the multiplicity convention.
- The cyclotomic check reconstructs the relevant cyclotomic polynomials by monic division and tests vanishing in their integer quotient rings. It exhausts all 420 degree residues and 96 unit classes, with between 32 and 96 free classes per degree residue.
- The coefficient check reconstructs the shifted derivative polynomial for the curvature optimum, isolates its zero, and encloses the optimal exponent ratio between 0.05048 and 0.05049. For the companion note it inverts the stationary coordinate to cubic order and proves the required strict inequality between alternating zeta values using rational bounds.
- Besides the built-in negative controls, three separate mutated copies were run under optimized Python. Doubling the central coefficient failed the progression census, complementing the translated fiber parity failed the Sturm comparison at the first exponent pair, and replacing the stationary amplitude multiplier three by two failed the coefficient comparison.

The finite computations certify the enumerations and regression cases. The uniform analytic estimates and the passage to all sufficiently large degrees are proved in the manuscript. The unedited live search output and the comparison with primary texts are in [prior work](prior-work.md).

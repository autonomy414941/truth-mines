# Independent review and exact checks

## Blind derivations

A Claude Opus 5.5 session received the mathematical questions and the proposed concentration estimate without the manuscript. It recovered the torus with tangent space equal to the sum of the noncyclotomic primary space and the fixed space of the quasi-unipotent power. It independently obtained the linear visit bound by counting a short arithmetic progression, including the sharp order on a shear. It also identified a false variant: on a product of a shear and a hyperbolic automorphism, taking only the fixed space in the original torus loses the entire hyperbolic factor. The manuscript takes the fixed space after quotienting out that factor.

The rederiver initially reserved judgment on arbitrary extra denominator primes. Given the original statements of Yaari’s solenoid and extension results, it verified localization, the common period set on a rational primary flag, and pointwise simultaneous return on the correct subtorus. Its verdict was **ACCEPT**. Section 4 also invokes the ergodic clause of Yaari’s Theorem 1.1 on the natural extension for the unrestricted density needed for atomlessness.

A separate blind Opus 5.5 session rederived the torsion quotient theorem by induction on the dimension, using translations on fibers. It confirmed the quantifiers over all invariant laws for the visit estimate, all torsion centers for generic positive mass, and every scalar multiplier for failure of full recurrence. It also recovered the purely atomic Cesàro limit from the eventual cycles of rational points.

## Independent finite replay

A third Opus 5.5 session wrote `independent.py` from the finite mathematical specifications without the manuscript, the author's verifier or tool access. Its orbit enumeration checks shears, Jordan blocks, skew integral bases, direct sums and periodic centers. All cube bounds passed, including cases attaining equality in its counting bound. In the shear control six orbit distributions on a denominator-nine grid collapse onto the kernel under tripling, while doubling returns all six. Two kernel images violate a visit bound if its exceptional set is incorrectly removed. A noncommuting matrix pair returns on the denominator-35 grid; at denominator 70 the nonunit determinant prevents return of the full grid.

Both standard-library verifiers were run with `python3 -E -B -O`. The author's script passed 616 visit bounds across 359 cycles, 12 denominator selections, 148 grid returns and 45 quotient pushforwards. These computations check finite instances and sign conventions. The Baire category and solenoid arguments are mathematical proofs.

## Manuscript review

A separate Opus 5.5 referee read the full proof. Its first pass accepted the mathematical steps and requested the original quantifiers of Badea–Grivaux, the exact hypotheses for Yaari's period set with additional primes, a fuller multiple-interval argument for ergodic approximation, and the explicit failure of prime exclusion on the unipotent quotient. The revised manuscript and the original source excerpts were returned to the referee. The full-space assertion now explicitly excludes the zero multiplier. Both scripts use zero Python assert statements. The referee checked the revised text against the source excerpts and returned **ACCEPT**, with all six requested items resolved. The final review also verified the circle Fourier limit, the entropy calculation and the example showing failure of tripling invariance.

An additional Opus 5.5 session checked the circle Fourier and entropy corollary, including the use of a one-sided generator for the noninvertible doubling map. It confirmed that the common sequence may depend on the law and that pointwise return under tripling leaves its invariance open for an individual law. Its verdict was **ACCEPT**.

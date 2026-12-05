# Independent verification

## Blind rederivation

An independent Claude Opus 5.5 session received the statements of the attainable-difference and coordinate theorems and construction hints. It had no access to the manuscript, implementation or tools. It accepted the theorems and supplied a second derivation of the integral pivots. In that derivation, one places independent bits on chosen subsets and copies each bit at the vertices of its subset. Fitting separates each such bit into one independent bit per induced connected component. Combining these distributions with parity sources gives a triangular family with diagonal entries of absolute value one. The manuscript's edge contractions and additive shares also bound the alphabet of each basis witness by four.

The reviewer checked the fixed-profile statement at the endpoints of the flag interpolation. One needs a compensating flag to keep the input entropy constant. The assertion is existence of a parallelotope in one fiber. It makes no convexity claim about all fibers.

## Exact checks

`verify.py` eliminates binary parity relations. It checks every covering complex on at most four labeled vertices, every connected-nonface pivot in these complexes and every choice of output coordinate. It also checks larger path, cycle, star and boundary examples, isolates individual orders of connected information through eight variables, and verifies the integer bound used in the strictly positive construction.

A separate Claude Opus 5.5 session received only the finite examples and the requested controls. It returned `independent.py`, which enumerates outcomes and marginal multiplicities directly. It verifies maximum entropy from the feasible support, or from the conditional entropy bound when the maximizing law is nonuniform. It represents Shannon entropy of rational laws by rational coefficients of logarithms of primes. Unique prime factorization makes each equality exact.

All 1,275 exact checks passed under optimized Python. They include the nonuniform flag, alternate placements of shares, and 437 negative controls. For four variables the checker obtains 5 and 6 bits with all four triple marginals, 7 and 7 with only pair marginals for the same split inputs, and 3 and 3 with an unsplit triple and a constant fourth variable. The original independent script also contained an optional floating-point diagnostic with a zero-conversion error. Its 64 comparisons passed after the conversion was corrected. The archived verifier omits that diagnostic and retains all exact tests.

## Manuscript review

A separate reviewer checked both directions of the first two theorems, including the integer lattice, positivity interpolation and the construction at one fixed profile. It requested explicit quantifiers, clarification about unused alphabet symbols, and attribution of the collapsibility and decomposable-model results. These changes are included in the manuscript. The exact checks are reproducibility examples; the general classifications are proved symbolically.

After revision this reviewer returned **ACCEPT**. It rederived the simultaneous-order construction, including the common relabeling at every lower order, the compensated-flag unit cube and the strictly positive gap of more than 11/16 bit.

A fourth Claude Opus 5.5 session independently reviewed the full manuscript. It requested two clarifications in the statements: the quaternary 5-versus-6 example is one attainable difference, and each edge in the induced join tree contributes one separator, counting repetitions. It returned **ACCEPT** after revision. Both manuscript reviews evaluated the proofs without tool access. The code runs and primary-source checks were conducted separately.

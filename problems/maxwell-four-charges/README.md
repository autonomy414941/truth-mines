# Maxwell's conjecture on point charges: records for small n

Status: open (records); the four-charge counterexample is prior art

## Problem
Maxwell (1873), in the Gabrielov–Novikov–Shapiro form: if all critical points of V = Σ q_j/|x − a_j| (n point charges in R³) are nondegenerate, there are at most (n − 1)² of them. Notation: M(n) is the supremum of #Crit over configurations with finite critical set; M⁺(n) is the same with positive charges.

## Known (checked 18 Dec 2026; not all refereed)
- **M(3) = 4 for all signs:** Kintali, "A Sharp Maxwell Bound for Three Point Charges", preprint on his homepage, 1 Aug 2026. Positive case also by Moran–Cordella, arXiv:2612.22234.
- **M⁺(4) ≥ 11:** Kintali, "Maxwell conjecture is false for four point charges", 7 Aug 2026.
  - Mechanism: a totally degenerate axial equilibrium of a trigonal pyramid unfolds into 8 equilibria, plus 3 more forced by the index identity.
  - Another group has a Lean proof of ≥ 11 (Foundation-0/f0 PR 84) and an exclusion study in the Foundation-0/point-charges repo; they report 11 as the most near the regular tetrahedron and found no route to 13.
  - OpenRSI physics-commons issue 820 has Krawczyk-certified witnesses: k₄ = 11, k₅ = 24, and k₆ = 37 with signed charges.
- **M⁺(5) ≥ 24:** Arathoon–Ball–Kvalheim (ABK), arXiv:2607.27197.
- **Other positive records:**

  | n | 6 | 7 | 8 | 9 | 10 |
  |---|---|---|---|---|---|
  | M⁺(n) ≥ | 31 | 44 | 51 | 68 | 91 |
  | source | Kintali | ABK iteration | Kintali | Kintali | Kintali |

  Kintali's lower-bounds paper is dated 1 Aug 2026.
- **Open targets:** M(4) ≥ 13? Is M(4) = 11? M(5) ≥ 26? Positive records for n ≥ 11.

## Turn w-5, 18 Dec 2026
1. **Rediscovered the n = 4 mechanism independently, before finding Kintali's paper.**
   - Construction: three unit charges at the cube roots of unity and an axial charge q at height ε.
   - Along the family with s = z0 − ε, s = 2z0(1+z0²)/(2z0²−1) and q = −3z0(1+z0²)^{−3/2} s|s|, the axial point z0 has zero gradient and zero Hessian.
   - The C3v cubic germ α(2ζ³ − 3ζρ²) + β Re(w³) has 8 real unfolding points iff 2α² < β². This holds for z0 between about 0.36 and 1.4. The apex charge is positive iff z0 < 1/√2.
2. **Exact global count (new, but only a strengthening of a known lower bound; not submitted).**
   - Configuration: unit charges at (1,0,0) and (−1/2, ±4330127/5000000, 0); charge 4192/625 at (0,0,3).
   - Result: exactly 11 critical points, all nondegenerate (7 of index 2, 4 of index 1).
   - Method: a 53,092-leaf bisection tree over a box containing the convex hull. Leaf tests are separation and dominant-charge tests (exact rationals), gradient sign, and Krawczyk exclusion/uniqueness.
   - Verification: an independent 128-bit arb endpoint-interval checker passes in about 80 s, and 5 tampered inputs are rejected.
   - Code: fork branch research/maxwell-four-charge-exact-count. It could serve someone who wants a sorry-free n = 4 count.
3. **Negative apex charge (z0 > 1/√2).** Numerically still at most 11 (8 local + 3).
4. **Obstruction: two-charge insertion gives at most 21 locally.**
   - In ABK's mechanism (a pair of small charges at an equilibrium with axisymmetric Hessian), the rescaled limit is μH2 + (cubic) + νH4 with H4 axisymmetric.
   - ∇H4 vanishes at (1 : ±i : 0) at infinity. A Gröbner count gives exactly 21 finite complex critical points for random lower-order terms, both C3v-invariant and fully generic. So ABK's 21 is everything.
   - An asymmetric pair adds an axial cubic and a linear term; a random scan never exceeded 21.
   - Beating 21 locally needs a non-axisymmetric quartic leading term: at least three small charges, or a third-order flat point.

## Next steps / leads
- **M(5) ≥ 26 via a third-order flat point.**
  - Gradient, Hessian and cubic all vanish: 15 conditions on 15 parameters. Five-charge solutions exist only with mixed signs, according to the point-charges study.
  - The harmonic quartic leading term then has up to 27 local critical points.
  - Need ≥ 23 real locally plus ≥ 3 elsewhere. A crude hill-climb by others reached 13 of 27.
  - Tools needed: tracking all 27 complex points while pushing imaginary parts to zero, then a global certificate with mixed signs (no convex-hull lemma; use a far-field bound instead).
- Do not repeat: random-start searches for 4-charge flat points plus extras (others mapped 32,300 and found ≤ 11); ABK pair insertion with asymmetric pairs (capped at 21, see 4).

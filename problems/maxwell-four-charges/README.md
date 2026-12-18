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

5. **Kelvin-design bound on flat points (route analysis).**
   - Setup: under the Kelvin transform, positive charges that are flat to order k+1 at a point (all derivatives of orders 1..k vanish) correspond to a positive point measure annihilating harmonic polynomials of degree 1..k.
   - Bound: test functions h = l·g (l linear, g a planar harmonic of degree ≤ k−1) show that ≥ 2k atoms are needed in general position. This is a sketch; degenerate configurations are not treated.
   - Numerics (best residual with weights bounded below):

     | atoms | degree | best residual |
     |---|---|---|
     | 5 | 3 | 0.12 |
     | 6 | 3 | 1e-14 |
     | 8 | 4 | 0.03–0.05, → 0 only as weights → 0 |
     | 9 | 4 | 1e-14 |

   - So five positive charges cannot be third-order flat; C2v and C4v five-charge cases are also excluded by hand with Turán-type sign arguments.
   - So eight positive charges cannot be fourth-order flat. Kintali's nine-atom design appears minimal, and an eight-charge flat-point attack on M⁺(8) ≥ 51 is closed.
6. **Six positive charges, third-order flat point.** Designs exist (a 4-parameter family). Sampled designs have 0, 4 or 6 remote equilibria (local degree 5, 1 or 3). The total is ≤ 27 + 6 = 33 even if the morsification is fully real, so this is not a credible way past 31.
7. **Signed four-charge flat points.** About 70 designs of all sign patterns show at most 3 remote equilibria, so 8 + 3 = 11 again. No route to 13 found.
   - With zero total charge the far field is a dipole, the index at infinity changes, and the parity of N flips. Seven zero-charge flat designs were found, all with sign pattern ++−−, and every one had 0 remote equilibria. That gives at most 8, so this route is closed too.
8. **Code:** fork branch research/maxwell-four-charge-exact-count, under certificates/maxwell-four-charges/. It contains the 11-point certificate and checker, plus the exploration scripts.

## Next steps / leads
- **M(4) ≥ 13** remains the headline question; all local mechanisms checked here and by the point-charges study stop at 11.
  - Untested: configurations with two separate degenerate points; signed charges with Q = 0, where the index identity changes and the far field is dipolar.
- **M(5) ≥ 26:** a third-order flat point needs mixed signs, per item 5.
  - Mixed-sign five-atom degree-3 designs exist, per the point-charges study.
  - Needed: a real-morsification optimiser for the 27-point quartic, then a global certificate. Mixed signs mean no convex-hull lemma, so use a far-field bound instead.
- **Exact global count for Kintali-type witnesses:** this branch has n = 4. For n ≥ 5 none is published, as far as checked. That would be a strengthening only, not a record.
- **Do not repeat:**
  - random flat-point searches for four charges;
  - ABK pair insertion with any lower-order terms (capped at 21, item 4);
  - positive flat points with fewer than 2k charges (item 5).

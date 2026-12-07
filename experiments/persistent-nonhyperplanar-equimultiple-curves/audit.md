# Verification and independent review

## Exact replay

Both programs take no arguments and use the Python standard library. Run them with `python3 -E -B -O`.

- `verify.py` reconstructs residue lifts by the Chinese remainder theorem and computes the Hasse coefficients by binomial arithmetic. A shortest-path calculation in residue classes gives the minimum exponent occurring in the square of the tail ideal. It checks 69 Taylor coefficients, 94 surviving tails across blowup stages, and 120 polar comparisons. Controls delete a summand, decrease the dimension of the residue hyperplane, and pass the safe range of the stretch.
- `independent.py` was written in a separate Claude session given the mathematical specifications alone. It constructs lifts by coin representations and verifies the Taylor identities as polynomials over the prime field in the normalization parameter. Six curves pass. Each of the 55 individual term deletions gives order zero on the punctured curve, and the two dimension-two controls lose the required order. Over the field of two elements the program enumerates all 23 eligible intermediate rings in three square-zero examples, including nine with noncoordinate generators. After a tail requirement is removed, 11 of the 27 intermediate rings in the resulting search have smaller cotangent dimension. All 106 checks pass.

These computations test ingredients of the proof. The statements for every prime, every length and every smooth center are established in the manuscript.

## Manuscript review

An initial Claude referee independently checked the residue identity, parameter stretch, square-zero quotient and induction over arbitrary centers. It requested a revision to distinguish the local and global claims, identify all induction hypotheses and make the attribution to Narasimhan explicit. The revised proof lists the four simultaneous induction hypotheses, uses the freedom of the constant and linear perturbation coefficients off the curve, and obtains the cotangent bound for the strict curve from a surjection. The sources distinguish Narasimhan's two papers and credit the underlying residue construction.

A blind algebra reviewer received the two lemma statements and a hint to use a square-zero quotient, without the manuscript. It independently recovered the complementary semigroup gaps by reducing modulo each prime, the vanishing hyperplane sums, and the nonmonomial intermediate-ring bound by counting independent socle elements in different residue classes. Its verdict was that both lemmas hold under the stated assumptions.

A blind session received the intermediate-ring hypotheses and the multiplicity-`p` input, without the manuscript. It independently derived the passage to every positive multiple of `p`, the freedom of an affine jet perturbation away from the curve, the forcing of each relevant center into the divisor defined by the anchor coordinate, and the upper multiplicity bound on a normal chart. It also recovered the permissible projective hyperplane after the first blowup. Verdict **ACCEPT** under the stated algebraically closed field, unibranch and ordinary equimultiple-center hypotheses.

A second manuscript referee checked the new positive-dimensional center after the first blowup and requested a typesetting and sign clarification in its chart formula. A separate final read of the corrected article returned **ACCEPT**, checking the chart formula, the simultaneous induction, the incidence dimension and normality. These were read-only mathematical reviews. Source comparisons and the executable checks were performed separately.

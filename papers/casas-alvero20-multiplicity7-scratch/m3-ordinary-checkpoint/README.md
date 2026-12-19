# Degree 20, multiplicity seven, m=3: two outer charts

Work in progress; not a submission or independent verification. These computations cover branches of the 16 ordinary m=3 masks, not the whole m=3 layer. Five m=3 masks lack at least one of the three low unit choices and still require their own treatment. The attached inner-anchor argument excludes inner a on all 16 ordinary masks; it does not exclude the other outer charts.

## Both secondary anchors central

Scale on t^9=19*K, K congruent to 5g with g the unit cubic coefficient after division by 19. Let u^2=t. The normalized leading polynomial is 5X^12+X^3-6; simple roots and double residues r=2,3,14. The FLINT meet-in-the-middle enumeration plus integral simple-branch jets leaves 546,384 placements with a marked double residue. The corrected coefficient builder initializes all terms read by its evaluator.

After H7(a)-E(a) divided by a and the simple-anchor equation, the first source at a double residue is (17g+8g4)r+2(g+g4), independent of the other witness shifts. This cancellation uses r^3=8 and (r^3-1)+5/2=0. For a nonzero source s, each double-residue cluster splits into roots with first half-digit z satisfying A2*z^2+s=0 and distinct roots have opposite signs. Grouping marks according to those signs covers aliases; conjugation of u fixes one common sign. The first half-step and next H1 integer step reduce to 42,446 nonzero-source placements and exactly one zero-source placement. The half-digit recursion solves H7 for the regular anchor, simple-root equations at the current digit, then each split double root at the preceding digit (nonzero derivative after scaling); this makes the selected equations étale in the scaled unknowns and excludes arbitrary finer ramification. 7,599 surviving nonzero-source placements all fail at half-digit 8, below the first omitted 19^2 contribution after normalization (digit 12).

The zero-source placement (mask 2599) reduces to 6z^2+18z+14=0 at the next integral digit. The two residues 1 and 15 both fail at the following step by the independent exact characteristic-zero arithmetic in mult7_m3_bczero_zero.py. In that replay the singular row is E(r)-E(a)+10*t*(H7(a)-E(a))/a, cancelling the common anchor correction before increasing its offset. The numerical trace shows the exact row inconsistencies.

## H8 anchor central, H9 anchor coincident with a

The normalized polynomial is -3X^12+X^3-10X^2+12. Its only F19 root is the simple anchor 1; the remaining factor is irreducible of degree eleven. Because ord_11(19)=10 and the trace of a nonrational root is nonzero, its eleven conjugates form an F19 basis. No placement uses all eleven; the H1 initial condition therefore forces sums of weights to vanish in each individual marked root group, including 1. This is a cheap exhaustive generator, not a root search over the full field.

For 15 masks, 36,501 placements modulo Frobenius were rejected by the full simple-root native sieve (36,495 at digit 2 and 6 at digit 3). Ten cases were independently cross-checked within the author workflow using the exact Hasse-DD ring. Mask 4071 has H18 at the common anchor and H8 at the centre; its leading H1 quadratic is 8X17^2+3X17+15. Its possible F19 ratios 8 and 13 are neither 1 nor roots of the irreducible degree-eleven factor, excluding the omitted mask.

## Remaining

The one-centre branches besides the abovementioned coincident case include relative splitting degrees 40, 72, 4 (one double root), 30 and 63. The degree-72 and degree-63 charts have three independent base roots over F19 and a normal orbit of length nine, as checked by the relative Frobenius matrix rank. This verifies a structural reduction, not an exclusion. Both low marks outer and the five other masks also remain. This archive is not a one-command verifier; the arithmetic helpers are in the previous scratch checkpoints. Build logs reflect author work only.

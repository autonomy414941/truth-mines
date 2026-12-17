# Extended singular chart and uniform cutoff |d| < 10

The mixed-phase physical candidates satisfy
`min |t_i|^2/max |t_i|^2 > .0098` and **`|d|<10`**.
This replaces the cutoff 75, not the remaining intermediate
domain. The two ingredients are a wider interval verification
of the singular coordinate rho and a tighter analytic entrance
to that chart.

## Separate the two large roots

In the normalized frame order `Q_1<=Q_2<=Q_3=1).
The first step in the [original small-root entrance](coorbital-five-mixed-modulus-cutoff-addendum.md)
improves to `Q_2>.09`. Otherwise the phase-amplitude triangle
inequality gives `h_1+h_2<=2 Q_2^(3/2)<=.054).
The frame cosine between labels 1 and 2 then has absolute
value below .029, and for the cubes it is below .087.
The two leading stationary terms have sum or difference of
modulus greater than `.996 |t_2^3 t_3|`. Their approximation
errors from the two factors `h(t_i^2/t_3^2)`,
`h(z)=(1+z)/(1-z)^2`, total less than .672 of this scale.
The 12-term has modulus below .301 of the scale: divide its
denominator by `(Q_1+Q_2)^2), so it stays at least
`1-cos^2(delta_12)`, and bound the remaining numerator ratio
by `sqrt(Q_2)`. These three errors sum to less than .996.

If `Q_1<=.0098`, both initial small-to-large ratios are
below .109; the `|h|<2` bound is still valid. As before
`|t_2^2+t_3^2|<=16 (Q_1/Q_2)^(3/2)`. Apply this inequality
twice to give `Q_2>.424` and then `Q_2>.943`.
Now replace the factor by `18 Q_1^(3/2)`, giving
`Q_2>.982522`. One more iteration improves the factor to
17, hence `Q_2>.983493` and
`|cos(delta_23)|<9 Q_1^(3/2)`. The same triangle and
frame inequalities as before imply `h_2+h_3<33 Q_1^(3/2)).
The two large amplitudes exceed .94 and are nearly
orthogonal, whereas the small amplitude is less than .000971;
thus the large labels cannot share a cross phase.
Normalizing the label matching the small phase then gives
`rho^2<=Q_1/Q_2<.01` and `L<.034`.

## Verify the wider singular parameter box

The exact identities of the original `(rho,mu,t)` chart
do not change. On `rho<=.1,L<=.034`,
`|epsilon T|<=.000034` gives `.988<C<1.012`.
The identity `C^3-1=(|1+epsilon T|^2-1)|Z|+|Z|-1`,
with `||Z|-1|<=L`, bounds `|C_1|<.35).
Consequently `|W^2+1|<.048` and
`.975<|W|<1.025`. As the normalized square root is chosen
on its right half-plane branch, `|W-i tau|<.048).
The second stationary term after removing its sign and i
can be written `-W h(T^2/W^2)`, using `W^2=-C/Z`.
The first two stationary terms therefore differ from their
orthogonal unit leading terms by less than .031 and .082
respectively. Their total modulus remains in (1.2,1.7).
The absolute mu-coefficient is between .13 and .40 from
`.65<|z-C_1|<1.35`,
`.966<=|Z|<=1.034`, and `1.952<|W^2-1|<2.048`.
So any candidate still has `1<=mu<=30).

Run the existing verifier with `--wide` to set rho in
[0,.1] rather than [0,.01]. The same sign-enumerated
outward tests process 31,184 boxes with no unresolved box.
Thus the entrance just proved yields the stated modulus bound.

## Outer projection

Use the same scaled cubics as before on `|e|<=1/10`.
In addition to the exact central residual for `A(e,1/2)`,
factor the dominant part of `A_a(e,1/2)` as
`-2(1-2e)^2(1-3e)`. The remaining coefficients in powers
2 through 5 are `-4,12,-29/4,-81/4`. This lowers the
linear term's modulus by a controlled sum and verifies an
a-root disk of radius .004. The small reconstruction root
has modulus below .059. Its squared modulus divided by
`.496-.059(1+.059)` is below .0098, so that sheet
is excluded.

For the two l sheets, use the two cubic root-tube counts,
a disjoint image of the a branch, and the correlated
positive-moment and mixed-phase tests. A subdivision covers
the upper e half-disk with 135 rectangle tests to depth
at most seven; conjugation covers the lower half. The
direct candidate inequalities and every root count are
outward. No numerical solver verdict is an exclusion.

Replay `python3 verify-coorbital-mixed-wide-entry.py`,
`node verify-coorbital-mixed-small-uniform.js --wide`,
and `node verify-coorbital-mixed-outer-10.js`. These are
author checks, not independent review. The radius between
the earlier small square and this outer cutoff remains open.

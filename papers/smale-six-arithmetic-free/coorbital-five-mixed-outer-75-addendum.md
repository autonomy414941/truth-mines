# Sharper small-root entry and outer cutoff |d| < 75

The [small-root interval certificate](coorbital-five-mixed-modulus-cutoff-addendum.md)
actually treats the whole singular box `rho,L<=.01`. The
analytic entry into that box can be sharpened: a physical
candidate has `min Q_i/max Q_i > 0.000099`, nearly ten
times the previously extracted lower ratio. This gives the
uniform cutoff **`|d|<75`** by the same scaled projection
and reconstruction used in the [cutoff at 230](coorbital-five-mixed-outer-230-addendum.md).
No new range is being asserted for the underlying singular
interval certificate.

## Entry into the already verified box

Use the original frame and order `Q_1<=Q_2<=Q_3=1`.
The original proof that `Q_2>.01` does not use a lower
bound for Q1. Now assume `Q_1<=.000099`. The two ratios
`Q_1/Q_j` for j=2,3 are below .0099, still giving
`|Y_1j|<2 Q_1^(3/2) Q_j^(1/2)`.
Stationarity therefore gives
`|t_2^2+t_3^2|<=16 (Q_1/Q_2)^(3/2)<.016`,
so `Q_2>.984`. Repeating the estimate with this lower
bound gives `|t_2^2+t_3^2|<17 Q_1^(3/2)`, since
`16/(.984^(3/2))<17`. In particular
`Q_2>1-17 Q_1^(3/2)>.999983` and
`|cos(delta_23)|<9 Q_1^(3/2)`.

The amplitude triangle inequality gives
`|h_2-h_3| <= Q_1^(3/2)+(1-Q_2^(3/2)) < 27 Q_1^(3/2)`.
The frame formula for this cosine also gives
`h_2 h_3 < 81 Q_1^3`, hence
`h_2+h_3 < 33 Q_1^(3/2)`. Each large amplitude is
greater than .9999, while the small one is below 10^-6.
The near orthogonality of the two large terms prevents these
two labels from having the same cross phase, with either
relative sign. Normalize the larger label having the same
phase as the small one as in the original proof. The resulting
`rho^2 <= Q_1/Q_2 < 10^-4` and
`L=(1-h_1)/(1-h_2) < .01` put it in the very same
certified singular box. This contradiction proves the new
lower modulus ratio.

## The scaled outer chart with this stronger ratio

For `|e|<=1/75`, use a radius-.0002 disk for a about 1/2.
The same factored central residual verifies the a root uniformly.
Its reconstruction now has one root of modulus below .0069
by linear-term domination. The lower bound
`.4998-.0069(1+.0069)` on the product of the other two
root moduli gives a maximum squared modulus at least as large.
Thus the minimum/maximum ratio is below .000099.
The other two scaled projection branches have disjoint root
tubes and strictly positive real parts of every reconstructed
squared root in the same upper half-square; their positive
reciprocal moments are impossible. Conjugation covers the
lower half. The real-axis and small-square results are unchanged.

Replay `python3 verify-coorbital-mixed-modulus-entry.py` for
the tightened rational constants and
`node verify-coorbital-mixed-outer-75.js` for the scaled outer
proof. The [existing rho-box verifier](verify-coorbital-mixed-small-uniform.js)
is the unchanged prerequisite. This is author verification, not
independent review and not a full intermediate-domain exclusion.

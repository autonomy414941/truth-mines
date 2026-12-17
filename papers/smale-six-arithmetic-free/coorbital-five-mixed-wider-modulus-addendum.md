# Enlarged singular chart and modulus ratio above .021

In the remaining mixed-phase physical pole the minimum/maximum
squared root modulus ratio is greater than .021, strengthening
the previous .0098 bound. This removes the small-root sheet
in parts of the negative reciprocal side where filtering the
nearly cancelling phase or energy was numerically expensive.
It is not yet a new global cutoff in the projected coordinate.

## Improve the analytic chart entrance

Order the squared moduli `Q_1<=Q_2<=Q_3=1`. Keep the earlier
`Q_2>.09` proof. Put `q=.021` and suppose `Q_1<=q`.
Write `h(r)=(1+r)/(1-r)^2`. The two light-heavy stationary
terms give the bound
`|t_2^2+t_3^2| <= Q_1^(3/2) (1+Q_2)^2/Q_2^(3/2)
   [sqrt(Q_2) h(q/Q_2)+h(q)]`.
Here use the triangle inequality on the two terms and the
exact denominator bound `|t_2^2-t_3^2|<=1+Q_2`.
With `Q_1^(3/2)<.003044`, split Q2 into the three intervals
[.09,.25], [.25,.5], [.5,1]; the rational estimates in the
verifier give `|t_2^2+t_3^2|<.38`. Thus Q2>.62.
Reapplying the same formula gives `|t_2^2+t_3^2|<18 Q_1^(3/2)`
and Q2>.9452, then the stronger `10 Q_1^(3/2)` and
Q2>.96956. The cosine bound is `6 Q_1^(3/2)).
The amplitude triangle inequality gives
`|h_2-h_3|<16 Q_1^(3/2)`, while the frame cosine gives
`h_2 h_3<36 Q_1^3`; hence `h_2+h_3<20 Q_1^(3/2)`.
Both large amplitudes exceed .89 and remain nearly
orthogonal, so the large labels cannot share a cross phase.
The previous same-phase normalization now has
`rho^2<=Q_1/Q_2<.15^2` and `L<.066`.

## The enlarged signed interval replay

The identities of the previous singular chart are unchanged.
Here `|epsilon T|<=L rho^3`, so .977<C<1.022. Use
`||Z|-1|<=L` and the difference-of-cubes identity to get
`|C_1|<.35`, hence `|W^2+1|<.096` and
`.95<|W|<1.047`. The branch of the square root has
positive real part, giving `|W-i tau|<.096`.
The first two stationary terms differ from their orthogonal
unit terms by less than .072 and .179: for the second use its
form `-W h(T^2/W^2)` before the external sign and i.
Thus their combined modulus is between 1.1 and 1.75.
The absolute mu coefficient is between .11 and .47,
from `.65<|z-C_1|<1.35` and the bounds on Z and W.
In particular the same interval `1<=mu<=30` suffices.

The existing signed interval program, with rho in [0,.15]
instead of [0,.1], exhausts this enlarged box in 106,388 tests
with no unresolved leaf. Hence the assumption `Q_1<=.021`
leads to a contradiction. Replay
`python3 verify-coorbital-mixed-wider-entry.py` and
`node verify-coorbital-mixed-small-uniform.js --wider`
in a dedicated environment. This is author verification, not
independent review or a result for all positive six-body masses.

# Extending the small-root ratio to .03

The earlier lower squared-modulus ratio .021 is strengthened to
`min Q_i / max Q_i > .03` for physical mixed-phase candidates.
The core computation covers three extra rho slabs up to .18,
each joined to the previously certified box through rho=.15.

Use the earlier frame, `Q_1<=Q_2<=Q_3=1`, and `Q_2>.09`.
Suppose Q1<=.03 and set q=.03. Retaining the bound from the
wider-modulus entrance gives
`|t_2^2+t_3^2| <= Q_1^(3/2) (1+Q_2)^2/Q_2^(3/2)
   [sqrt(Q_2) h(q/Q_2)+h(q)]`,
where `h(r)=(1+r)/(1-r)^2`.
On the three original Q2 intervals [.09,.25], [.25,.5],
[.5,1] this is less than .781. Thus Q2>.219. Reapplying
the inequality with upper factor `4[h(q/Q_2)+h(q)]/Q_2^(3/2)`
gives successive factors 103, 30, 12 and 10 and lower
bounds .464, .844, .937 and .948 for Q2, since
`Q_1^(3/2)<.005197`. Consequently the cosine of the large
pair has modulus below `6 Q_1^(3/2)`. As before,
`|h_2-h_3|<16 Q_1^(3/2)` and
`h_2 h_3<36 Q_1^3`, so `h_2+h_3<20 Q_1^(3/2)`.
Both large amplitudes exceed .82 and are near quadrature;
their triangle with the small term prevents a common cross
phase for the two large labels. Normalize as in the earlier
proof. Then `rho^2<=Q_1/Q_2<.18^2` and `L<.117`.

For the new slabs, `|epsilon T|<=L rho^3` gives
`.958<C<1.039` and the difference-of-cubes identity bounds
`|C_1|<.36`. Thus `|W^2+1|<.181` and
`.904<|W|<1.087`. As before the perturbations of the two
orthogonal unit terms in the stationary sum are bounded by
`|h(T^2)-1|` and
`|W-i tau|+|W| |h(T^2/W^2)-1|`; their sum is below .432.
The main stationary terms have combined modulus in (.9,1.9).
The mu coefficient is between .09 and .61 from the bounds
on C, W, Z and `.64<|z-C_1|<1.36`. Thus every physical
candidate in these slabs satisfies `1.4<=mu<=22`.

Run `verify-coorbital-mixed-small-uniform.js --outer-slab`
for the joined rho ranges [.15,.16], [.16,.17], [.17,.18]
with endpoints rounded outwards. All 82,176 signed tests
pass with no unresolved box. Together with the already
verified rho<=.15 range this gives the new strict ratio.
The rational entrance constants replay with
`python3 verify-coorbital-mixed-outer-slab-entry.py`.
This is an author bound, not independent review or a full
intermediate-domain exclusion.

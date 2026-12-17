# Four-adder bound for fair marginals and bounded density, without symmetry

For four iid binary-cube summands at Rényi order 3/2, let p/U=1+g.
If every input bit is fair and |g|<=2/5, then either p=U or the
output Rényi entropy is strictly smaller than for U. This holds in
every dimension, without a reflection, Fourier-l1 bound, or
restriction on XOR relations. It also allows L2 norm above the
small-L2 regime elsewhere in this draft. It is a restricted case
of [Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21),
not an unrestricted inequality.

Use the fair output escort, constants A,B=-b,C,D, likelihood R,
conditional t_j, and weighted T=E t_1^2 from the preceding notes.
Set s=39/50, M=2/5, and use the nonnegative Fenchel test 1+s t_1.
Let L3=E t_3, I2=E(t_1 t_2), I3=E(t_1 t_3), I4=E(t_1 t_4), and
L4=E t_4. Define g_e,g_o by the full bit complement, x=T_e/T,
y=T_(degree 2)/T<=x, and u=||g_e||_2^2/||g||_2^2.
Write w=1-x, v=1-u. There is nothing to show when T=0.
Parity is used only to bound terms, not as a hypothesis.

## Moment bounds

For E t2/T, every odd degree is at least three and all degree-two
terms are positive, giving the lower bound .483^2 y-.484^3 w.
For the all-ordinary cubic L3, use the same imaginary sign
representation on three fair signs as in near_reversing_mask.
Each role costs sqrt(2b) in L3, with energy exponent 2/3.
Keeping the extra ratio c_e=sqrt(2b)/A^(1/3)<.742 to the relevant
degree, Holder gives both a global bound and a parity bound:

    |L3|/(M T) <= min(.166 y+.068(1-y), t_e^3+3 t_e t_o^2),
    t_e=.742^2 x^(1/3) u^(1/6),
    t_o=.742^3 w^(1/3) v^(1/6).

In the global estimate apply Fourier Holder to each role, then
keep (c_e)^(3r) in the energy at degree r. In the parity estimate
the even degrees start at two and the odd ones at three. Only
three even roles or one even and two odd roles survive.

For I2, use the L2 probe and two L4 ordinary slots on fair signs,
with costs A/sqrt(b), sqrt(3b), sqrt(3b), so energy exponents
are 1/2,3/4,3/4 and the residual damping ratios are
c_p=A^(3/4)/sqrt(b)<.942 and c_o=sqrt(3b)/A^(3/8)<.975.
The parity-specific bound is

    |I2|/(M T) <= p_e(r_e^2+r_o^2)+2 p_o r_e r_o,
    p_e=.942^2 x^(1/4) u^(1/4),
    p_o=.942^3 w^(1/4) v^(1/4),
    r_e=.975^2 x^(3/8) u^(1/8),
    r_o=.975^3 w^(3/8) v^(1/8).

The two mixed labelings with odd probe have each been retained.
For a separate global bound, apply Fourier Holder rolewise to
keep c_p^(4r), c_o^(8r/3) in the respective energy sums. Weighted
arithmetic–geometric mean on the resulting normalized energies
bounds their product by their weighted mean with weights
1/4,3/8,3/8. Thus a degree-r bound on the normalized coefficient
is (1/4)c_p^(4r)+(3/4)c_o^(8r/3), at most .807 for r=2 and .730
for r>=3 (the verifier uses sharper constants than the parity
bound here). We take the minimum of .807 y+.730(1-y) and the
parity-specific estimate.

The previous four-role probe estimates give
|I3|/(M^2 T) <= .680 y + .566 w + .472(x-y).
Here the true-role Fourier bounds keep a decreasing damping
coefficient in degree, as in multiple_parity_gates; the even
degrees above two start at four, giving the .472 coefficient.
For the pure quartic, |L4|/(M^2 T) <= .386^2 y+.386^3 w+
.386^4(x-y), by the same L4 estimate. Finally the five-replica
representation gives |I4|<=M^3 T: its squared energy exponents
sum to one and its remaining ordinary L2 exponents sum to
three. The probe cube obeys |E t_1^3|<=M T pointwise.

## Two-dimensional interval check

Fenchel gives the normalized lower bound
6s-(3/2)s^2 +9[.483^2 y-.484^3 w] less the estimated losses
6|L3|/T, 9s|I2|/T, 6s|I3|/T, (3/2)|L4|/T,
(3/2)s|I4|/T and (1/2)s^3|E t_1^3|/T.
For fixed x,u the lower bound is minimized at y=0: as y increases,
the gain 9*.483^2 per unit y exceeds the sum of the slopes
of all losses. For L3 and I2, the effect is at most the slope
of the affine branch in a minimum where the parity-specific
branch is constant in y. For I3 and L4 the slope is bounded
using their degree-three coefficient rather than the smaller
degree-four one; this overestimates the loss increase.
The scalar verifier checks this comparison exactly.

At y=0, use interval arithmetic on x,u in [0,1]^2 for the
displayed bounds. The companion verifier covers the square by
74 boxes and verifies a strictly positive normalized gap in
each; all endpoints and roots are rounded outward using
integers. Run:

    python3 -E -B -O papers/four-adder-two-walsh/verify_parity_gated_bias.py
    python3 -E -B -O papers/four-adder-two-walsh/verify_bounded_fair_box.py

The five-replica representation is separately checked by
verify_five_probe.py. The conditional moment and analytic
reductions are prose, not Lean-verified or independently
reviewed. In particular no claim is made for arbitrary bias
or densities outside the stated cap.

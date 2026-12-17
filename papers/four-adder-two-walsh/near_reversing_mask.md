# Robustness of the fair-marginal reversing-mask comparison

Let p/U=1+g, with |g|<=1 and every singleton Walsh coefficient zero.
Fix any coordinate reflection R0 and put e=(g+g composed with R0)/2,
o=g-e. At four summands and order 3/2, the strict uniform comparison
holds under either of the conditions, with eta=2^-48:

- ||e||_infinity <= eta; or
- ||e||_2 <= eta and T_e/T <= 1/1000, where
  T_f=||T_sqrt(A)f||_2^2 and T=T_g.

The second condition permits pointwise deviations from exact reversal
much larger than eta. As elsewhere, the comparison is strict unless
g=0. This is a small dimension-independent extension beyond exact
reflection, not a solution of [Gu, Conjecture 5.4](https://arxiv.org/pdf/1809.07364#page=21).
The previous [mask theorem](multiple_parity_gates.md) uses exact
reversal; the new step is control of terms that no longer vanish
after reflection, notably the conditional fifth-order moment.

## Five-replica conditional probe

Use the same fair output escort, A,B=-b,C,D=-A/3, t_j and
R=P/Q=1+4t_1+6t_2+4t_3+t_4 as in the preceding sections. In
E(t_1 t_4) there are the four original rows and a probe row resampled
independently conditional on the output. In a single column their
even moments are B between ordinary rows, A between the probe and
an ordinary row, C on four ordinary rows, and D on the probe
and three ordinary rows. All odd moments vanish, also for five rows.

Consider symmetric W with W^2 in {0,1,9} and E W^2=1,
E W^4=q=C/b^2. For ordinary rows use the equal complex values
i sqrt(b) W. For the probe use -i V(W), where V is odd, with
V(0)=0 and two amplitudes chosen so that E WV=A/sqrt(b),
E W^3 V=A/(3 b^(3/2)). The masses on |W|=3 and |W|=1 are
w3=(q-1)/72 and w1=(9-q)/8. With p0=A/sqrt(b), r=1/(3b),
the amplitudes are p0(9-r)/(8w1) and p0(r-1)/(24w3),
respectively. Direct multiplication matches all the listed moments,
so polynomial expansion and column independence prove this exact
latent representation for every dimension.

True-row evaluation in L^6 costs the multiplier sqrt(5b) by the
one-column L^2 to L^6 contraction (E W^4<5, E W^6<25).
Probe evaluation in L^3 costs .92. For the latter inequality,
pair opposite values of V and bound the complex cross product by
the real magnitudes. Rescale V by .92 and put t=|b0/a0| for
an affine test a0+b0 V. In the small-ratio branch the third
moment is 1+3t^2 E(V/.92)^2, with E(V/.92)^2<1/2. The other
two branches are cubic polynomials in t or its reciprocal and
the exact verifier compares their squares against (1+t^2)^3
using rational outward bounds. These single-column contractions
tensorize by mixed-norm Minkowski.

Use Hölder with probe exponent 3 and four ordinary exponents 6.
The contraction multipliers obey .92<=A^(1/21) and
sqrt(5b)<=A^(5/21). Interpolating on Fourier coefficients gives
exponents 2/21 and 10/21 on sqrt(T_f) in the respective factors.
Their total is two, and every unweighted L2 exponent is at least
11/21. For any product obtained by selecting e or o in the
five slots, a nonvanishing term has an even number of o factors
because of reflection, hence at least one e. Since all factor
L2 norms are at most one and T_e,T_o<=T, it costs at most
eta^(1/2)T. There are at most 16 such terms:
|E(t_1 t_4)|<=16 eta^(1/2)T. This bound also holds if the probe
itself is restricted to o.

The same estimate with fewer rows handles the low-order terms.
For E t_3 take equal ordinary scales on fair signs and use L^3,
cost sqrt(2b)<=A^(1/3). For E(t_1 t_2) use the same fair-sign
latent probe and ordinary scales A/sqrt(b), sqrt(b) and
Holder exponents 2,4,4. Their cost multipliers are bounded by
A^(1/4), A^(3/8), A^(3/8). In both cases the exponents of
sqrt(T_f) sum to two. There are at most four terms, each
containing e, and the retained unweighted L2 exponents are at
least 1/3 and 1/4, respectively. Thus
|E t_3|<=4 eta^(1/3) T, |E(t_1 t_2)|<=4 eta^(1/4) T.
The three-row ordinary L3 contraction on fair signs follows
from the elementary paired-cube inequality; the L4 probe row
calculation is the same complex two-point comparison as above.

## The two Fenchel witnesses

Keep s=22/25 and the fair-margin reversing-mask normalized
bound from the preceding theorem. Its endpoint margins exceed
.023, so it can pay the two new losses below. Its pair, quartic
and cubic-probe bounds apply even without symmetry; only the
odd-degree expectations formerly required the exact reflection.

For the first hypothesis use z=1+s t_1. The cube cost has an
extra signed cubic, bounded in magnitude using
|E t_1^3|<=3 eta T: reflection leaves only eee and eoo, and
the conditional one-row e probe is bounded by eta pointwise.
In addition to the original losses there are now at most

    [24 eta^(1/3) + 36s eta^(1/4) + 24s eta^(1/2)
     + (3/2)s^3 eta] T.

For the second hypothesis replace t_1 by the one-row probe of o.
Its cubic vanishes exactly by reflection. The three error bounds
above are unchanged or improved, and the old probe-cubic bound
still applies with o in its probe position (its weighted and
unweighted L2 norms are bounded by those of g). The positive
linear one-row term and quadratic probe cost now use T_o rather
than T. Thus the additional loss is bounded by

    [24 eta^(1/3) + 36s eta^(1/4) + 24s eta^(1/2)
     + (6s-(3/2)s^2)/1000] T.

Both losses are smaller than the old margin at eta=2^-48.
Therefore E R^(3/2)>1 for T>0. Run
`python3 -E -B -O papers/four-adder-two-walsh/verify_five_probe.py`
for rational probe boxes, contraction constants and the final
margin checks. The analytic steps are prose, not Lean-verified
or independently reviewed.

## Larger certified radii using the position of the even factors

The first radius above can be increased to **2^-20**. The second
allows ||e||_2 <= **(1/1250)^2**, with the same T_e/T condition.
Here eta denotes the respective improved radius.
In estimating the low-order errors, use |e| only through its L2
norm (apart from the first witness's scalar cube term).

For E t_3, put an even slot in L^4 without any weighted-energy
exponent, and the other two in L^(8/3), each with a full exponent
of sqrt(T_f). Indeed the latter contraction cost is
sqrt(b) * 3^(1/4) <= sqrt(A). This gives
|E t_3| <= eta (T_e+3T_o) <= 3 eta T, using parity and the
same all-ordinary-row latent signs.

For E(t_1 t_2), if the probe is even, put all three slots in
L^3. Its unweighted cost sqrt(2) A/sqrt(b) is at most one,
and the ordinary cost sqrt(2b) is at most sqrt(A).
These terms cost eta (T_e+T_o). If an ordinary slot is even
and the probe is odd, use exponents 2,3,6 for the probe, the
ordinary odd slot, and the ordinary even slot, respectively.
The probe cost is A/sqrt(b) <= A^(11/40), the ordinary odd
cost is sqrt(2b) <= sqrt(A), and the ordinary even cost is
sqrt(5b) <= A^(9/40). The resulting sqrt(T_f) exponents are
11/20, 1, 9/20, summing to two; the even slot retains an
unweighted exponent 11/20 >= 1/2. Thus the total bound is
(eta+2 sqrt(eta)) T. These arguments remain valid if the
probe is restricted to o.

The five-slot bound from above, separating the number of even
slots, is (5 sqrt(eta)+10 eta^(3/2)+eta^(5/2)) T. Add these
three contributions with coefficients 6, 9s, (3/2)s,
respectively, and also the unchanged cost of the respective
Fenchel test (cubic for the first test; dropped energy for the
second test). The exact verifier checks that the result is
below the original fair-marginal anti-mask margin at the two
improved radii. No dimension appears in this increase.

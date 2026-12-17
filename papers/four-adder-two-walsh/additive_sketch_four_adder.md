# Four-adder entropy for well-mixed additive sketches

Let G be a nontrivial finite abelian group, and take arbitrary
v_1,...,v_n in G. For a binary vector x define its additive
sketch L(x)=sum_i v_i x_i. Let f:G->R be any nonnegative
nonzero function, and let the input density relative to the fair
binary cube be proportional to f(L(x)). At order alpha=3/2,
the four-adder output has at most the entropy of the fair output,
provided

    min_{nontrivial characters chi of G}
        sum_i |1-chi(v_i)|^2 >= C log(|G|+1)

for an absolute C. Equality requires a uniform input. This is
a finite theorem for arbitrary functions on the sketch, not a
fixed positive or negative density perturbation.

In particular use G=Z/m and v_i=1 to obtain all nonnegative
periodic Hamming-weight modulations if n>=C' m^2 log(m+1).
It allows growing periods, and overlapping weighted count
sketches whose character condition holds. For G=(Z/2)^r the
condition is equivalently a minimum support size at least C' r
for any nonzero combination of the sketch parity checks. The
existing disjoint-block constructions are not required.

## Mixing the four row sketches

Give fair binary rows the reference law T from the Hamming-layer
note, i.e. tilt by the fair output probability to the power
alpha-1. It factorizes across the n columns; every column has
the same strictly positive law on {0,1}^4. Let epsilon be the
minimum of the 16 probabilities. The characteristic function of
one column at z_1,...,z_4 on the unit circle is phi. Then

    |phi|^2 <= 1-epsilon^2 sum_j |1-z_j|^2,

by looking at pairs of column values 0 and e_j in the identity
1-|phi|^2=E[1-Re(z^(X-X'))]. The analogous fair one-row bound
is |(1+z)/2|^2=1-|1-z|^2/4. Multiplying over columns shows the
absolute value of every nontrivial joint sketch character
moment under T is at most exp(-c D), with D the stated minimum
and c>0 absolute: at least one row character is nontrivial.
The same holds for the one-row fair sketch.

Let M=|G|. Fourier inversion on the finite group gives a
pointwise relative error at most delta=M^4 exp(-c D) from
uniform for the joint law of (L(X_1),...,L(X_4)) under T and
for the single fair sketch. It also gives the same relative
error for their sum (taking an image cannot increase the
pointwise relative error bound). We choose C large enough that
delta is much smaller than M^(-7/2), as needed below.

## Uniform comparison from the sum sketch

Normalize E_uniform(G) f=1, and write Z for its normalization
under the fair single-row sketch. Then 1-delta<=Z<=1+delta.
If R(Y) is the four-adder output ratio to the fair output,
its conditional representation under T is the conditional
expectation of prod_j f(L(X_j))/Z^4 given the column counts Y.
Their sum sketch is already a function of Y, so conditional
Jensen lower-bounds the power ratio by the alpha-divergence
power of the projected, possibly unnormalized measure.
Write r(x)=f(x)/M as a probability mass function on G, and
let H=M r^{*4} be the density of its fourfold sum relative
to uniform. In every sum-sketch class t the weighted projected
mass is at least (1-delta) r^{*4}(t)/(1+delta)^4, while its
fair projected escort mass is at most (1+delta)/M.
It follows that the normalized output power is at least

    [(1-delta)^alpha/(1+delta)^(5 alpha-1)] E_uniform H^alpha.

Let V=E_uniform(f-1)^2. If V is at most a sufficiently small
absolute positive constant, and delta is sufficiently small,
then the actual input density f(L)/Z has mean square distance
from 1 under the cube law at most (39/500)^2. This follows
from the pointwise relative approximation of the fair sketch
and |Z-1|<=delta. The [unrestricted L2-neighborhood
result](README.md#uniform-l2-neighborhood-with-no-density-or-marginal-bound)
then gives the desired comparison, with strictness for
nonuniform input.

In the remaining case V is at least a fixed positive constant.
With the Fourier transform normalized in counting probability
on G, Parseval and convolution give

    E_uniform(H-1)^2 = sum_{chi nontrivial} |hat f(chi)|^8
                      >= V^4/(M-1)^3.

Moreover 0<=H<=M and E_uniform H=1. Taylor's lower bound for
x^alpha on [0,M] gives
E_uniform H^alpha >= 1 + alpha(alpha-1) M^(alpha-2)
E_uniform(H-1)^2 / 2. Thus the projected gain is at least
c_0 M^(-7/2) under our lower bound on V. For sufficiently
large absolute C the spectral mixing hypothesis bounds
delta by a small absolute multiple of M^(-7/2), making the
displayed projected normalized power strictly larger than one.
The periodic example follows since the smallest nonzero
|1-exp(2 pi i j/m)|^2 is bounded below by a positive absolute
multiple of m^(-2).

This proves a family of finite comparisons on both sides of
lattice exchangeability: the one-coordinate weights v_i may
be different, and the sketch dimension can grow. It does
not cover arbitrary nonperiodic modulations or all
exchangeable laws. [Gu's Conjecture 5.4](https://arxiv.org/abs/1809.07364)
is the unrestricted claim. The count phase result in the
companion Gaussian note is a necessary condition in a
limit; this new argument uses finite Fourier mixing and
a finite group-power gap and does not invoke that limit.
Analytic proof; independent review is not complete.

<!-- prior-art-terms: {"queries":["Gu four-adder Renyi binary additive modular sketch entropy Hamming weight periodic mixing Fourier group"],"declarations":[],"constants":[]} -->


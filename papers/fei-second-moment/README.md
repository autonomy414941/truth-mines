# Comparing the spectral degree and pointwise sensitivity of Boolean signs

For the [Friedgut–Kalai Fourier entropy–influence conjecture](https://doi.org/10.1090/S0002-9939-96-03732-X),
this note compares a spectral-degree moment to a sensitivity moment.
It does not establish a bound linear in influence. The spectral
entropy estimates are included as alternative proofs, not as new
general upper bounds. All entropies below use natural logarithms.

**Prior-art correction.** Theorem 1.3 of
[Kelman–Kindler–Lifshitz–Minzer–Safra](https://arxiv.org/abs/1911.10579)
already bounds the entropy contributions of frequencies of degree at
most r by O(I + E[D ln(1+D) 1_{D<=r}]), after changing normalization.
For the high levels, counting sets at each degree costs at most
O(ln(en) E[D 1_{D>r}]); the degree entropy itself is O(I) for Boolean
signs (see below). With the full cutoff this gives
H=O(E[D ln(1+D)]), since D is integer and nonnegative.
Jensen under size bias then gives the logarithmic second-moment
bound, and Cauchy–Schwarz gives the square-root version. The argument
below is an alternative derivation. The distinct question for early
review is the sensitivity resolvent comparison.

Let f be Boolean, p its squared Walsh law, D the cardinality of the
sampled set, I=E D, and M2=E D^2. There is a universal C such that

    H(p) <= C sqrt(I M2).

More generally, for every integer r>=0, with L=ln(e n),

    H(p) <= C [ I + sqrt(I E[D^2 1_{D<=r}])
                + L E[D 1_{D>r}] ].

The second moment has the equivalent interpretation as mean squared
pointwise sensitivity: the cube Laplacian with eigenvalues |S|
sends a Boolean sign f to its sensitivity times f. This identity
also appears in Lemma 6.5 of
[Chakraborty et al., Upper bounds on Fourier entropy](https://eccc.weizmann.ac.il/report/2013/052/revision/2/download/).
Their Corollary 6.3 treats real waveforms and already has, at parameter
1/2, a square-root moment term, but also a dimension-dependent additive
term. The claim here is not the first appearance of the square root:
the Boolean case needs no additive dimension term, as already follows
from the Kelman et al. estimate above.
[Han's influence-profile bound](https://doi.org/10.1007/s00493-024-00133-z)
instead depends on the individual influences. For example when
I is of order ln n, the influences are of order I/n, and M2=O(I^2),
our bound gives O(I^(3/2)) rather than O(I ln n). No comparison
claim is made for unrestricted moment profiles.

## 1. Coding each level with its influence weights

A constant f gives the result immediately. Otherwise write
a_i=Pr(i in S) and omit zero-weight coordinates. At level d>=1,
use the subprobability d! product_{i in S}(a_i/I) on d-sets S:
its sum is the probability that d iid samples from a_i/I are distinct.
For p_d=Pr(D=d) and nu_i(d)=Pr(i in S, D=d), the conditional entropy
bound from nonnegative relative entropy is

    p_d H(S | D=d)
       <= p_d(d ln I - ln d!) + sum_i nu_i(d) ln(1/a_i).

By ln d! >= d ln d - d, the positive part of d ln I - ln d!
is at most d + max(0,d ln(I/d)). The sum of these terms weighted by
p_d is O(I), because d ln(I/d) <= I/e.

For the uniform cube derivative with coordinate i removed, its
nonzero values have magnitude one and its support measure is a_i.
Bonami at noise parameter 1/sqrt(3), followed by keeping just level
d-1, gives nu_i(d) <= 3^(d-1) a_i^(3/2). At level d, split at
a_i=exp(-Bd), with B>4 ln 3 fixed. The contribution from larger a_i
is at most B d^2 p_d. On smaller a_i, the inequality
sqrt(a_i) ln(1/a_i) <= C a_i^(1/4) bounds the contribution by
C 3^d exp(-Bd/4) I, whose sum over d is O(I).

Alternatively the entropy at level d is at most
p_d ln binom(n,d) <= p_d d L. Choose the smaller of these estimates
at each level. The level label itself has entropy O(I): conditional on
D>0, use a geometric distribution of matching mean as a reference
law, and bound the binary nonzero-mass entropy by edge isoperimetry.
For this last point, writing alpha for the smaller measure of the
two sign classes gives Pr(D>0)=4alpha(1-alpha) and
I>=2alpha log_2(1/alpha). Thus

    H(p) <= C I + C E min(D^2,D L).

In particular H(p)<=C M2.

## 2. Retention and removal costs are different

Fix a free set J and draw the frozen physical bits z uniformly.
The average restricted spectral law on J is the projection S intersect J,
by Parseval in z. If g_z denotes the Boolean restriction, then

    H(S intersect J) - E_z H(p_{g_z})
      = sum_{A subset J} Ent_z(|hat(g_z)(A)|^2)
      <= 2 sum_{i notin J} a_i.

Here the entropy on a nonnegative function u is
E[u ln(u/E u)]. Apply the Boolean-cube log-Sobolev inequality
to each real function z -> hat(g_z)(A), then sum its Dirichlet
energies. Orthogonality in the free coordinates gives exactly the
total influence on the frozen coordinates. No Jensen step is used
to bound the mixture entropy in the wrong direction.

Now retain each coordinate independently with probability t.
The entropy chain rule, or Shearer's inequality, gives
E_J H(S intersect J) >= t H(S). Conditional on D, the degree in the
projected law is Binomial(D,t). Averaging the bound at the end of
section 1 over all restrictions therefore gives

    t H(p) <= C [ t I + t^2 E[D^2 1_{D<=r}]
                        + t L E[D 1_{D>r}] ] + 2(1-t) I.

Indeed use the squared-degree cost when the original D<=r and the
linear cost times L otherwise; this is only a bound on the averaged
expectation of a minimum, and does not apply the Boolean theorem to
a spectrum conditioned on its original degree. Optimize with
t=min(1,sqrt(I/E[D^2 1_{D<=r}])) (take t=1 for zero truncated moment).
This proves the truncated claim. Taking r=n and using M2>=I gives
the square-root claim.

## Scope

A rare high-degree payload may have M2 far larger than I^2; the
bound then does not imply FEI. For E D^2=O(I^2) it gives H=O(I^(3/2)).
For a bounded absolute pointwise sensitivity scale relative to I,
this can still be superlinear. The proof uses Booleanity both in
the derivative coding estimate and in applying it anew after
physical restriction. It cannot be applied to a general real
waveform via normalization alone. Draft review is sought on the
dimension-free comparison to earlier moment bounds and on the
restriction-cost bookkeeping.


## Iteration improves the bound to logarithmic moment dependence

Apply the one-step restriction comparison at t=1/2:

    H(p_f) <= 2 E H(p_child) + 2 I(f).

The children are Boolean, so repeat this comparison on every child,
without applying the second-moment estimate until the last stage.
After j stages the average influence is 2^-j I. The outer factor 2^j
therefore makes each recursive entropy loss equal to 2I. After L0
stages one has

    H(p_f) <= 2 L0 I + 2^L0 E H(p_last).

The last-stage projected degree is conditionally Binomial(D,2^-L0)
given the original degree D; this follows by independently retaining
each surviving coordinate with probability 1/2 at each stage and
freezing the rest uniformly. The first-level estimate H<=C M2 at the
leaves now gives

    H(p_f) <= 2 L0 I + C (I+2^-L0 M2).

With L0=ceil(log_2(M2/I)) this proves the stronger universal bound

    H(p_f) <= C' I ln(e M2/I).

For example, M2=O(I^2) implies H=O(I ln(e I)) for I>=1. This
is a Shannon entropy statement with a moment hypothesis, not a
claim about unrestricted Fourier min-entropy bounds. The logarithm
argument is >=1 whenever I>0; constants are handled separately.

Likewise the same recursion with H<=C I+C E min(D^2,D ln(en))
at the leaves proves

    H(p_f) <= C' [I ln(e + E[D^2 1_{D<=r}]/I)
                  + ln(en) E[D 1_{D>r}]].

The bound is dimension-free only when the second term is omitted
by taking the full second moment. The earlier square-root bound is
retained to distinguish the one-step comparison against prior moment
estimates from the successive-restriction improvement.


## A local-moment bound with no global degree cutoff

The local spectral-degree estimate of Kelman et al. and the resolvent
comparison below together give

    H(p_f) <= C E[D ln(1+D)] <= C' E_x[s_f(x) ln(1+s_f(x))],

where s_f(x) is the number of sensitive coordinates at x. The first
bound also holds with D ln D, setting the contributions at D=0,1
to zero. This replaces a logarithm of a *global* moment ratio by
a logarithm of the local scale. In particular, a very large sensitivity
on a low-measure subset need not be charged to every input. Gopalan,
Servedio, Tal and Wigderson give a bound in terms of maximum sensitivity
in [Degree and Sensitivity: tails of two distributions, Section 6](https://arxiv.org/abs/1604.07432).
No improvement in the leading constant for a worst-case sensitivity
bound is asserted here.

### Low-degree stability removes the singleton charge

Write T2(f)=E[D 1_{D>=2}]. In the entropy-cost estimate in Section 2,
each nonempty row A has frozen Dirichlet contributions only from
frequencies meeting both the free and frozen sets, hence only at
degree at least 2. These rows cost at most 2 T2(f) altogether.

For the empty row g0=E_free f, put mu=E_z g0^2. Its entropy is at most
-mu ln mu <= 1-mu, since |g0|<=1. We show it is O(T2(f)) uniformly
over the choice of the free set. Put epsilon=Pr(D>=2). If epsilon
is bounded below by an absolute constant, the entropy is bounded
and T2(f)>=2 epsilon. Otherwise the
[Friedgut–Kalai–Naor theorem](https://arxiv.org/abs/2105.03246)
gives a constant or signed dictator g disagreeing with f on a set
of measure alpha<=C_FKN epsilon. Choose the preceding absolute
threshold so small that alpha is in the small-measure regime below.

If g is constant, or g is a dictator on a frozen bit, all of g's
mass is in the empty row. Thus 1-mu<=||f-g||_2^2=4 alpha.
If g is a dictator on a free bit, it has no empty-row mass, so
mu<=4 alpha. In this case write h=fg, a sign with minority
measure alpha. Edge isoperimetry gives I(h)>=2 alpha log_2(1/alpha).
The influence of the dictator bit in h is at most 2 alpha, and
other influences equal those in f. The total degree-1 Fourier
mass of f on all other bits is at most 4 alpha since f-g has squared
norm 4 alpha. Therefore T2(f)>=I(h)-6 alpha, and for sufficiently
small alpha this controls alpha ln(1/alpha). It follows that
-mu ln mu=O(T2(f)) in the remaining case too. Identically matching
g has zero empty-row entropy and is included.

Consequently the half-retention inequality improves to

    H(f)<=2 E H(child)+C T2(f).

Indeed, H(S_J)+H(S_{J^c})>=H(S) for complementary halves, and the
upgraded row estimate controls the physical mixing loss for either
half. After j stages, the cost of T2 at that stage, multiplied by
2^j to count it in the original entropy, is

    E[D (1-(1-2^(-j))^(D-1))],

with degree zero and one contributing zero. This follows from the
retained binomial degree and deleting its singleton contribution.
Summing in j gives O(E[D ln D]) by the bound
1-(1-v)^(D-1)<=min(1,(D-1)v). The limiting leaf term vanishes:
with zero or one retained bit a Boolean sign has zero spectral
entropy; for fixed original n, having at least two retained
bits has probability O(n^2 2^(-2j)), and each entropy is bounded
by n ln 2. This gives an alternative proof, with the singleton charge removed.

### A sensitivity resolvent comparison

Let L be the cube Laplacian with eigenvalues |S| and let
A=diag(f) L diag(f). In the uniform inner product A1=s_f=s.
For t>0, the unique maximizer of
2<s,u>-<u,(A+t)u> is

    u=(A+t)^(-1)s=1-t f (L+t)^(-1) f.

The positivity and sup norm contraction of the cube heat operator,
integrated in its resolvent, imply 0<=u<=2 pointwise. Consequently
we can bound the variational value using the quadratic form only
on nonnegative vectors. For v>=0, every sensitive edge contributes
a squared sum rather than a squared difference to <v,Av>, and
(v(x)+v(y))^2>=v(x)^2+v(y)^2. Accounting for directed edges gives
<v,Av> >= E[s v^2]/2. Optimizing the resulting pointwise quadratic,

    E[D^2/(D+t)] = <s,(A+t)^(-1)s>
                  <= E[s^2/(t+s/2)].

The spectral identity on the left uses the spectral measure of
A in vector 1, equivalently of L in vector f, and s=A1.
Integrating dt/t from 1 to infinity yields
E[D ln(1+D)]<=2E[s ln(1+s/2)].
The same comparison, integrated against t^(q-2) dt on (0,infinity),
gives E D^q <= 2^(2-q) E s^q for 1<q<2. It does not settle the
robust sensitivity conjecture on high moments. Constant functions
are immediate in all of these estimates.


## A rare high-degree component separates the displayed bounds

Let w grow, put p=2^(-w), and let B be the sign of the OR of m=2^w
independent w-bit AND blocks. Independently, let A be the indicator
of the all-ones assignment on g=6w bits and P the parity on L=2^(4w)
further bits. Put F=B G, where G=1-A+AP. This example compares
upper-bound expressions; it is not a lower bound on Fourier entropy.

Write a=2^(-g). The squared spectrum of G has mass (1-a)^2 at the
empty set, a^2 at each nonempty set of gate coordinates without
payload, and a^2 at each set consisting of the full payload plus an
arbitrary gate subset. In particular the total payload mass is a,
I(G)=a(g+L), and M2(G) is of order a L^2=2^(2w).

For B, each individual influence is 2p(1-p)^(m-1), so I(B) is of
order w. Its second moment is O(w^2): off the empty set, its squared
spectrum equals four times that of a product of the complementary
block indicators. Normalizing the product squared law produces
independent block degrees, each at most w and positive with
probability p (since a complementary block indicator has squared norm
1-p and nonempty spectral mass p(1-p)). Thus the second moment is
at most 4w^2[mp+m(m-1)p^2]. Independence of B and G makes the degree
of F a sum of independent degrees, giving I(F) of order w and M2(F)
of order 2^(2w). The B bits alone contribute order w^2 to Han's
influence-profile expression. The gate contributes O(a g log(1/a))
and the payload O(a L log(1/a)), so the full expression is also
of order w^2.

Now let r=floor(2^(w/2)). If the payload is present, the degree
exceeds r. On its absence, the second moment of the combined degree
is O(w^2) because the gate degree is at most 6w. Therefore the low
second moment is O(w^2), and the high first moment is
O(w^2/r+a L), the former term by D 1_{D>r} <= D^2/r on the
no-payload branch, and the latter by independence and the payload
length. Since ln(en)=O(w), the square-root cutoff expression is
O(w^(3/2)), the iterated cutoff expression O(w ln w), and the
uncut square-root expression has order 2^w sqrt(w). In particular,
the rare large degree is not charged uniformly to low degrees
by the cutoff bounds. No lower bound for actual entropy is inferred.

# Fourier entropy and the second moment of sensitivity

For the [Friedgut–Kalai Fourier entropy–influence conjecture](https://doi.org/10.1090/S0002-9939-96-03732-X),
we prove an unconditional upper bound without an explicit dimension term.
It does not establish a bound linear in influence. All entropies below
use natural logarithms.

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
the Boolean case admits its use with **no additive dimension term**.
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

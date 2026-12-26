# Relative height over the maximal CM field

Let $F=\mathbb Q^{\rm tr}(i)$ be the maximal CM field and
$x\in\overline{\mathbb Q}^{\times}$. Write $n=[F(x):F]$ and let $\rho$
be the proportion of complex embeddings of $\mathbb Q(x)$ for which
the image of $x$ has modulus different from one. Suppose $\rho>0$.

With $B=4n+1$ and $T=4n/\rho$, [**totally_real_relative_lehmer**](Bound.lean)
proves the following lower bound on the absolute logarithmic Weil height.

$$
h(x)\ge \max\left\{
\frac{1}{6B(e^2 B)^{1/\rho}},\quad
\frac{1}{400 T^2(1+\log T)}
\right\}.
$$

The first term gives a quadratic denominator $6e^2(4n+1)^2$ when
**all** absolute conjugates are off the unit circle. The second keeps
the loss beyond $(n/\rho)^2$ logarithmic even when $\rho$ is small.
These bounds also apply with any larger degree, in particular the
degree over the maximal totally real field.

## The question and the need for the proportion

[Dimitrov, §5.6, p. 24](https://arxiv.org/abs/1912.12545) asks about a
totally real or CM version of Theorems 2 and 9 with at least one root
of the absolute norm polynomial off the unit circle. We address the
**height** question from Theorem 9. That theorem has a quadratic
denominator in the relative degree over a totally p-adic field or
its compositum with the maximal abelian field.

A degree-only analogue for heights with just one conjugate off the
circle is impossible. By [Salem's construction and the trace
description, surveyed by Smyth, Proposition 3 and §3.1](https://arxiv.org/abs/1408.0195),
there are bounded Salem numbers of unbounded degree $d$.
The trace $x+x^{-1}$ is totally real, so $n\le2$, while
$h(x)=(\log x)/d$ tends to zero and $\rho=2/d$.
This classical observation explains the extra parameter.

[Pottmeyer, Theorem 1](https://arxiv.org/abs/1408.6411) gives a positive
effective lower bound for each fixed finite extension of the maximal
totally real field. His proof passes to a real subfield of a normal
closure and uses a real-embedding ratio and Garza's height estimate.
The bound here is uniform across extensions and uses just $n$ and the
embedding count for $x$ itself. It includes reciprocal polynomials
and arbitrary denominators. No bound for houses or absolute Lehmer
gap is asserted.

## Proof

Work throughout in an algebraic closure of the rationals. The
[set of points](Fields.lean) $S$ is the orbit over the maximal totally
real field together with its inverses. There are $D\le4n$ points,
since adjoining $i$ costs at most a factor of two. At each complex
embedding $\sigma$ the set is closed under reflection across the unit
circle. Every member has the same height and [fraction of off-circle
embeddings](Proportion.lean) as $x$.

Write $L_v(a)=\log\max(1,|a|_v)$ and use the pair energy

$$
P_v(a,b)=L_v(a)+L_v(b)-\log |a-b|_v.
$$

On the diagonal use $2L_v(a)$. The product formula gives mean
$h(a)+h(b)$, and all finite places contribute nonnegatively.
We use the [adelic height](../../Core/NumberTheory/Arith/AlgHeight/Defs.lean)
and the [archimedean energy comparison](../RelativeLehmer/Infinity.lean).
The positive [logarithmic kernel](../../SparseLehmer/Energy.lean) comes from the
[sparse Mahler proof](../../SparseLehmer/README.md), whose separation
of the Gram argument from the local estimates was inspired by the
[Alpöge–Anonymous–Claude Gram identities](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M43550.lean#L42-L54).

### Direct reflection

At infinity, radial smoothing by $1/D$ after folding the points into
the unit disk bounds the double sum below by $-D(1+\log(D+1))$.
Keep track of the [surplus in this comparison](Energy.lean).
For each $z=\sigma(y)$ off the circle, its reflected partner
$w=1/\overline z$ is distinct. Their normalized distance is

$$
\frac{|z-w|}{\max(1,|z|)\max(1,|w|)}
=1-\exp(-2|\log |z||)\le 2|\log |z||.
$$

The [tangent inequality](Radial.lean) for the logarithm bounds the
pair energy from below by $u-2e^u|\log |z||$. Its contribution to
the smoothed kernel is at most $\log(D+1)$. Take $u=L+\log(D+1)$,
sum over ordered pairs, [average](Average.lean) and divide by $D$.

$$
\rho L\le 2D h(x)+4 e^L(D+1)h(x)+1+\log(D+1).
$$

Choosing $L=(2+\log B)/\rho$ gives the first term.

### Powers of quotients

For every $y\in S$, form $a=x/y$. At each off-circle embedding of $x$
one candidate $y$ gives $\sigma(a)=|\sigma(x)|^2>0$ different from one.
For this candidate all powers are distinct. Discard quotients with
power collisions. Put $R_v(b)=L_v(b)+L_v(b^{-1})$. The expression

$$
P_v(b,c)+R_v(b)+R_v(c)
$$

has mean $3(h(b)+h(c))$ and is [at least one](Positive.lean) at a
complex embedding where the two images are distinct positive reals.
Indeed for $b>c>0$ we have $\log(b-c)\le 2\log b-\log c-1$.

For each remaining candidate, sum this expression over the $m^2$
ordered pairs among $1,a,\ldots,a^{m-1}$, and add $m(1+\log(m+1))$
at infinity. The result is [everywhere nonnegative](Progression.lean).
At a matching embedding it is at least $m(m-1)$.
Since $h(a)\le 2h(x)$, [summing over the candidates and taking means](Quotients.lean)
gives

$$
(m-1)\rho\le 4n\big(1+\log(m+1)+12m^2h(x)\big).
$$

Finally [choose](Length.lean) $m=\lceil 16T(1+\log T)\rceil$.
The extra logarithm in the second term comes from the diagonal
cost of this progression.

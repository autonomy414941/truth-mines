# Counterexamples to Fili's conjecture on small totally p-adic integers

Fix a prime $p\ge7$. Let $F_p=\mathbb Q^{\mathrm{t}.p}$ be the field of
algebraic numbers all of whose conjugates lie in $\mathbb Q_p$. Write
$h$ for the absolute logarithmic Weil height.

[**fili_counterexample**](Counterexample.lean) refutes
[Fili, Conjecture 1, pp. 105–106](https://www.numdam.org/article/JTNB_2014__26_1_103_0.pdf).
Take $K=\mathbb Q$, $S=\{p\}$ and $L_p=\mathbb Q_p$. The conjectured
liminf over algebraic integers of $F_p$ is $\log p/(p-1)$. We construct
infinitely many distinct such integers with

$$
h(x)\le\frac{\log p}{p}<\frac{\log p}{p-1}.
$$

The ramification normalization discussed by
[Checcoli and Fehm, Remark 1.4](https://arxiv.org/abs/2101.08631)
has no effect in this case. Both indices equal one.

In fact for every $n\ge1$ there are infinitely many algebraic integers
of **exact** degree $n$ over $F_p$ with

$$
h(x)\le\frac{\log p}{pn}
<\frac{p\log p}{(p^2-1)n}<\frac{\log p}{(p-1)n}.
$$

This also disproves both suggested lower bounds in
[Dimitrov, §5.6, p. 24](https://arxiv.org/abs/1912.12545),
for all points and for integral points. Each liminf is the supremum of
infima after excluding arbitrary finite sets of algebraic numbers. The
proof uses [the full base field](../../Core/NumberTheory/TotallyPadic/Orbit.lean) and
[the normalized Mathlib height](../../Core/NumberTheory/Arith/AlgHeight/Defs.lean).
The actual values of the liminfs remain undetermined.

## The construction

The central step is to use **two different equations** for successive
preimages. The first builds infinitely many units in a fixed complex
annulus. Taking a final fiber of a second map over each unit gives
a height sum with no loss at infinity.

### Building units

Put $t=(p-1)/2$. Starting at $b=1$, take preimages $z$ under

$$
z^{2t}=1+pbz^t .
$$

At every finite place where $|b|=1$, the equation and its reciprocal
give $|z|=1$. At every p-adic embedding, the polynomial reduces to
$X^{p-1}-1$. The nonzero residue classes are simple roots, so
[Hensel lifting](UnitFiber.lean) gives all $p-1$ roots in $\mathbb Q_p$.

At a complex embedding suppose $1/3\le |b|\le3$. If $|z|>3$, then
$r=|z|^t>3^t>3p+1$, contradicting $r^2\le 1+3pr$. Apply the same
argument to $1/z$ with $-b$ in place of $b$. Thus every preimage
remains in the [same annulus](Annulus.lean). The set of such units
is infinite. Choosing one preimage per input defines an injection
from the set to itself that misses $1$, whose image under the forward
map is zero.

### A last fiber whose heights add exactly

For every such unit $b$ take all $p$ roots of

$$
x^p-x=pb.
$$

These roots are distinct totally p-adic algebraic integers by the
[full residue class argument](../../Core/NumberTheory/TotallyPadic/Hensel.lean).
At every complex embedding we have $|pb|\ge p/3>2$, whereas
$|x^p-x|\le2$ on the closed unit disk. Therefore
[every root has modulus greater than one](LastFiber.lean) there.
At infinity, the logarithms in the height add without any truncation.
Their sum at a given embedding equals $\log p+\log|b|$ by the constant
term of the polynomial. Since $b$ is a unit, the product formula gives

$$
\sum_{x^p-x=pb}h(x)=\log p.
$$

[This identity](Heights.lean) includes all $p$ roots, regardless of how
the equation factors over the field of $b$. Some root has height at most
$\log p/p$. Distinct inputs have disjoint fibers.

### Exact relative degrees

Every member $x$ of the last fiber has positive height by the
[Frobenius estimate](../../Core/NumberTheory/TotallyPadic/Local.lean) at relative degree one.
Some finite place has $|x|<1$, since otherwise the product formula and
expansion at infinity give height zero. The equation forces
$|x|=|p|$ there. Consequently this is [an embedding above p](Uniformizer.lean)
with valuation exactly one. For $w^n=x$ the constant term of the relative
minimal polynomial of $w$ has integral valuation $[F_p(w):F_p]/n$ at
that embedding. Hence the degree is $n$, by the
[radical argument](../TotallyPadic/Upper.lean). We have $h(w)=h(x)/n$.

## Comparison

[Petsche and Stacy, Theorems 1 and 2](https://arxiv.org/abs/1901.07661)
iterate $(X^p-X)/p$ starting over $1$ to approach $\log p/(p-1)$.
[Pottmeyer, Propositions 4.1 and 4.2](https://arxiv.org/abs/1802.05923)
uses $X^{p-1}-pX^k-1$ for examples of small units and gives the
smaller **infimum** upper bound $\log p/p$ via $X^p-X+p$. Infinitely many points are needed for the liminf. The
first inverse map above produces inputs that preserve the full height
saving of the single example on infinitely many disjoint fibers.

The proof reuses the [adelic and local machinery](../TotallyPadic/README.md)
from the relative height theorem, including the adaptation of the
[Alpöge–Anonymous–Claude characteristic-p calculation](https://github.com/Deicyde/alpoge-dec14/blob/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-11/src/P/M41683.lean#L12-L26).
All arguments are checked using the existing dependencies.

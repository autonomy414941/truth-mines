# Hadwiger covering via economical convex coverings

Let $H_d$ be the least integer $m$ such that every compact convex body $K$ with nonempty interior in $\mathbb R^d$ can be covered by $m$ translates of $\lambda K$ for some $0<\lambda<1$. All logarithms are natural.

**Theorem 1.** As $d\to\infty$,

$$
H_d\le 2^{d-1}d\bigl(\log d+\log\log d+O(1)\bigr).
$$

The implicit constant is absolute. In particular, $\limsup_{d\to\infty}H_d/(2^d d\log d)\le 1/2$. Theorem 2 of Gorodzha gives an upper bound with coefficient $1$ in this normalization. The factor $1/2$ comes from the exponent $(d-1)/2$ in the number of pieces in an economical covering. A single translate for the center of a piece will suffice for the entire piece after a common change of scale. [Gorodzha](https://arxiv.org/abs/2609.23913) · [Arya, da Fonseca and Mount](https://doi.org/10.1137/23M1568351)

**Theorem 2.** In dimensions six through eight the following bounds hold for arbitrary convex bodies. The new covers have common scale $1-10^{-7}/(d+3)$.

| $d$ | Arman–Bondarenko–Prymak | Gorodzha, equation (8), evaluated below | This work |
|---:|---:|---:|---:|
| 6 | 6,137 | 2,277 | **1,319** |
| 7 | 41,377 | 5,469 | **3,329** |
| 8 | 284,096 | 12,811 | **8,073** |

The middle column uses $\delta=1/32,1/39,1/45$, respectively, in the published expression $1+\lceil d[(2-2\delta)/(1-2\delta)]^d\log(4/\delta+2)\rceil$. Both the integer comparisons and the new finite bounds have rational certificates. [Arman–Bondarenko–Prymak, Theorem 1](https://doi.org/10.4153/S0008439525000384) · [Gorodzha, Proposition 3](https://arxiv.org/html/2609.23913v1#S4)

## A finite covering estimate

Suppose $A\subset K$ is a nonempty finite set. Fix $0<r<1$, put $T=rK$ and set $F=(1+1/r)^d$. For every set $S\subset A$ of $z>0$ uncovered points there is a vector $w\in S-T$ for which $w+T$ contains at least $\lceil z/F\rceil$ of them.

Indeed, $f=\sum_{a\in S}\mathbf1_{a+T}$ has support in $(1+r)K$. Integrating and applying Cauchy–Schwarz gives

$$
\sum_{a,b\in S}|(a+T)\cap(b+T)|=\int f^2
\ \ge\ \frac{z^2|T|^2}{(1+r)^d |K|}.
$$

Choose $a$ uniformly in $S$ and $t$ uniformly in $T$, independently. The translate $a-t+T$ contains $b$ precisely when $t+b-a\in T$. Its probability for fixed $a,b$ equals $|T\cap(T+a-b)|/|T|$. Translating this intersection by $b$ gives the intersection in the sum. Thus the expected count is at least $z/F$, which proves the claim. This argument uses the overlap of positive translates for asymmetric $K$ as well. [Gorodzha, Proposition 1 and Lemma 2](https://arxiv.org/abs/2609.23913)

If $|A|\le N$, the number left after $j$ steps is at most $z_j$, where

$$
z_0=N,\qquad z_{j+1}=z_j-\lceil z_j/F\rceil .
$$

The update is nondecreasing on integers since increasing $z$ by one increases the ceiling by at most one. Also $z_j\le Ne^{-j/F}$. Consequently $1+\lceil F\log N\rceil$ translates suffice.

## From centers to whole pieces

Translate $K$ so that its centroid is the origin. By Lemma 2.2 and Theorem 1 of Arya, da Fonseca and Mount, for $0<\epsilon\le1$ there are centrally symmetric pieces $Q_i$ with centers $a_i$ such that

$$
 K\subseteq \bigcup_{i=1}^N Q_i,\qquad
 2Q_i-a_i\subseteq(1+\epsilon)K,\qquad
 N\le C^d\epsilon^{-(d-1)/2}.
$$

The centroid normalization fixes the well-centeredness constant by Lemma 2.2. With expansion factor two, $C$ is absolute. The centroid of each symmetric piece is its center $a_i$. Each $a_i$ belongs to its piece, hence $b_i=a_i/(1+\epsilon)$ belongs to $K$. [Arya, da Fonseca and Mount, Theorem 1 and Lemma 2.2](https://arxiv.org/html/2303.08349)

Cover the finite set of $b_i$ by the estimate above. If $b_i\in w+rK$ and $x\in Q_i$, the point $y=(2x-a_i)/(1+\epsilon)$ lies in $K$. The same vector $w$ works for every such $x$, since

$$
x-\frac{1+\epsilon}{2}w
=\frac{1+\epsilon}{2}\bigl[(b_i-w)+y\bigr]
\in \frac{(1+\epsilon)(1+r)}{2}K .
$$

Thus one common rescaling of the translation vectors covers the union of the pieces. For $d\ge3$ choose $h=1/(d\log d)$, $r=1-h$, and $\epsilon=h/4$. The homothety ratio is $(1+h/4)(1-h/2)=1-h/4-h^2/8$, strictly between zero and one. The number of translates satisfies

$$
\begin{aligned}
\log N &\le d\log C+\tfrac{d-1}{2}(\log d+\log\log d+\log 4),\\
\log(F/2^d) &=d\log\!\left(1+\frac{h}{2(1-h)}\right)=O(1/\log d).
\end{aligned}
$$

It follows that $F=2^d(1+O(1/\log d))$. Substituting in $1+\lceil F\log N\rceil$ proves Theorem 1. This proof gives a scale depending only on $d$, also for bodies without any symmetry assumption.

## A projected lattice net for the finite bounds

Put $K$ in John's position and let $B$ be the Euclidean unit ball. Then $B\subseteq K\subseteq dB$. Ball's volume-ratio theorem gives $|K|\le V_d=d^{d/2}(d+1)^{(d+1)/2}/d!$, the volume of the regular simplex of inradius one. Write $\kappa_d=|B|$. For $d=6,7,8$ use the Schürmann–Vallentin lattice coverings by unit balls with respective density upper bounds $\theta_d=2.464806,2.900029,3.142207$. These are the upper inputs used by Arman, Bondarenko and Prymak, who add $5\cdot10^{-6}$ to each tabulated density in the final remark of their section on specific lattices. A unit-ball covering lattice with density at most $\theta_d$ has fundamental volume at least $\kappa_d/\theta_d$. [Ball](https://doi.org/10.1112/jlms/s2-44.2.351) · [Schürmann–Vallentin, Table 2](https://arxiv.org/abs/math/0403272) · [Arman–Bondarenko–Prymak](https://arxiv.org/abs/2404.00547)

Choose $0<u<1$, scale the lattice by $u$, and shift it uniformly over a fundamental cell. Retain centers whose closed $u$-balls meet $\partial K$. All such centers lie in $(1+u)K\setminus\operatorname{int}((1-u)K)$. Indeed $K+uB\subseteq(1+u)K$, and a center in $\operatorname{int}((1-u)K)$ has its entire $u$-ball in $\operatorname{int}K$. Integrating the count over shifts gives at most the shell volume divided by the fundamental volume of the scaled lattice. Therefore some shift has at most the following integer number of retained centers,

$$
\left\lfloor \frac{V_d\theta_d}{\kappa_d}
 \frac{(1+u)^d-(1-u)^d}{u^d}\right\rfloor.
$$

Project each retained center $b$ to its Euclidean nearest point $a$ in $K$. For every $x\in K$, $\langle b-a,x-a\rangle\le0$ gives $|x-a|\le|x-b|$. Since the lattice balls cover space, the projected set $A$ lies in $K$ and $\partial K\subseteq A+uB$. This is the dimension-independent part of the [five-dimensional boundary net](../hadwiger-covering-d4/README.md).

Set $\eta=10^{-7}$ and $r=1-u-\eta$. Use the finite covering estimate on $A$. The table gives certified upper integers $N$ for the shell count, then the first step at which the recurrence started at $N$ reaches zero. The verifier replaces $\pi$ by a strict rational lower bound in $\kappa_d$ before taking the floor.

| $d$ | $u$ | $N$ | Steps |
|---:|---:|---:|---:|
| 6 | $245/2500$ | 177,919,585 | 1,319 |
| 7 | $202/2500$ | 23,521,149,494 | 3,329 |
| 8 | $170/2500$ | 3,803,928,871,120 | 8,073 |

The translates $w+(r+u)K$ cover $\partial K$ since $uB\subseteq uK$. For full-body coverage set $s=1/(d+3)$ and let $p$ be the gauge of $K$. Every chosen $w=a-t$, with $a\in K$ and $t\in rK$, satisfies $p(-w)\le d+r$ because $-K\subseteq dB\subseteq dK$. For $x\in K$ let $q=p(x)$. If $q\ge s$, write $y=x/q$ and choose $w$ covering $y$ on the boundary. Then

$$
p(x-sw)=p\bigl((q-s)y+s(y-w)\bigr)\le q-s+s(1-\eta)\le1-s\eta.
$$

If $q<s$, any selected $w$ gives $p(x-sw)<s(1+d+r)<1-s\eta$, since $r<1$ and $\eta<1$. This proves Theorem 2 with the asserted common scale.

## Literature and verification

The December 2, 2026 search record lists the arXiv, GitHub and other automated searches. A separate DataCite search of Zenodo titles for “Hadwiger Covering” returned two DOI records for the same 24-cell work. Prymak’s December preprint was located separately. Gorodzha's preprint and its Lean formalization give the general asymptotic comparison above. The explicit finite comparison uses equation (8) of that preprint. The cited integer values are evaluations at displayed parameters. Aiger, Har-Peled and Žužić study dimension three. In dimension four, Prymak studies centrally symmetric bodies and a Zenodo record gives a certificate for the regular 24-cell. [Search record](prior-work.md) · [Gorodzha's formalization](https://github.com/egor1729/hadwiger-lean) · [Aiger–Har-Peled–Žužić](https://arxiv.org/abs/2611.32334) · [Prymak](https://arxiv.org/abs/2612.00234) · [24-cell certificate](https://doi.org/10.5281/zenodo.24648204)

Run the three verifiers from this directory with Python 3.

```sh
python3 verify.py
python3 audit_finite.py
python3 verify_adfm_hadwiger.py
```

The first program uses rational bounds from Machin's formula, the unit-ball volume recurrence and an integer square root. It verifies both sides of each comparison ceiling by bracketing the exponential between a Taylor polynomial and its rational remainder bound. The uniform result follows from the center identity and the two displayed analytic estimates.

The two independent programs reproduce the finite bounds and test the center identity and greedy argument on asymmetric bodies. [Independent verification and negative controls](AUDIT.md)

# Exact degree growth on signed antiparallel twists

The maximum Jones–Vassiliev degree of a signed antiparallel twist family is
attained at a corner, where all crossings at each site have the same sign.
Its exact value is determined by the mixed crossing differences of the
original diagram. If two seed crossings have a one-component oriented double
smoothing, twisting them to odd lengths $L_u,L_v$ forces degree at least
$2(L_u+L_v)$ at one of the four corners. Length $1$ at a site varies the sign
of the original crossing.

This gives an obstruction to the residual initialization step in the claimed
proof of Jones unknot detection in Carmi and Cohen, arXiv:2606.22410v1. The
obstruction applies even when the seed knot has Jones polynomial $1$.

## Exact degree formula

Write $x=t^{1/2}$ and $p=x-x^{-1}$, with $V_{\bigcirc}=1$ and
$x^{-2}V_+-x^2V_-=pV_0$. Denote the degree in $p$ of the Jones–Vassiliev
polynomial by $d$, using the normal form $F=a(p)+xb(p)$. If a nonzero Laurent
polynomial $F$ has least and greatest exponents $\ell,h$ in $x$, then

$$
d(F)=\max(-\ell,h-1). \tag{1}
$$

Indeed, the polynomials $p^q,xp^q$ for $0\le q\le d$ give an integral basis
of the Laurent polynomials supported in $[-d,d+1]$. Starting from $1,x$,
the two new basis elements $p^d,xp^d$ give the new extreme coefficients
$(-1)^d$ at $-d$ and $1$ at $d+1$, respectively. Set $d(0)=-\infty$.

Select $k$ crossings in disjoint disks of an oriented diagram. Replace each
by an ordinary antiparallel two-strand twist of length $L_i=2m_i+1$, with the
endpoint pairing of the seed crossing. Here antiparallel means that the strands
are oriented oppositely in the twist rectangle. At site $i$, let $j_i$ of its
crossings be positive, for $0\le j_i\le L_i$. The Jones polynomial $P(\mathbf j)$
depends only on these counts. Each disk contains a two-strand braid, and words
with the same net exponent are equivalent by Reidemeister II. The values
$j_i=m_i,m_i+1$ reduce to the original negative and positive crossings.

For $S\subseteq\{1,\ldots,k\}$, let $D_S$ be the mixed difference of seed
polynomials in the sites in $S$, positive minus negative in each coordinate,
with all sites outside $S$ negative. Thus $D_{\varnothing}$ is the
all-negative seed polynomial. Then

$$
\max_{\mathbf j}d(P(\mathbf j))=
\max_{S\subseteq\{1,\ldots,k\}}
   \left(d(D_S)+2\sum_{i\in S}(L_i-1)\right). \tag{2}
$$

The left side is unchanged if each $j_i$ is restricted to $0$ or $L_i$.

Fix the other sites and abbreviate $P(\mathbf j)$ by $P_j$ along site $i$.
Oriented smoothing at the varying twist crossing caps the two strands on
either side. Remove the remaining crossings as curls, starting nearest each
cap. Thus the smoothing has the same Jones polynomial $S_0$ for every choice
of signs and position of the smoothing. The skein relation gives

$$
P_{j+1}=x^4P_j+x^2pS_0,\qquad
P_{j+1}-P_j=x^{4(j-m_i)}(P_{m_i+1}-P_{m_i}). \tag{3}
$$

Let $W_i(m_i)=0$ and $W_i(j+1)-W_i(j)=x^{4(j-m_i)}$.
Barnett uses the same one-site skein recurrence for odd twists on a trefoil.
Telescoping (3) one coordinate at a time gives

$$
P(\mathbf j)=\sum_S D_S\prod_{i\in S}W_i(j_i).
$$

Each $W_i(j_i)$ has support in $[-4m_i,4m_i]$. This proves the upper bound
in (2). For the lower bound, take the mixed difference in $S$ using endpoints
$0,L_i$, holding the other coordinates at $m_i$. The result is

$$
D_S\prod_{i\in S}\left(\sum_{r=-m_i}^{m_i}x^{4r}\right).
$$

If $D_S\ne 0$, the extreme terms of the product extend its least and greatest
exponents by $4\sum_{i\in S}m_i$ in opposite directions. The degree of the
difference cannot exceed the maximum over the grid. To restrict the maximum
to corners, first take a single twist line. By (3), $P_j-P_0$ has support
inside the exponent interval of $P_{L_i}-P_0$, because the extreme terms of
the full geometric sum are nonzero. If the full difference is zero, the line
is constant. Hence every interior degree is bounded by the maximum of the
two endpoint degrees. Apply this one coordinate at a time.

A single twist line is either constant or has pairwise distinct Jones
polynomials, since each nonempty geometric sum is nonzero. In the latter
case at most one net twist has Jones polynomial $1$.

## One-component double smoothing

Let $u,v$ be two crossings of a knot diagram whose oriented double smoothing
has one component. Each single smoothing gives two components. Write
$a=x-1$ and let $\Delta_u,\Delta_v$ denote crossing differences at the seeds.
The coefficient of $a^2$ in $\Delta_u\Delta_v V$ is $-12$.

Rearrange the skein relation to give
$\Delta_u V=(x^4-1)V_{u-}+x^2pV_{u0}$. For a crossing difference of two knots,
the constant term vanishes and the linear coefficient is
$4\cdot 1+2\cdot(-2)=0$, using $V(1)=(-2)^{\mu-1}$ for a link with $\mu$
components. For the difference at $v$ after smoothing $u$, the linear
coefficient is $4\cdot(-2)+2\cdot 1=-6$. Taking the $v$ difference of the
rearranged relation therefore gives $-12a^2+O(a^3)$. The same coefficient
follows from the symbol skein recursion in Carmi and Cohen's Lemma 3.18
together with the component-count formula in Lemma 3.4.
[Carmi–Cohen, v1](https://arxiv.org/html/2606.22410v1)

Each knot polynomial is $1$ at a primitive third root of $t$. For a skein
proof, take $x=e^{\pi i/3}$. Then $x^{-2}-x^2=-p$ and the unlink values
are $(-1)^{\mu-1}$. Oriented smoothing reverses the parity of $\mu$, so
these proposed values satisfy the specialized skein relation. Induction
on the number of crossings, using crossing changes to an unlink and the
fewer crossings in each smoothing, establishes the formula on all diagrams.

Thus the mixed difference $D_{\{u,v\}}$ is nonzero and divisible by
$(t-1)^2(t^2+t+1)$ in $\mathbf Z[t,t^{-1}]$. Its $t$-exponent span is at least
$4$. A polynomial in $t=x^2$ with $d\le3$ has $x$-support in $[-3,4]$ and
$t$-exponent span at most $3$. This gives $d(D_{\{u,v\}})\ge4$ and (2) gives
the lower bound $2(L_u+L_v)$. Evaluating the two geometric sums at $x=1$ also
gives the exact quadratic coefficient $-12L_uL_v$ of the mixed difference
of the four corners.

## Consequence for the residual cap

Suppose every diagram obtained by assigning signs to $s$ marked crossings
has degree at most $B$ and $P$ is the Jones polynomial after smoothing all
$s$. Iterating the skein relation writes $p^sP$ as a signed sum of the parent
polynomials multiplied by $x^q$ with $|q|\le2s$. The result has support in
$[-B-2s,B+2s+1]$. Since multiplication by $p^s$ extends the two extreme
exponents by $s$, (1) gives $d(P)\le B+s$. With the other signs fixed,
the inequality applies pointwise to a residual sign family. Barnett uses
the two-smoothing case for the trefoil.

Carmi and Cohen's Proposition 5.12 (G4) identifies the residual cube after
two clasp smoothings with an ordinary antiparallel twist. Conditions
(G5)–(G8) identify the two middle sign states with the two signs of the
original crossing and give the exterior $v$-sign face and its smoothing.
Definition 6.3 selects $v$ so the double smoothing of $u,v$ has one
component. The geometry in Proposition 5.12 and the degree assertion in
Lemma 5.8 are independent of the hypothesis $V_K=1$. Theorem 5.11 Step 2
invokes Lemma 5.8 to bound the entire residual cube over both exterior
$v$ signs by $\widehat B+2$, where $\widehat B=3c(K)+11$ and
$L_u>\widehat B+2$. Formula (2) with $L_v=1$ forces degree at least
$2L_u+2$ on that cube. Consequently, a cap before the two clasp smoothings
would have to be at least $2L_u$. The geometric and degree-cap assertions
used together in that step are incompatible at every admissible pair.
The contradiction concerns the proof route to Theorems 6.8 and 6.9.
[Carmi–Cohen, v1](https://arxiv.org/html/2606.22410v1)

Caleb Barnett previously found the obstruction for a trefoil host and
certified degree $2L+5$ for its positive odd twists. Formula (2) covers
arbitrary seed diagrams and multiple twist sites. It uses an antiparallel
skein specialization related to the multivariate twist-bracket of
Champanerkar and Kofman, Proposition 2.1 and Sections 2.1–2.2.
[Barnett, obstruction draft](https://github.com/barnettcaleb1/jones-unknot-research/blob/61201f734fa8dd89c45187aa70a977e12719ef8a/archive/work/paper/carmi-cohen-obstruction/main.tex) ·
[Champanerkar–Kofman](https://msp.org/agt/2006/6-4/agt-v6-n4-p03-s.pdf)

## Replay

From this directory, run the standard-library verifier.

```sh
python3 -E -B -O verify.py
python3 -E -B -O verify_states.py
```

The verifier closes two-strand bracket tangles over integer Laurent
polynomials in $A$, normalizes by the writhe, and substitutes $x=A^{-2}$.
The host is the closure of the two-strand braid with three positive
crossings, with rotated twist stacks substituted at marked crossings.
The program checks the exact maximum, corner and endpoint formulas, the
two-crossing mixed Taylor coefficient, the mirror, and the oriented skein
recurrence. The default length $23$ gives degrees $51$ and $52$ for the
two chiralities. Equations (1)–(3) establish the general result.

The second program resolves every crossing and counts the closed curves
in each resolution by graph traversal. It compares the resulting Laurent
polynomials with the tangle calculation on 184 signed diagrams. It also
counts the seed components before smoothing, after each single smoothing,
and after both.

The following controls each exit with status 1.

```sh
python3 -E -B -O verify.py --cap 22
python3 -E -B -O verify.py --mixed-coefficient 0
```

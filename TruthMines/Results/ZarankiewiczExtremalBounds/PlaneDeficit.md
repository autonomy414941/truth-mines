# Zarankiewicz numbers below the projective-plane order

Write $z(n;2)$ for the maximum weight of a rectangle-free $n$ by $n$ binary matrix.
Here a rectangle consists of four ones at the intersections of two distinct rows and two distinct columns.

## A uniform upper bound

Put $N=q^2+q+1$ and $n=N-t$. [Deleting $t$ points and $t$ lines](PlaneIncidence.lean) from a projective
plane leaves $(q+1)(N-2t)$ incidences plus the incidences in the deleted block.
[Dybizbański, Dzido and Radziszowski, Theorems 2–3](https://arxiv.org/pdf/1303.5475#page=4)
give constructions through $t=4$ and matching upper bounds through $t=3$.
The [four-deletion result](https://github.com/tomato414941/truth-mines/pull/218) covers their Conjecture 5.

[PlaneDeficit.lean](PlaneDeficit.lean) bounds the same correction term for **every**
rectangle-free matrix, without assuming that it embeds in a plane or that a plane
exists. Take integers $4\le t$, $t^2\le q$ and $m\ge1$ with
$m^2+m+1\le t\le m^2+3m+3$. These intervals meet at consecutive endpoints.
Then `zarankiewicz_below_plane` proves

$$
z(N-t;2)\le(q+1)(N-2t)+\lfloor R\rfloor,\qquad
R=\frac{t(m^2+3m+t+1)}{2(m+1)}.
$$

Here $R$ is the [Roman pair-count bound](https://arxiv.org/pdf/2202.05507#page=2)
at the **small order** $t$ with tangent index $m+1$. Applying the pair count
directly at order $n$ with index $q$ gives $(q+1)n-nt/(2q)$ before rounding.
If $t>4$ and both interval inequalities are strict,
`zarankiewicz_below_plane_strict` improves the correction to $\lceil R\rceil-1$.
This saves one whenever $R$ is integral.

## Exact values

Each row gives $z(N-t;2)=(q+1)(N-2t)+c$ under **both** $q\ge t^2$
and the indicated field condition. In the last row $p$ is prime and $a,b$ are positive.

| $t$ | $c$ | Field condition | Proof |
| ---: | ---: | --- | --- |
| $5$ | $12$ | $q$ a prime power | [Grid with one corner omitted](PlaneDeletions.lean) |
| $6$ | $16$ | $q$ a prime power | [Grid with a diagonal](PlaneDeletions.lean) |
| $9$ | $29$ | $q=3^b$ | [Keep four points and four lines](TernarySubplane.lean) |
| $10$ | $34$ | $q=3^b$ | [Keep three points and three lines](TernarySubplane.lean) |
| $12$ | $45$ | $q=3^b$ | [Keep one incident pair](TernarySubplane.lean) |
| $s^2+s+1$ | $(s+1)t$ | $s=p^a$, $q=p^b$, $a\mid b$ | [Delete a subplane](Subplane.lean) |

The last family allows unbounded $t$. The proof constructs a field embedding and
checks that it preserves and reflects incidence. More generally, keep sets $A,B$
of $r$ points and $r$ lines in the subplane. Then $t+r=s^2+s+1$ and the
construction has correction $(s+1)(s^2+s+1)-2r(s+1)+e(A,B)$, where $e$ counts incidences.
For $s=3$ the three displayed partial deletions use $e=9,6,1$ respectively.
They attain the strict bound since $R=30,35,46$ respectively.

## How the upper bound transfers

Write the matrix weight as $(q+1)(N-2t)+w$. It suffices to consider $w\ge R\ge2t$.
Let $h$ count rows with degree above $q$, let $P$ and $D$ be the sums of
$(d-q)_+$ and $(q-d)_+$ over row degrees $d$, and put $G=P-h$. Thus
$P=n-t(q+1)+w+D$. For a column of degree $d$ let $x$ count its incidences
with these $h$ rows.

1. [PlaneConcentration.lean](PlaneConcentration.lean) combines the second moment
   $(qh+P)^2\le n(h^2+(q-1)h+P)$ with the neighbourhood bound on $\sum xd$.
   First $P\le n$ on each side, then $4h>n$. Substituting into the moment gives
   $(q+t)P+(q-t-2)G\le nq$, hence $w+D\le t^2$ and $G\le t^2$.
   A degree of at least $q+3$ would require more deficit than the opposite side has.
2. [PlaneTangents.lean](PlaneTangents.lean) sets $b=q+1-t$ and applies
   $2px\le x(x-1)+p(p+1)$ with $p=b+m,b,b-m$ for $d\le q,d=q+1,d=q+2$
   respectively. The third tangent controls $G$. Set $U=m(2b+m+1)$ and
   $L=m(2b-m+1)$. Transpose if needed so that $Uh+LG-2m(q-1)D$ is at
   most its column analogue. This lets us use row counts throughout the summed bound.
3. [PlaneDeficit.lean](PlaneDeficit.lean) substitutes $h=n-t(q+1)+w+D-G$.
   With $u=(m+2)t$, $C=m^2+m+1$ and $A=2w+D-G+1-m^2-3m-4t$, the result is

$$
2(m+1)(b+m)(w-R)\le
(w-u)(w-u+C)+(A-2(b+m))D-(A+L)G.
$$

The concentration bounds give $-L\le A\le2(b+m)$, so both error terms are
nonpositive. The roots $u-C,u$ bracket $R$, strictly in the stated interior
case. For $R\le w\le u$ this excludes $w>R$ and also excludes $w=R$ in the
interior case. For $w>u$, use $w-u+C\le t^2<2(m+1)(b+m)$ and $w-u\le w-R$.

## Verification

Run the following commands at the repository root.

```bash
lake build TruthMines.Results.ZarankiewiczExtremalBounds.TernarySubplane
python3 -B tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Results/ZarankiewiczExtremalBounds/{HighRows,PlaneConcentration,PlaneTangents,PlaneDeficit}.lean \
  TruthMines/Results/ZarankiewiczExtremalBounds/{PlaneIncidence,PlaneDeletions,Subplane,TernarySubplane}.lean
```

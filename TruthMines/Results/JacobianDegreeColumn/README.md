# A lower bound for the degree gcd of a plane Keller pair

Let $K$ be a field of characteristic zero. Suppose that a pair of polynomials
over $K$ has nonzero constant Jacobian and total degrees $(gm,gn)$, where
$g>0$, $m\ge2$ is even and $n=3m-1$. [Main](Main.lean) (canonical claim in [Statement.lean](Statement.lean), proof in [Solution.lean](Solution.lean)) proves that
**$g\ge35$** in `TruthMines.JacobianDegreeColumn.exclude_even_column`.
Since $\gcd(m,n)=1$, $g$ is exactly the greatest common divisor
$\gcd(\deg P,\deg Q)$. For instance the result rules out the pairs
$(56,140)$ and $(112,308)$ at $g=28$. It concerns only these degree
ratios. It does not settle the plane Jacobian conjecture.

## Context

[Guccione, Guccione and Valqui, Corollary 5.21](https://arxiv.org/pdf/1401.1784#page=29)
gives a normalization for the existence of a minimal pair. Here we start
with any given Keller pair having these total degrees. No minimality,
coordinate choice or information about the support is assumed.
The existence statement alone gives no control over the two individual
degrees of an arbitrary input pair.

The case $g=28$ occurs in [Guccione, Guccione, Horruitiner and Valqui,
§5, row F11](https://arxiv.org/pdf/1708.07936#page=25).
The authors of the [revised intersection-number paper](https://arxiv.org/pdf/1708.09367#page=1)
explain why their earlier argument for excluding infinite families did
not go through. The preprint of
[Niedbala Giraudin, Theorem 1.2 and §7](https://hexagonmath.org/pdf/2611.00717v1)
treats one shape for $(56,140)$ under additional standing data. At $m=4$ and $g=28$ the
degrees $(112,308)$ occur in reverse order in the open row of the
[24-sheet problem for Orevkov maps](https://github.com/royvanrijn/jacobian-research/blob/main/research/jacobian/monodromy-theory/OREVKOV_SMALL_BOUNDARY_DATA.md).
Interchanging the two polynomials reverses the sign of the Jacobian, so
the degree exclusion also applies in that order. Any conclusion about
sheet counts would require separate geometric hypotheses.

The [even F11 exclusion](../JacobianF11/README.md) applies to a specified
supporting line, face and endpoint. The task here is to get all the way to
that face from the total degrees. The proof below is a direct descent using
the [Laurent central theorem](../../Core/Algebra/Polynomial/PlanarJacobian/LaurentCentralTheorem.lean).
It makes no appeal to the completeness of a published list of chains.

## Faces and multiplicities

The [scalar extension](Main.lean) to an algebraic closure preserves both
supports and the nonzero constant Jacobian. A face in direction $(r,s)$
consists of the terms maximizing $ri+sh$ on exponent pairs $(i,h)$.
Use primitive directions with $r>0$ and $e=r+s>0$. Setting $x=1$ on a
face preserves all coefficients since its weight and $h$ determine $i$.

Suppose two faces have weights $md,nd$ with $(m+n)d>e$.
Their bracket vanishes. As $m,n$ are coprime, the dehomogenized faces are
scalar multiples of $B^m,B^n$. [Central](Central.lean) uses the Laurent
central theorem to obtain a
homogeneous element of weight $e$ whose bracket with the leading form of
the first component equals that leading form. Setting $x=1$ and removing
the power of $B$ gives

$$
dBT'-eB'T=cB,\qquad c\ne0.
$$

* At a root $z$ of multiplicity $k$ in $B$, writing $B=(Y-z)^kH$
  gives $T(z)=0$ and $(d-ek)T'(z)=c$. In particular $ek\ne d$.
* Put $h=\deg B$ and $t=\deg T$. If $t\ge2$, comparison at degree
  $h+t-1$ gives $dt=eh$. The weight of the leading monomial of $T$
  implies $r\mid t-1$.
* If $eh>d$, some root has $ek>d$. Otherwise the sum of $e$ times the
  multiplicities over the distinct roots would be strictly less than
  $dt\le eh$. When $t\le1$ a nonconstant $B$ has just one distinct root.
  These observations also exclude $eh=d$.

## Starting from ordinary polynomials

[Total](Total.lean) identifies the top faces for weight $(1,1)$ directly
from the definition of total degree. [Positive](Positive.lean) and
[Axis](Axis.lean) deal with the subsequent changes in ordinary coordinates.

At a positive face of weight $(1,s)$ with basic degree $d\le34$,
the point of highest second exponent is $(d-sh,h)$ up to the factors
$m,n$. If $eh<d$, interchange the variables. This gives a lower endpoint
$(h,d-sh)$ with first coordinate smaller than the second. If $eh>d$,
translate $y$ by $zx^s$ at a root with $ek>d$. The lower endpoint is
now $(d-sk,k)$, again with smaller first coordinate. The initial
direction is $(1,1)$ with $d=g$.

A positive first coordinate gives a vertex $(a,b)$ with
$0<a<b$, $a+b\le34$. If it is zero we have
$(0,b)$ with $b\le34$. Follow this vertex to the next, strictly smaller
slope $s/r$. On the new edge a point $(i,h)$ of one component with
multiplier $l=m$ or $n$ satisfies $h<lb$ and $ri=s(lb-h)$, so $s\ge0$.
If $s=0$, the bounds force both polynomials to be independent of $x$.
Thus $s>0$ and $i\ge1$, whence $r\le lsb$. The basic weight is $sb$
and $(m+n)sb>r+s$. If $s>1$, the identity
$st=r+s$ is impossible for coprime $r,s$. Thus $T$ has degree at most
one and the basic form is a pure translated power. Its adjacent coefficient
forces $r=1$. Translate and continue at the smaller slope.

If $s=1$, interchange variables to get weight $(1,r)$ with basic degree
$b$. The face now has a positive second exponent off the old vertex.
The preceding positive-face argument applies. A new pure vertex either
reduces $b$ or returns to slope one from a larger slope. This terminates
by descent on the height and then on an integral upper bound for the slope.

## The descent in Laurent coordinates

Record the common vertex $(b-j,b)$ as the state $(j,b)$ with $j>0$.
We allow negative first
coordinates in later charts. Take the first outgoing direction $(r,s)$ of
smaller slope. [Vertex](Vertex.lean) obtains it by maximizing the required slope over the
finitely many terms below the two tips in second exponent. Such terms
exist since the constant term of the bracket requires second exponents
summing to one. Set

$$
e=r+s,\qquad d=eb-rj.
$$

The bracket forces $(m+n)d\ge e$. Multiplying by $b$ gives
$((m+n)b-1)d\ge rj>0$, hence $d,e>0$.
When $(m+n)d>e$, we have $\deg B=b$. A pure translated power has $r=1$
and is removed by translation at a strictly smaller integral slope.
Otherwise there are at least two distinct roots, $t\ge2$, and
$d(t-1)=rj$ gives $d\mid j$ since $r\mid t-1$.
There is a second restriction, $d\nmid e$. Indeed, as proved in [Roots](Roots.lean), if $e=dk$ then
$B^k$ solves the homogeneous equation and has degree $t$. Subtracting
an appropriate scalar multiple of $B^k$ from $T$ gives a new solution
of smaller degree. It must still vanish at all roots of $B$ and so must
still have degree $eb/d$, a contradiction.

Suppose the multiplicity at zero is $k_0$. The lattice spacing of the
two faces gives $r\mid m(b-k_0)$ and $r\mid n(b-k_0)$, hence
$r\mid b-k_0$. Each nonzero root of multiplicity $k$
accounts for $rk$ degrees, since the corresponding factor in the face
depends on $Y^r$ and the power map is unramified at nonzero roots.
In particular $rk\le b$.

The [root choice](Selection.lean) uses these two lattice restrictions,
proved in [Spacing](Spacing.lean). The outgoing face contains a term lower than the tip, so $k_0<b$.

* If $ek_0>d$ and either $e\le d$ or $r\nmid b$, follow zero.
  The new first coordinate is determined by the old supporting line,
  giving state $((ek_0-d)/r,k_0)$.
* Otherwise choose a nonzero root $z$ of multiplicity $k$ with $ek>d$.
  When $ek_0<d$ such a root exists by the sum of multiplicities,
  and $r\mid b-k_0$ gives $b\bmod r\le k_0$. In the other case $e>d$ and $r\mid b$,
  so every nonzero root works. Thus $e(b\bmod r)<d$ in both cases.
  Use $x=X^r,\ y=X^{1-r}Y+zX^s$. [Ramification](Ramification.lean) and [Cut](Cut.lean) verify its constant
  Jacobian $r$ and transport the supporting line. The face has new weight $(1,e-1)$ and the state is
  $(ek-d,k)$.

Both proper transitions strictly reduce $b$. In the equality case
$(m+n)d=e$, the constant bracket needs a term of second exponent zero
on one face. Thus $r\mid md$ or $r\mid nd$. With
$D=(m+n)b-1$ we have $Dd=rj$, so $D$ divides $mj$ or $nj$.
Using $n=3m-1$, this implies that $D$ divides $(b+1)j$ or $(b-3)j$,
respectively. For $m\ge17$ and $1\le j\le32$ we have $D>(b+1)j$.
The remaining possibility $b=3$ and $D\mid nj$ forces $4\mid j$.

## Finite proof and last edge

[Arithmetic](Arithmetic.lean) supplies a set of 292 states in the range
$1\le j\le32$, $1\le b\le33$. The bit masks are witnesses. The kernel
checks admission of all 272 initial states, the numerical exclusions at
terminal weights and closure under the allowed proper transitions. The test covers even
$2\le m\le16$ directly and the $b=3$ divisibility case above. Each proper transition stays in the set away
from $(14,21)$, with one exception.

That exception starts at $(14,21)$, has $(r,s)=(7,-2)$ and selects
a nonzero root of multiplicity three. The equality $7\cdot3=21$
exhausts the basic degree. This vertex can only be initial, up to pure
translations. Those translations in the initial chart have $r=1$ and
$s\ge0$, preserving polynomiality. [LastFace](LastFace.lean) gives
the entire face polynomial by divisibility and equality of degrees.

The two global column bounds in [Guard](Guard.lean) use **both** incident
directions. For a component with multiplier $l=m$ or $n$, the outgoing
inequality $7i-2h\le 7l$ gives $i\le 7l$ whenever $h\le21l$.
For $h>21l$, the incoming bound at positive slope gives $i<7l$.
After a translation at slope zero the first component has a strict corner
at $(7m,21m)$, and the second component still satisfies $i\le7n$.
Its tip then gives equality of the first degree with $7n$.
Together these facts justify the invocation of the even F11 exclusion.

[Transition](Transition.lean) and [Descent](Descent.lean) connect the
arithmetic to the polynomial pairs. Both descents use the lexicographic
order on the height and a natural upper bound for $(r+s)/r$. A proper
step can reset this bound. A pure translation at the same height reduces
it since the outgoing ratio is integral and strictly smaller.

# The Stanley depth of a quotient by ordinary powers can oscillate

Over any field let $S$ have nine variables $u,v,a_1,a_2,b_1,b_2,p,q,r$.
Write $A=(a_1,a_2)$, $B=(b_1,b_2)$ and $C=(p,q,r)$. There is a fixed
nonzero proper monomial ideal $I$ for which, at every positive integer $k$,

$$
\operatorname{sdepth}(S/I^k)\ge 2 \quad\Longleftrightarrow\quad k\text{ is odd}.
$$

In particular the sequence does not converge. This refutes the
**quotient** version of the ordinary-power stabilization conjecture
stated at the start of [Seyed Fakhari, Section 4.1](https://arxiv.org/pdf/1906.00262#page=12).
The distinction matters because [Conjecture 2.7 in the same survey](https://arxiv.org/pdf/1906.00262#page=4)
displays the sequence for the ideals $I^k$. That version is separate.
For comparison, [Theorem 4.4 on symbolic powers](https://arxiv.org/pdf/1812.03742#page=11)
proves convergence on both sides for squarefree monomial ideals. The
[compact face theorem](../Results/StanleyLimits/README.md) determines the limits
for integral closures of ordinary powers. Here the holes in the ordinary
powers control the behavior.

## The ideal

Take the sum of the following products, using ordinary ideal multiplication.

| Anchor factor | Label factor |
| --- | --- |
| $(u,v)^4$ | $AB + A^2 C$ |
| $(u^4,u^2v^2,v^4)$ | $A^2$ |
| $uv(u,v)^2$ | $B^2 C$ |
| $(u^3v,uv^3)$ | $B^2$ |

Write $i,j$ for the exponents of $u,v$ and $a,b,c$ for the total exponents
in the blocks $A,B,C$. The monomial belongs to $I^k$ exactly when

$$
 i+j\ge 4k,\qquad a+b\ge 2k,\qquad i+a\ge k,\qquad j+a\ge k
$$

and, **only if** $i+j=4k$ and $c=0$, both implications below hold.

$$
 b=0 \implies i\equiv 0\pmod 2,\qquad
 a=0 \implies i\equiv k\pmod 2.
$$

[Model](Model.lean) defines $I$ by this test at $k=1$. To check the table
at that index, if both $a,b$ are positive the mixed term applies. If
$b=0$ we need two units of $A$ and either a $C$ variable or an even
anchor choice among $0,2,4$. If $a=0$ we need two units of $B$ and
both anchors positive. An anchor choice in $1,2,3$ works with $C$,
and an odd choice is needed without it. With slack in $i+j$ either
required parity is available in its respective case.

[Power](Power.lean) proves the formula for **ordinary** multiplication.
The conditions are additive. For the converse at $k\ge 2$, remove one
factor using the following rule.

* If $a>k$, remove two units of $A$ and four units of the larger anchor.
  The remaining $A$ degree is at least $k-1$ and the parity of $i$ is
  unchanged.
* If $a<k$, both anchors are positive and $b>k$. Remove two units of $B$,
  three units of the larger anchor and one of the smaller. The larger
  anchor had at least $2k$ units. The parity of $i$ changes with that
  of the power index.
* If $a=k$, remove one unit from each block and any four anchor units.
  Both remaining blocks have degree at least $k-1$, so neither parity
  constraint applies.

## The odd powers

Fix the anchor exponents. Away from the two parity exceptions, the
standard monomials are exactly those failing a linear inequality.
They are unrestricted on $C$. At minimum anchor degree there is one
extra plane when $k$ is odd. If $i$ is odd take the entire $A$ plane
with $b=c=0$, and if $i$ is even take the entire $B$ plane with $a=c=0$.
This assignment includes the origin of the plane, even where an
inequality already failed.

After removing the plane, the remaining nonempty fibers on $C$ are full
or punctured at zero. The latter split into four spaces. Either all three
exponents are positive or a unique cyclically consecutive pair is
positive then zero. Each space has at least two free coordinates.
[Background](Background.lean) clamps the other coordinates at $4k+1$
and frees any coordinate reaching that value, giving only finitely many
bases. [Planes](Planes.lean) and [Odd](Odd.lean) verify disjointness and
coverage for every exponent.

## The even powers

Take $i=k+1$, $j=3k-1$. Both planes are now standard. At either point
$a_1^{2k}$ or $a_2^{2k}$ in this slice, increasing a coordinate outside
$A$ by one enters $I^k$. Thus in a partition of depth at least two,
each of these two points must be covered by a space with free set
exactly $A$. Those spaces intersect at the coordinatewise maximum,
so they coincide and contain the coordinatewise minimum, the origin
of the slice. The two analogous points on $B$ force that same origin
into a space with free set $B$, a contradiction.
[Origin](Origin.lean) and [Even](Even.lean) prove this directly.

## Formal scope

[Theorem quotient_oscillation](Oscillation.lean) supplies a nonempty
upward closed exponent family excluding zero. It checks existence of a
finite decomposition at **every** positive power and the displayed
threshold equivalence for all powers. [ordinary](../Core/Combinatorics/StanleyDecomposition.lean)
takes sums of exponents for products, with the whole orthant at power
zero. [Decomposes](../Core/Combinatorics/StanleyDecomposition.lean) requires each translated
coordinate orthant to lie in the complement and each standard exponent
to belong to exactly one space.

The external dictionary is the usual monomial basis in the fine
multigrading. A homogeneous generator is a scalar multiple of one
standard monomial. It generates a free space over a set of variables
if every increase in those variables stays standard. Unique coverage
of the basis gives the direct sum condition. Thus the threshold is
precisely existence of a partition with at least two free variables
in every space. Since the depths are integers, alternating across this
threshold precludes convergence.

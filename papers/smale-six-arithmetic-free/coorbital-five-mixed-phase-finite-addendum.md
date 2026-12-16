# The remaining one-primary exceptional weights form a finite set

**Draft author candidate.** For five positive normalized coorbital
weights, only finitely many weight vectors can support a nonisolated
physical five-site stationary point. This closes the curve part of the
one-primary boundary obstruction for six-body finiteness. The finite set
has not been computed or excluded. Nothing here treats the interior of
the six-positive-mass simplex.

The [common-phase result](coorbital-five-common-phase-finite-addendum.md)
already confines common phases to finitely many weights. We treat the
mixed phase by imposing reality of both the phase ratio and the physical
critical value, not by relying on a real root of either condition alone.

## The reflected shape over a stationary curve

Use the same four primitive irreducible degree-16 stationary curves
`P_ij(t,u)` in signed square-root coordinates `(1,t,u)`, with
`i,j=±1` the second and third derivative signs. The physical edge
signs for the three direct terms are `(1,-i,j)` up to common sign:
the weighted logarithmic derivative has Wronskian signs `(+,-,+)`.
In the formulas below i,j denote these sign parameters, not the
imaginary unit. Any mixed phase can be labelled so the first two
weights have matching cross phases and the third has the other.
Let k be the third-to-first phase ratio. For real positive opposite
pair ratio we have `|k|=1`. With triplet weights (1,b,c), the moment
conditions are `1+bt+cku=0` and `1+b/t^2+c/u^2=0`. Set
```
D=t^3-ku^3,    N=t^2(ku^3-1),    C=u^2(1-t^3).
```
Then `b=N/D, c=C/D`. If D=0, the two equations instead force
`t^3=ku^3=1`. The distinct sites and |k|=1 then give a unit-circle
reciprocal triplet with second reciprocal a primitive cube root.
The exact [unit-circle test](verify-coorbital-five-unit-stationary-triplet.py)
forces the third reciprocal to be the other cube root, so the weights
are equal. This case has already been excluded. Hence in the
physical chart `k,N,D,C` are nonzero.

The triplet direct signed potential is the imaginary unit times
```
R(t,u) = b t/(t^2-1) - i c u/(u^2-1) + j bc tu/(u^2-t^2),
```
up to common sign. Along a physical pole this potential has a real
limit, since the total critical value and the limiting pair and
constant contributions are real. Therefore `R(t,u)+R(conj(t),conj(u))=0`.
Under conjugation the phase ratio is 1/k, the stationary derivative signs
can be kept the same, and b,c are unchanged. For the reflected
square roots X,Y, put `V=-k(D+NX)`, so `Y=V/C`. Necessary conditions
are the quartic g, the reflected stationary polynomial f, and the
cleared energy equation E:
```
g=(DX^2+N)V^2+C^3 X^2,
f=C^9 P_ij(X,V/C),
d1=X^2-1,     d2=V^2-C^2,     d3=V^2-C^2 X^2,
E0=ND t/(t^2-1)-i CD u/(u^2-1)+j NC tu/(u^2-t^2),
E=E0 d1 d2 d3+ND X d2 d3-i C^2 D V d1 d3+j NC^2 X V d1 d2.
```
In particular the same k zeros `A=Res_X(g,f)` and
`B=Res_X(g,E)`. The actual signed reflected shape has no zero
chord or zero reciprocal, so these are valid necessary conditions.

## Degree and universal boundary factors

Over Q(t,u) both resultants are polynomials in k. We show
```
deg_k A <= 116,    deg_k B <= 53,
k^8 N^5 D^5 divides both A and B.
```
We can compute the bounds with t,u algebraically independent.
Polynomial identities and bounds then specialize. The X-degrees
of f,E are at most 16,6. The leading coefficient of g in X is
`D N^2 k^2`; use the product formula for the resultants, counting
the four quartic roots with multiplicity. In the following
computations generic leading constants are nonzero; Puiseux
expansions follow by substituting the indicated rescaling in g
and using its simple nonzero leading roots.

* At k infinity there are two roots `X=±t+O(1/k)), with
  `V=O(k^2)). The other two have `X=-D/N+o(1)) and
  `V=O(k^-1/2)`, by writing the quartic in V at
  `X=-D/N-V/(kN)`. Hence f grows as O(k^18) at each regular root
  and is bounded at the other two. The bound for A is 80+36.
  E is O(k^10) at the regular roots and O(k^2) at the other two.
  At X near -t its degree-10 contribution cancels: that part is
  proportional to `ND[t/(t^2-1)+X/(X^2-1)]` times d1 d2 d3.
  This lowers one contribution to order at most 9. Thus the bound
  for B is 30+10+9+2+2.
* At k=0 two X roots are O(k), by substituting X=kz; the other
  two have X=O(k^-1), by X=z/k with nonzero leading z. V is
  O(k) or O(1), respectively. Direct substitution gives orders
  of f at least 7 or -9 and orders of E at least 2 or -4.
  The leading coefficient of g has order 2, yielding orders
  at least 28 for A and 8 for B.
* At N=0 the two small X have order 1/2 and the other two order
  -1. All V are bounded. With small X, f is bounded and so is E.
  With large X, f has order at least -9 and E at least -4.
  The two large-root V limits are `±u^3 D`: divide g by X^2 and
  use `C=-u^2D` at N=0. In E, the leading large-X factor is
  `d1 d3(E0 d2-i C^2 D V)`; at `V=-Cu` it vanishes because
  `d2=C^2(u^2-1)` and `E0=-i CD u/(u^2-1)`. Corrections on
  this large-root branch have integer order in N. Thus one large
  branch has E order at least -3. The leading coefficient order
  is 2, giving at least 14 for A and 5 for B.
* At D=0 two X and V have order 1 and the other two X and V have
  order -1/2. The substitution bounds for f are 7 and -8, and
  for E they are 2 and -3. On the small branches the limiting
  ratio `V/(CX)` is `±u/t`, from g and
  `C=-(u/t)^2N`. The leading E includes the factor
  `d1 d2(E0 d3+j NC^2 X V)`, where
  `E0=j NCtu/(u^2-t^2)`. For the negative limiting ratio its
  order-two term cancels. Corrections on small branches have
  integer order in D, so one has E order at least 3. The leading
  coefficient order is 1, giving at least 14 for A and 5 for B.

This proves the displayed bounds. The divisions by the boundary
factors specialize without new inadmissible denominators: their
leading coefficients involve only nonzero t,u. The rational
coefficients in E have denominators among the excluded chord factors.

## Finite projection

Divide both resultants by `k^8N^5D^5`, which is nonzero in the
physical chart. The resulting k-degrees are at most 98 and 35.
The [exact verifier](verify-coorbital-mixed-phase-finite.py) gives
one witness on each P_ij modulo 101, with all needed denominators
units. The degree bounds are attained and the two divided
specializations are coprime. Thus their k-resultant cannot vanish
identically on any of the four stationary curves. As in the
common-phase argument, rational-coefficient nondivisibility and
primitivity suffice to exclude any shared complex component.
Consequently only finitely many shapes (t,u) can survive.

For each surviving shape the first resultant is not needed to
prove finiteness in k separately: the physical candidate must lie
over finitely many shapes, and either of the two divided polynomials
may conceivably vanish identically there. To control this possibility
use the original normalized weight equations and the second energy
coefficient as follows. For fixed shape, b,c are real and satisfy
the complex linear equation `1+b/t^2+c/u^2=0`. If its two
coefficients are linearly dependent over the reals, consistency
with the nonzero real constant forces both to be real, giving a
projectively real reciprocal triplet, already excluded. Otherwise
this equation determines at most one real pair b,c. The mixed
first coefficient then gives at most one positive opposite ratio,
and the mixed second coefficient fixes the positive pair scale,
by the [previous argument](coorbital-five-exceptional-curves-addendum.md).
The finite union over labels and signed choices therefore gives only
finitely many positive normalized mixed-phase weight candidates.
Combined with the earlier common-phase result this proves the
claimed one-primary boundary reduction. Exact computations and
analytic arguments are author checks, not independent review or
Lean formalization.

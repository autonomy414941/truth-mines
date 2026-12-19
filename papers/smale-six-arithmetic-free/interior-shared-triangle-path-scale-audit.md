# A shared-label two-triangle path cannot persist on a generic pair cylinder

Author argument; no independent audit. This addresses the
O3--A6--O3 strongest profile competing with sourced K4+A5/A6
mass divisors, using their exterior-pair scale symmetry. It
does not resolve a divisor first detected by this path, nor
the uniqueness of the opposite pair among clique detectors.

## Algebraic reduction

Use the established shared-label chart with positive masses
x,y,h,v,j,e, total mass T, common X=(1,1), wings (r,1),(s,1)
and (1,k),(1,l), and E=(r,k). At an admissible pole the
three rows in each literal ordinary triangle are distinct.
Put

    alpha=(s-1)/(r-1), beta=(l-1)/(k-1),
    Y=y+h*alpha, V=v+j*beta, S=T-e=x+y+h+v+j.

The two centroids give (r-1)(Y+e)=-T and
(k-1)(V+e)=-T. The product moment e(r-1)(k-1)=T
therefore gives

    (e+Y)*(e+V)=e*(e+S), or (e+V)*Y=e*(S-V).        (1)

From the unsourced exclusive column and the metric identity,
the three ordinary edge cubes of the first triangle are
proportional to the directed quantities

    q1=y^2*h^2/(1-alpha), q2=h^2*x^2/alpha, q3=-x^2*y^2.

The cyclic ordinary weights sum to zero. Necessarily their
three q's have cube roots summing to zero, equivalently
(q1+q2+q3)^3=27*q1*q2*q3. For the converse, choose cube roots
whose product is (q1+q2+q3)/3; the identity factoring
a^3+b^3+c^3-3*a*b*c gives one vanishing twisted sum.
The same applies to beta with y,h replaced by v,j. For fixed
nonzero masses this equation has finitely many alpha roots:
after multiplying by alpha^3*(1-alpha)^3 the polynomial has
degree six, with highest coefficient nonzero since q3 is a
nonzero constant as alpha tends to infinity; its right side
has lower degree. In particular alpha cannot have a pole at
a parameter where all three triangle masses remain finite
and nonzero. These facts use only the shapes, not the normal.

Suppose the path can be found on a generic fibre of a
pair cylinder. Then along the joint scale lambda there is an
algebraic alpha,beta branch satisfying (1). At a generic
positive base point we can consider its complex Puiseux
expansion at zero, or its expansion at a finite nonzero complex
lambda. Positivity is used for the base mass coefficients,
not for a continuation of physical configurations along the
scale path.

## One triangle: possible limits under mass scaling

Let x,y,h denote the base positive values; listed masses are
multiplied by lambda. Compare magnitudes of cube roots via
orders: one uniquely dominant cube cannot participate in a
zero sum. The q's above yield:

* y alone: bounded alpha must tend to 1, with alpha-1 of
  order 2, because q2 has order 0 and q1 can match only
  there. Otherwise alpha has a pole of order 2: at infinity
  q1 is smaller than q2, and q2 must balance q3. Thus
  Y=h+lambda*y+O(lambda^2) or Y has a pole of order 2.
* h alone: alpha is bounded and tends to 0 or 1, since q3
  has order 0 and only q2 near 0 or q1 near 1 can balance.
  Thus Y=y+lambda*h*alpha_0+o(lambda), alpha_0=0 or 1.
* x alone: bounded alpha approaches 0 with order 2 (the
  only way q2 can balance q1); otherwise alpha has a pole
  of order 2 (q1 balances q3 at infinity). Thus Y=y+
  O(lambda^2) or Y has a pole of order 2.
* x,y together: alpha cannot approach 0 or 1 (one pole
  then dominates the other weights). If finite, its limit
  alpha_0=x^2/(x^2-y^2) solves
  y^2/(1-alpha)+x^2/alpha=0. No finite limit exists for
  x=y. After removing the common lambda^(2/3) from
  the cube-root equation, the first two terms have a
  simple zero at alpha_0: their cubed ratio is a nonzero
  constant times alpha/(1-alpha), with nonzero derivative,
  and they are both finite and nonzero there. The third
  term is a nonzero constant times lambda^(2/3).
  Therefore alpha=alpha_0+C*lambda^(2/3)+o(lambda^(2/3))
  with C nonzero. Any infinite alpha gives divergent Y
  since h is fixed.
* x,h together: alpha is bounded because at infinity q3
  dominates. It cannot approach 1 (q1 then dominates).
  It tends to 0 or to 1-h^2/x^2, the latter obtained by
  cancellation of q1 and q3. Thus Y=y+lambda*h*alpha_0+
  o(lambda).
* y,h together: alpha is bounded (q3 dominates at
  infinity), so Y tends to zero.

Each assertion follows for all algebraic branches, regardless
of the phases of the cube roots. In the finite cases
requiring cancellation of two cubes, those cubes must be
opposites when their cube roots cancel.

## Exhausting the possible scaled pairs

**The pair contains e.** If the other mass is x, the
x-alone estimates in both triangles make e+Y and e+V tend
to nonzero positive limits or diverge, contrary to the
right side e*(e+S) tending to zero. Otherwise, by wing
symmetry the other mass is y or h. Then V is constant;
if V is nonzero the necessary identity
Y=e*(S-V)/(V+e) cannot have a pole at lambda=-V/e_base,
as the full-degree shape equation forbids an alpha pole
there while ordinary masses are finite and nonzero.
Consequently its affine factor S-V cancels V+e, leaving
Y=lambda times the scaled arm's base mass. For y this
forces alpha=0 identically; for h it gives a pole of
alpha at zero despite the h-alone estimate. If V=0,
then Y=S instead. With y scaled this would make alpha
constant while q2 is of order 0 and q1,q3 of order 2,
impossible. With h scaled it again gives an alpha pole
at zero. An inadmissible identically colliding shape,
such as alpha=1, never enters the argument.

**The pair is the two nonshared masses in one wing.**
By symmetry these are y,h. The corresponding Y tends
to zero and V is fixed. Equation (1) then forces
V=x+v+j at zero, and at all lambda forces Y linear in
lambda with zero intercept. Thus alpha is constant.
For fixed admissible alpha, q1 is a nonzero multiple
of lambda^4 while q2 and q3 are of order 2; at infinity
q1 uniquely dominates. This is impossible.

**The pair is x and a nonshared mass.** By symmetry the
second is y or h, while the second wing has x alone.
If y scales, a pole in Y is incompatible with V either
bounded positive or diverging. In the finite branch Y
has a nonzero correction of order 2/3. If V tends to
v, (1) cannot cancel that term, since the right side is
affine and V=v+O(lambda^2). If V diverges with order
-2, then e+Y must tend to zero, but the same correction
of order 2/3 makes the product diverge anyway.
If h scales, Y tends to positive y, so V must be
bounded and tends to v. The constant term in (1)
gives y*v=e*j. The coefficient of lambda gives
(e+v)*h*alpha_0=e*(x+h); alpha_0=0 is impossible and
alpha_0=1-h^2/x^2 gives a second independent relation.
Indeed the first relation fixes j by y,v,e and the
second is a nonidentity in x/h with all y,v,e,j fixed.
Both relations are invariant under joint scaling of
x,h and impose codimension at least two in mass space.

**The pair contains one nonshared arm from each wing.**
A divergent Y or V is impossible, since the other
diverges or tends to a positive remaining arm mass.
Call these remaining masses H,J, the two scaled base
masses p,q. The constant term gives H*J=e*x. At order
lambda write slopes of Y,V as epsilon*p, eta*q,
respectively. For a scaled attached arm y or v the
coefficient epsilon or eta is 1. For a scaled other
arm h or j it is 0 or 1. The coefficient equation is

    epsilon*p*(e+J)+eta*q*(e+H)=e*(p+q).

If both are 0 or both are 1 this is impossible by
positivity. The mixed choices give the independent
relation p*J=e*q or q*H=e*p, respectively, while the
constant term fixes x by H,J,e. The two independent
relations again have codimension at least two and are
invariant under the scaling.

These cases total 5+2+4+4=15 pairs. Hence no positive-mass
divisor invariant under scaling any specified two labels
can be generically supported by O3--A6--O3 in this chart.
In the clique-cylinder programme this removes the
shared-label two-triangle path. It does not address the
different O6+A6 configuration of two triangles at the
same ordinary depth, nor pair uniqueness between K4
orientations.

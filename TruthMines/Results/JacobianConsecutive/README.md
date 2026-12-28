# A small prime divisor in consecutive reduced degrees

Let $P,Q$ be two polynomials in two variables over a field of
characteristic zero with $\{P,Q\}=P_x Q_y-P_y Q_x\in K^\times$.
Suppose their **ordinary total degrees** are $gm,g(m+1)$ with $0<g<m$.
Then **some prime $p$ divides $m$ and satisfies $2p\le g$**.
See [`exclude_consecutive`](Main.lean) (canonical claim in [Statement.lean](Statement.lean), proof in [Solution.lean](Solution.lean)).

Thus for each gap $g$ the smaller reduced degree must have a small
prime factor. In particular, every prime $m>g$ is excluded, even with
$g$ unbounded. No assumption on the geometric degree, minimality of a
counterexample or shape of the support enters the statement. The case
of a small prime divisor remains open here, as does the plane Jacobian
conjecture.

## Why this case survives the arithmetic test

For $m\ge2$ neither degree divides the other, which excludes
automorphisms by [Jung–van der Kulk](https://arxiv.org/pdf/1208.0913#page=30).
Heitmann's bound $g\ge16$ for counterexamples already disposes of
$g\le15$. Guccione, Guccione and Valqui
[recall the bound](https://arxiv.org/pdf/1401.1784#page=2) and
[exclude primes and twice primes as the minimum counterexample gcd](https://arxiv.org/pdf/1401.1784#page=45).
Their [subsequent work, Remark 3.31](https://arxiv.org/pdf/1605.09430#page=16),
also excludes particular corners and two families of reduced degrees.
The restriction here is on the prime factors of the **smaller reduced
degree at a given gcd**. For instance $g=56$ lies above the bound
and is neither prime nor twice prime.

[`small_gap_dvd`](../JacobianDegreeSparsity/Main.lean) forces consecutive
reduced degrees when the squared gap is less than the degree sum and
the degrees are distinct. In the same file `terminal_divisor` admits
$b=1,j=2$ for **every**
consecutive pair with $g\ge4$, since $(2m+1)b-1=2m=mj$.

There is also a direct comparison with the parametrization of Guccione,
Guccione, Horruitiner and Valqui. At $A=(5/7,1)$ the quantity
$\ell-a/b$ is $7-5=2$, so this is a final corner in
[Definition 2.18](https://arxiv.org/pdf/1708.07936#page=11).
Take $k=1$ in [Definition 3.3](https://arxiv.org/pdf/1708.07936#page=21).
Its gcd condition holds since $b=1$. For their ordered pair
$(m+1,m)$ its equation becomes $2m+1-2m=1$. Thus, for example,
$(56p,56(p+1))$ with $p>56$ prime passes both numerical tests and
is excluded by the theorem here. The first such pair is $(3304,3360)$.

For context, the numerical edges from $(14,42)$ to $(2,0)$ and from
$(26/7,6)$ to $(5/7,1)$ have directions $(7,-2)$ and $(5,-3)$.
The first starting corner has total degree 56. Multiplicity six on its
line gives the second starting corner. The ratios of the sum of the
weights to the basic weight are $5/14$ and $7/2$. In the denominator
test of [Definition 2.25](https://arxiv.org/pdf/1708.07936#page=17),
$q_1=2$ divides $\gcd(6,42,6,98,14)=2$ while $q_0=14$ does not
divide $q_1$. This illustrates particular arithmetic tests only.
It makes no assertion about realization by polynomials.

[Jaswal, §§3–6](https://hexagonmath.org/pdf/2612.01596v1#page=6)
studies trees of groups on a general fiber and uses the polynomial
part of a fractional power in the analysis of geometric degrees six
through eight. Here we divide $Q_y$ by $P_y$ once. The argument below
uses Laurent polynomials, integer weights and a relation on every
fiber. It requires no Puiseux expansion theorem.

## One quotient, one polynomial

Work over an algebraic closure. A common linear change makes both top
pure $y$ coefficients nonzero. Write $n=m+1$ and put

$$
T=P_y,\qquad V=Q_y,\qquad W=V/T,\qquad H=\operatorname{quo}_y(V,T).
$$

For a polynomial $I$ of degree at most $n$ define

$$
S(Z)=Q-PZ+I(Z),\qquad A(Z)=P-I'(Z),\qquad R(Z)=V-ZT,
\qquad N=T^n S(W).
$$

[Contact.lean](Contact.lean) calls these `work`, `err`, `defect`
and `num`. The quotient $W$ is only notation. All identities in Lean
clear the denominators. We will choose **one** $I$ for which the
remainders of $S(H)^i$ modulo $P-c$ have total degree at most $gm$,
uniformly for all $i$ and $c$. The local corrections $Z$ used in the
proof can vary among branches. The coefficients of $I$ and the original
quotient $H$ stay fixed.

## Faces and the two stops

For a primitive weight $(r,s)$ with $r>0$, a monomial $x^iy^j$ has
weight $ri+sj$. A face is read as a polynomial in $z$ by setting $x=1$.
Start at $(1,1)$ with basic weight $d=g$. At a strict face
$d>0$, $r+s<(m+n)d$, the faces of $P,Q$ are scalar multiples of
$B^m,B^n$ of weights $md,nd$. Put $b=\deg B$.

* Follow **each** root of $B$, of multiplicity $k$. At zero keep the
  coordinates. Otherwise use $x=X^r$ and
  $y=X^{1-r}(Y+zX^{r+s-1})$, with $z$ the chosen root. The bracket
  remains a nonzero constant. Both transverse derivatives acquire the
  same monomial factor. [Turn.lean](Turn.lean) tracks this factor
  and the substitution on $N$, including its entire leading face.
* The resulting common vertex is $(i,k)$ after dividing the two
  exponents by $m$ and $n$ respectively. In these coordinates let
  $(u,v)$ and $D$ be the incoming weight and basic weight. Then
  $ui+vk=D$. Take the next smaller supporting slope. A proper cut
  decreases the height. At full height on a face with a lower term
  the chosen root is nonzero and $rk\le b$ forces $r=1$, decreasing
  the basic weight. This gives the induction in [Tree.lean](Tree.lean).
* Stop at basic weight zero if the next edge reaches or passes zero.
  Interpolation gives bounds for both components there, with transverse
  degree $mb$ for $P$ at a vertex of height $b$. The other stop has
  $d>0$ and $r+s=(2m+1)d$.

Assume the asserted prime divisor does not exist. Then $m$ is coprime
to every positive $l$ with $2l\le g$. At each incoming vertex $(i,b)$
the difference $j=b-i$ is at most $g$. The proof carries $j\le m-1$
and coprimality for $2l\le j$. [Follow.lean](Follow.lean) uses
$r k\le b$ for nonzero roots and a division by $r$ for the zero root.
At a positive stop,

$$
rj=((2m+1)b-1)d,\qquad r\mid md\ \text{or}\ r\mid (m+1)d.
$$

Since $j<m$, we have $(b+1)d<r$. The two alternatives require
$r\mid(b-1)d$ or $r\mid(b+1)d$, respectively. Thus $b=1$ and
$r\mid md$. Write $l=md/r$, so $j=2l$. Coprimality of $m,l$ gives
$m\mid r$. Primitivity gives $r\mid m$. Hence $r=m$ and $l=d$.
This is [Last.lean](Last.lean).

## Fitting the coefficients simultaneously

At a strict face call the coefficients fitted if
$\mathrm{wt}(N)\le n(md-s)$. This says $S(W)$ has nonpositive
weight. Differentiation gives

$$
\{P,W\}=-\{P,Q\}P_{yy}/T^2,\qquad
\{P,S(W)\}=\{P,Q\}+(I'(W)-P)\{P,W\}.
$$

Thus the second bracket has weight at most zero.
If $N$ has excess $h>0$ over the fitted bound, its top face $F$
and the top face $G$ of $T^n$ satisfy

$$
dB(GF'-FG')=h B'FG.
$$

Here $r+s\le md$ by [Stage.lean](Stage.lean), so the term with excess
really does drop out of the bracket. By [Linked.lean](Linked.lean)
$F^d$ is a scalar times $B^hG^d$. Hence the degree of $F$ is
$n(mb-1)+hb/d$ and its order at a root of multiplicity $k$ is
$n(mk-1)+hk/d$.

[Passage.lean](Passage.lean) compares the lowest incoming and highest
outgoing transverse exponents at a shared vertex. Each gives the
opposite inequality for the two ratios of excess to basic weight.
Thus a positive ratio propagates unchanged between adjacent strict
faces. A fitted incoming bound forces a fitted outgoing bound at
**every** root.

For the initial choice of coefficients we need only one path.
Whenever $d<(r+s)b$, the Euler equation of the basic face supplies
a root with $d<(r+s)k$. This inequality persists and prevents a zero
stop. A positive stop has height one, so the incoming order forces
the ratio to be integral. [Integral.lean](Integral.lean) includes
the case of repeated full-height roots. At the initial face, if
$h/d=i$, then $1\le i\le n$ and $F$ is a scalar times $B^i G$.
Since the top of $W$ is a nonzero scalar multiple of $B$, changing
the coefficient of $W^i$ cancels the entire layer. Repeat until
fitted, as in [Fit.lean](Fit.lean).

## The last positive edge

Use $o=(u,v)$ for the incoming direction and $w=(r,s)$ for the
terminal one. The shared vertex is $(i,1)$. Set $L=ud$. Then
$u+v=D+2L$ and $2L\le m-2\le (m-2)D$ by the incoming bound at
height one. This addresses the borderline in a slope formulation.
Writing $\delta=d/r$ and $\omega=D/u-\delta$, the inequality
$(m-1)\omega\ge(m+1)\delta$ asks for $(m-1)D\ge2L$ since $r=m$.
In fact the room is at least $D>0$, so equality cannot occur here.

The terminal faces have the form $\alpha z^m+c$ and
$\beta z^{m+1}+f z$ by spacing. The bracket gives $c\ne0$ and
$f=c\lambda$, where $\lambda=(m+1)\beta/(m\alpha)$.
The fitted incoming bound determines the top coefficient of $I$.
At $Z=\lambda x^i y$ the top face of $A(Z)$ is $c$ and
$\mathrm{wt}_w S(Z)<nd$. See [Bootstrap.lean](Bootstrap.lean).

[Jet.lean](Jet.lean) now constructs $Z$ with weights bounded by
$d,D$ in the two directions. At step $k$ we have
$\mathrm{wt}_w S(Z)\le nd-k$ and every term of $A(Z)$ above weight
$md-k$ has incoming weight at most $L$.

1. At weight $md-k$ of $A(Z)$, remove transverse powers at least
   $m-1$ by changing $Z$ at weight $d-k$. The leading monomial of
   $I''(Z)$ has transverse degree $m-1$, so this is polynomial
   division. [Correct.lean](Correct.lean) checks both weights.
2. Let $M$ be the transverse degree of a putative nonzero layer of
   $S(Z)$ at $nd-k>0$. In the exact expansion
   $N=T^nS(Z)-T^mA(Z)R(Z)+R(Z)^2 U$, the first term reaches
   transverse degree $n(m-1)+M$. There $N$ vanishes by the incoming
   bound. The other terms cannot reach that degree outside the
   incoming bound, using $R(Z)=A(Z)Z_y+S(Z)_y$ and the correction
   in step 1. [Escape.lean](Escape.lean) tracks the two bounds for
   products. [Eliminate.lean](Eliminate.lean) kills the layer.
3. Use $\{P,Q\}=\{P,S(Z)\}+A(Z)\{A(Z),Z\}$. In the remaining
   part of $A(Z)$ outside the incoming bound, the equation at weight
   $-k$ multiplies the coefficient of transverse degree $j$ by a
   nonzero scalar times $2md-k-dj$. This is positive for
   $j\le m-2$ and $k<nd$. The part inside the bound cannot cancel
   this term, since $2L+D-(u+v)=0$. This gives the next step
   in [Gain.lean](Gain.lean).

## Passing to the original quotient

Say the error $R(H)$ is within bounds at $o$ if twice its weight is
at most $2(mD-v)-\max(u+v,0)$. At an incoming vertex of height $b$
require only that each violation has a witness of at least the same
weight with transverse exponent below $mb-1$. The initial division
guarantees this. [Crossing.lean](Crossing.lean) shows that a violation
on the next face then has **highest** transverse degree below $mb-1$.

At a positive stop the construction ends with $S(Z)$ of nonpositive
terminal weight. Each term of $R(Z)$ has terminal weight at most $-s$
or incoming weight at most $L+D-v$. In the region beyond both cutoffs
compare $R(H)$ with $(Z-H)T$. If $Z-H$ has any term of terminal weight
above $-md$, pick one of maximal incoming weight there, breaking ties
by terminal weight. Its product with the shared vertex of $T$ survives.
The low witness would give a still larger incoming weight in $Z-H$.
This proves $\mathrm{wt}_w(Z-H)\le-md$, the incoming error bound,
and $\mathrm{wt}_w S(H)\le0$. See [Transfer.lean](Transfer.lean).

At zero basic weight we have $r+s\le0$. An excess over $-s$ in
$V-HT$ must have leading face divisible by the leading $T$, since
$V$ has weight at most $-s$. Its degree would be at least $mb-1$.
This proves the error bound and $\mathrm{wt}(H)\le0$, hence the
required bound for $S(H)$, in [Stop.lean](Stop.lean).

At a strict face a leading error of excessive weight and degree below
$mb-1$ has insufficient order at some zero of the leading $T$.
The identity
$P_x R(H)-T(Q_x-HP_x)=\{P,Q\}$ forces that zero to be a root
of $B$, by [Determinant.lean](Determinant.lean).
There the low witness passes to a child, contradicting its bound.
Once the error is controlled, every child satisfies the witness
condition. For a remainder of $S(H)^i$ modulo $P-c$ use the same
comparison with threshold $md$ and transverse degree $mb$.
At a stop, $P-c$ retains that transverse degree even at weight zero.
[Across.lean](Across.lean) and [Tree.lean](Tree.lean) carry out both
inductions together.

## From all fibers to a contradiction

Write $F=S(H)$ and $J=\{P,F\}$. The ordinary remainders have total
degree at most $gm$ and therefore belong to a space of dimension at
most $M=(gm+1)^2$. For every $c$ the first $M+1$ powers yield a
nonzero polynomial $f_c$ of degree at most $M$ with
$P-c\mid f_c(F)$. Taking the bracket with $P$ preserves this ideal.
If $P-c\mid f(F)J^k$, multiply the differentiated relation by $J$
and subtract $k\{P,J\}$ times the original one. This gives
$P-c\mid f'(F)J^{k+2}$. Thus $P-c\mid J^{2M}$ for **all** $c$.
Distinct fibers are coprime and have positive $y$ degree, so $J=0$.
This works for reducible fibers as well. See
[Differentiate.lean](Differentiate.lean) and [Fibers.lean](Fibers.lean).

Finally $\{P,Q\}=A(H)\{A(H),H\}$ would be a nonzero constant.
Both factors are ordinary polynomials. The first would have to be
constant, making the second zero. [Conflict.lean](Conflict.lean)
formalizes this last step, and [Input.lean](Input.lean) starts the
argument from the specified total degrees.

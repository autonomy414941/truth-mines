# The even part of family F11 for the plane Jacobian conjecture

## Statement

[Main.lean](Main.lean) proves `TruthMines.JacobianF11.exclude_even_F11` (canonical claim in [Statement.lean](Statement.lean), proof in [Solution.lean](Solution.lean)).
Let $K$ be any field of characteristic zero, let $m\ge2$ be even and set
$n=3m-1$. Take $P,Q\in K[x,y]$ with $\deg_x Q=7n$. Suppose $P$ has the
following [profile](Statement.lean) for $a,\theta\in K^\times$.

* Each exponent $(i,j)$ satisfies $i\le 7m$ and $7i-2j\le7m$.
  On the column $i=7m$ require $j\le21m$.
* The sum of the terms on $7i-2j=7m$ is
  $a[x(x^2y^7-\theta)^3]^m$.

Then $P_xQ_y-P_yQ_x$ cannot be a nonzero constant. For example, the displayed
face itself and $Q=x^{7n}$ satisfy the input conditions. All coefficients of
$P$ strictly below the face within these bounds are free, even at arbitrarily
large $y$-degree away from the last column. The second component has just one
degree condition.

## Relation to the external problem

The following passage from the chain notation in the literature to the input is
mathematical context. The Lean proof starts with the polynomials above and
uses no classification theorem.

In [Guccione, Guccione, Horruitiner and Valqui, §5, row F11](https://arxiv.org/pdf/1708.07936#page=25)
the normalized chain is $(7,21),(1,0),(13/7,3)$, with
$(m,n)=(j+2,3j+5)$. Consider an ordinary polynomial realization of this
chain in the coordinates of their [Theorem 2.20](https://arxiv.org/pdf/1708.07936#page=12).

1. By (3) and (6), the upper end of the rightmost column of $P$ is
   $m(7,21)$. The ratio of the two $x$-degrees is $m/n$ by
   [Guccione, Guccione and Valqui, Definition 4.3](https://arxiv.org/pdf/1401.1784#page=15).
   This gives $\deg_x Q=7n$.
2. The line through the two initial endpoints has outward normal $(7,-2)$.
   Its integral points on the segment are $(m+2i,7i)$ for $0\le i\le3m$.
   Thus the face is $x^m f(s^7)$ with $s=x^{2/7}y$ and $\deg f=3m$.
3. The next corner differs from $(1,0)$, ruling out II.a by (7).
   Part (8) and (2.5) give a nonzero root $\lambda$ of $f(s^7)$
   of multiplicity $3m$, from the second coordinate of $(13/7,3)$.
   One may extend scalars to an algebraic closure, preserving support
   and a constant unit Jacobian. Since $7\lambda^6\ne0$, the multiplicity
   of $\theta=\lambda^7$ in $f$ is $3m$, its entire degree. This gives the
   required face. The common parameter for $Q$ is deduced inside Lean.

The individual $m=2$ case under the standing data in
[Niedbala Giraudin, Theorem 1.2](https://hexagonmath.org/pdf/2611.00717v1)
has a fixed-degree treatment. Here $m$ ranges over all even values.
In the rectangular normalization the total degrees are $(28m,28n)$,
giving $(112,308)$ at $m=4$. This last pair also occurs in the
[twenty-four-sheet question](https://github.com/royvanrijn/jacobian-research/blob/main/research/jacobian/monodromy-theory/OREVKOV_SMALL_BOUNDARY_DATA.md).
The theorem concerns the indicated first edge. Total degrees alone do not
identify that edge, and the result gives no sheet bound on its own.

## Proof guide

### Finding the common face and an auxiliary polynomial

[Mate](Mate.lean) compares rightmost columns in the constant bracket.
The weighted Wronskian gives height $21n$ in the last column of $Q$.
Under $x=v^3z,\ y=1/v$ the bracket becomes $\kappa v$ with $\kappa\ne0$.
At weight $(2,1)$ the leading form of $P$ is a scalar times
$H^m$, where $H=z(z^2-\theta v)^3$. Any weight for $Q$ above $7n$
would force a commuting face of $z$-degree above $7n$. At equality
commutation gives the same $H$ raised to $n$, up to a scalar.

Write $D=mn-m-n$. [Subduction](Subduction.lean) starts from $Q^m$
and cancels leading forms with scalar multiples of $P^iQ^k$ until the
weight is at most $7D+5$. Above that threshold a commuting form has weight
divisible by seven, by its lowest exponent and the simple factor of $H$
at $v=1$. The two-generator Frobenius theorem supplies $i,k$. The argument
also works in the later chart where the lowest exponent is three.

[Principal](Principal.lean) tracks all directions at once.
For any weights $(r,s)$ bounding $P,Q,[P,Q]$ by $md,nd,j$ with $d>0$,
the bracket $[P,U]$ of the resulting auxiliary $U$ is bounded by
$(D+m)d+j$. Its part there equals that of $mQ^{m-1}[P,Q]$.
Indeed each subtraction either has $k=0$ or $im+kn<mn$, giving a zero
or strictly lower bracket contribution. [ChangeOfWeight](ChangeOfWeight.lean)
then bounds $U$ at a new direction. An excessive face would commute with
the first component, forcing its highest endpoint onto the same ray and
violating the old bound. The proof can construct a fresh auxiliary after
a shear.

### Removing Laurent poles and reaching a critical edge

At the bracket threshold with nonzero constant dehomogenized bracket face,
write $B$ for the common basic face and $G$ for the auxiliary face.
With $e=j+r+s$, [Differential](Differential.lean) obtains

$$
dBG'-(Dd+e)B'G=cB^{D+1},\qquad
G=B^DR,\qquad dBR'-eB'R=cB,\qquad c\ne0.
$$

For $d=7,e=5$, [Rigidity](Rigidity.lean) shows that $R$ is proportional to
$7z^5-15\theta z^3+8\theta^2z$. Thus $U$ contains $z^{7D+5}$.
At a first pole edge the three leading forms commute in the required pairs.
The degrees $7m,7n,7D+5$ have gcd one, forcing the basic septic to be a
seventh power of a linear polynomial. Any nontrivial translated power has
the adjacent coefficient nonzero, so the translation exponent is integral.
[Pole](Pole.lean) starts beyond all poles using finite support and removes
them by descending through the integer slopes.

Now put $v=w+z^2/\theta$. In coordinates $(z,w)$ the common vertex is
$(1,3)$ scaled by $m,n$. At a first edge of weight $(r,s)$ with
$r>0$ and $(1-m)/n<s/r<2$, the basic polynomial $B$ is cubic.
Here $d=r+3s,\ e=3r+s$. The weight $(1,2)$ bound gives
$\deg G\le3D+1$, hence $\deg R\le1$. The differential equation forces
$B$ to be a cube of a linear polynomial. [CubicEdge](CubicEdge.lean)
uses the translations at slopes one and zero to reach weight $(n,1-m)$
with bounds $2m,2n$.

### Recovering ordinary polynomials

For $z^iw^j$ put $k=3i-j$. The last bounds read
$(m-1)k+2i\le 2m,2n$ respectively. At this stage $j\ge0$,
so $k\ge3$ implies $i\ge1$ and $k\ge7$ implies $i\ge3$.
These inequalities give $k\le2,6$ respectively, even for $m=2$.
The first component has no $(k,i)=(2,0)$ term.
[Strip](Strip.lean) preserves these facts through the lower translations.
From the opposite vertex, the basic face has degree one, so
[LinearEdge](LinearEdge.lean) can translate successively at slopes
$0,-1,-2$ to force $k\ge0$ in both components.

Thus [Inversion](Inversion.lean) gives ordinary polynomials under
$w=1/X,\ z=X^3Y+LX^2+MX+u$. Write $Z=X^3Y+LX^2+MX$.
The transformed Jacobian is $J=h+X(aZ^2+bZ+c)$ with $ah\ne0$.
Its $X^7$ coefficient forces a nonzero $X^2Y$ term in the first component.
After scaling and renaming the constants we have

$$
F=YX^2+p(Y)X+t(Y),\qquad \deg_X G\le6,\qquad
\deg t=m,\qquad 2\deg p\le m+1.
$$

### Where evenness enters

For even $m$, $2\deg p\le m$. Put $S=2YX+p$ and
$A=4Y^2t'-2Ypp'+p^2$, of degree $m+1$.
Let $U_j,E_j$ be the coefficients of $S^j$ after substituting
$X=(S-p)/(2Y)$ into $(2Y)^6G$ and $(2Y)^7J$ respectively.
[Center](Center.lean) derives the following identities from the eight
coefficient equations, with $U_7=0$.

$$
2YU_j'+(j-12)U_j=E_{j+1}+(j+2)AU_{j+2}
\quad(j=5,3,1),\qquad -AU_1=E_0.
$$

The diagonal operators preserve the degree of every nonzero polynomial
since $j$ is odd. If $E_6\ne0$, writing $q=\deg p$ (taking $q=0$ for $p=0$) gives consecutive
degrees $q+2,m+q+3,2m+q+4$ for $U_5,U_3,U_1$.
Then $\deg(AU_1)>\max(7,7q+2)\ge\deg E_0$ by [Growth](Growth.lean).
Thus $E_6=0$, giving $p$ constant and $4L=7p$.
[Exclusion](Exclusion.lean) shows that $E_4\ne0$ likewise yields excessive
degree, including the borderline $m=2$ by separating $b=0$ and $b\ne0$.
Finally $E_4=0$ forces $b=p=L=0$. All three odd coefficients vanish,
while $E_0=(2Y)^7h\ne0$.

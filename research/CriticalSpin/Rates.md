# Radial estimates at a positive angular margin

Suppose
$$
                 \liminf_{\substack{|m|\to0\\ mn<0}}(-mn)> P_* .
$$
Use the same projected equations, source, and notation
$x=e^{s/2},\ y=\rho v,\ P=-mn$ as in
[One-sided critical rotation](../OneSided/README.md).
We explain how to reach a sufficiently large rate in
$$
             X(a)=\|e^{2a x-2s}\mathcal U\|_{s\ge s_r},            \tag{12}
$$
where $\mathcal U$ is the triple with the joint torus mean removed.
This gives exact vanishing by
[Dense, Improvement §§2–3](../Dense/Improvement.md).
Fixed strips at the bottom can always be discarded when discussing
finiteness of (12).

## 1. The interval of products requiring attention

Choose $P_0>P_*$ strictly below the lower limit, and a fixed
threshold $A_*>1$ sufficient for the cited vanishing argument.
Choose $D>P_0$ large enough depending on $A_*$ and the constants
in [One-sided, Forms](../OneSided/Forms.md). We need a new
estimate only in
$$
                       P_0\le P\le D,\qquad v\ge v_0.             \tag{13}
$$
Here $v_0$ is as large a constant as needed. There are no
$0<P<P_0$ with $v$ sufficiently large since $|m|=P/v$.
On nontrivial characters with $v<v_0$, $|m|$ has a positive
lower bound by discreteness in the $(m,n)$ plane.

We refer to (4)–(8) in One-sided, Forms with prefix O. Our
target is (O7) with no band term. Use its conversion (O8).
Use slopes $l=\Phi'$ with the large rate floor and relative
derivative bounds there, first with the **common capped weight**
of [One-sided, First §1](../OneSided/First.md) at small positive
rate $\alpha$, then with growing slopes to raise the rate.
Outside (13), for the common cap we already have (O7) by
that argument. In detail use (O4) with $\sigma=M_0\rho$
for $mn\ge0$, (O5) with $\sigma=3/2$ for $P>D$ and the
dominant $\chi^2$ term for small $v$. In the rate increase
we use $l=\lambda x$ on these sectors, $\alpha\le\lambda\le
2A_*$, with eventual caps separately for each mode. Before
the cap use the same multipliers. For $P>D$ it is enough to
take $D$ larger than a fixed multiple of $1+A_*^2+B_0^2/b$
with $B_0,b$ of (O5). Indeed the $P x^2$ term pays for the
mass cost $O(\lambda^2 x^2)$ and, with $b\rho v^2$, for
$B_0(1+v)$. For a mode-specific eventual cap choose it far
enough that $\chi^2$ dominates all these costs as detailed
below.

On (13), choose $\epsilon>0$ sufficiently small that with
$$
    A=A_0+\epsilon,\qquad B=b_0-\epsilon,\qquad
    F_P(y)=2P-A y+B y^2,\qquad C_P=\sqrt{2P},
$$
we have $B>0,\ \epsilon<1/4$, and
$$
                 F_P(y)\ge c_1(1+y^2)>0\qquad(y\ge0) .           \tag{14}
$$
This uses $P_0>A_0^2/(8b_0)$. For $3/2\le\sigma\le\Sigma$
use [Angular (8)](Angular.md) in (O6). In addition to the
gradient term and the square of $R$ on the test tensor we get
the mass, divided by $2l x^2$,
$$
   (2-\sigma-\epsilon)\chi^2/x^2+\sigma F_P(y)-2P+B y^2
                         +\big((l^2)'-\sigma l^2\big)/x^2 .       \tag{15}
$$
This is before the scalar cost $\mathcal E$ of (O6). A lower
bound $c_2(1+\chi^2/x^2)$ suffices. Indeed $\mathcal E=O(l^2)$
if $\sigma$ and its first two $s$ derivatives are bounded and
$l$ obeys the relative bounds, and $l\le2A_* x$. Then the
positive mass absorbs this cost and gives more than required
in (O7). The multiplier $\sigma$ is a scalar on each cut,
including when chosen as a smooth function of $y$.

## 2. First rate

Use the common cap with $l\le\alpha x,\ l'\ge0$. Take
$\alpha<1$ sufficiently small that $\alpha^2\le c_1/2$
and $10\alpha^2<P_0$. For $y$ near zero take $\sigma=3/2$.
At $y=0$ the last four terms of (15) together are bounded
below by $P-3\alpha^2/2$ in the limiting inequality with
$(l^2)'\ge0$. This leaves a uniform positive bound for
$0\le y\le2y_0$ with some small $y_0>0$, as well as a
positive coefficient on $\chi^2/x^2$.

For $y\ge y_0$ take $\sigma=\Sigma$ sufficiently large, using
$\Sigma(F_P-\alpha^2)-2P+B y^2$ and (14). Here
$$
                    \chi^2/x^2=\frac{P^2}{v y}
$$
is uniformly small for $v_0$ large, so even a negative coefficient
of this term is harmless, and a positive small multiple can be
reserved. Interpolate the two multipliers by a smooth cutoff
on $[y_0,2y_0]$. Both estimates hold there and (15) is affine
in $\sigma$. Derivatives of the multiplier are bounded as required
because $y'=-y$. All tolerances, cutoffs and $\Sigma$ can be
chosen before increasing $v_0$ and $s_r$ for the uniform
angular estimate.

Thus (O8) holds with the **same** phase and zero band term on
all nontrivial characters. Sum and use the quadratic source as
in [One-sided, First §3](../OneSided/First.md), without any cost
for a change of weight. Briefly, $W(s)=\|e^{-2t}\mathcal U(t)\|_{t\ge s}$
is rapidly decreasing in $s$ with all exponential rates, and
$e^{\Phi(s)} W(s)$ is bounded by the norm with this common weight,
finite for each cap. The source costs $C e^{Ls}W(s)^{3/2}$ on
the cut in square sum. The extra $W^{1/2}$ absorbs the large
$s$ part and the weight on any fixed strip is bounded uniformly
in the cap. Fatou's lemma gives $X(\alpha)<\infty$.

## 3. Slopes for raising a rate

Suppose $X(a)<\infty$, $\alpha\le a<A_*$, and put
$\lambda=9a/5$. We construct weights satisfying, before eventual
capping,
$$
         \tfrac35\, 2\lambda x\le \Phi\le 2\lambda x .              \tag{16}
$$
In (13) if $\lambda>(101/100) C_P$, take $l=\lambda x$,
$\Phi=2\lambda x$ and $\sigma=M_0\rho$ in (O4). The mass
after division by $2l$ includes
$$
       (1-\sigma)(\lambda^2-2P)x^2-C_0\rho ,
$$
strictly positive with a uniform margin times $x^2$ for
large $s$. The rest of (O7) follows at once from (O6).
As above the notation $M_0,C_0$ refers to (O4).

When $\lambda\le(101/100) C_P$, take
$$
 \begin{split}
       L&=\min(\lambda,C_P),\\
       \mu(y)&=\tfrac{99}{100}\big(L^{-100}+F_P(y)^{-50}\big)^{-1/100},\\
       l&=x\mu(y),\qquad
       \Phi=2\int_0^x \mu(v/r^2)\,dr.                            \tag{17}
 \end{split}
$$
This is a separate weight for each character. The slope
satisfies $\Phi'=l$, $c x\le l\le\lambda x$ for a fixed
$c>0$, and $|l^{(i)}|\le C_i l$ through order three by
(14), compact parameter ranges and bounded relative derivatives
of $F_P$ under $y\partial_y$. In (15) the terms other than
the $\chi^2$ term now read
$$
        \sigma(F_P-\mu^2)-2P+B y^2+\mu^2-y(\mu^2)_y .             \tag{18}
$$
Near zero take $\sigma=3/2$ as in §2. At zero (18) equals
$(2P-\mu(0)^2)/2$, bounded below by a positive constant by
(17). Away from zero,
$F_P-\mu^2\ge(1-(99/100)^2)F_P$ and $|y(\mu^2)_y|$ is bounded.
Thus take $\Sigma$ sufficiently large in the second region
and proceed as in §2 with a smooth interpolation. The constants
may be chosen uniformly over $P,\lambda$ in this step. A decreasing
slope on a portion of the cylinder causes no problem by the
$l^2$ term in (O6).

## 4. The lower phase bound

It is important to bound the **integrated** cost, since the
minimum of $F_P$ can be small. Let $y_*=A/(2B)$. Then
$$
   F_P(y)/C_P^2=1-r+r(y/y_*-1)^2,\qquad
                         r=A^2/(8BP)\in(0,1).
$$
Thus $\min(1,\sqrt{F_P(y)}/C_P)\ge\min(1,|y/y_*-1|)$.
From (17) and $L\ge100\lambda/101$,
$$
     \frac{\Phi}{2\lambda x}
          \ge \frac{99}{101}\,2^{-1/100}
                   \int_0^1\min(1,|z/t^2-1|)\,dt,\qquad
                          z=y/y_* .                               \tag{19}
$$
Here $\min(L,\sqrt F)\ge L\min(1,\sqrt F/C_P)$.
Split at $\sqrt{z/2}$ and $\sqrt z$ when inside the integration
interval. The integral is
$$
 \begin{cases}
       1-(4-2\sqrt2)\sqrt z+z,&0\le z\le1,\\
       2\sqrt{2z}-z-1,&1\le z\le2,\\
       1,&2\le z .
 \end{cases}
$$
Its minimum is $4\sqrt2-5>13/20$. Since $2^{-1/100}>99/100$
by the binomial bound on $(100/99)^{100}$, this proves (16).
The loss in this bound is small enough because the source
is genuinely quadratic.

## 5. Passage to the new rate

On each nontrivial character take a cap arbitrarily far out,
tapering $l'/l$ smoothly to zero on a translated unit interval
and keeping the resulting slope constant beyond. For (17),
$l'/l\to1/2$ as $s\to\infty$ on a fixed character, so the
taper can be put where the logarithmic derivative is positive.
The capped phase is at most the original, and relative bounds
remain uniform. Since $m\ne0$, we can take this position so far
out that $\chi^2$ dominates any fixed multiple of
$1+v+|\chi n|+A_*^2 x^2$. On (13) the multiplier of (15)
equals $3/2$ out there when (17) is used, so (O7) continues
to hold with the same constants. This is also immediate in
the cases using (O4) or the small-$v$ or $P>D$ estimates.
Thus (O8) applies. Take the cap to infinity on each character
using Fatou, using the upper phase bound on the source.

In summing, use the refined bound $C e^{Ls}W(s)^{19/10}$
in square sum for that source. This follows from
[Dense, Projection §1](../Dense/Projection.md) by taking its
interpolation scale $h=W(s)^{1/(20d)}$ and Taylor order at
least $19d$ with the notation there. Each factor gains the
power $19/20$. Since $W(s)\le X(a)e^{-2a x}$, one has
$2\lambda-2a(19/10)=-a/5<0$. The right side of (O8) in
square sum is finite. For the fixed-strip term the rates and
the upper weight are bounded there. The lower estimate (16)
therefore gives
$$
                       X(27a/25)<\infty .
$$
This proves the rate increase without any a priori finiteness
of a character-dependent uncapped norm. Finitely many iterations
reach the fixed threshold $A_*$. The vanishing argument cited
after (12) now proves the whole joint torus acts on a collar.

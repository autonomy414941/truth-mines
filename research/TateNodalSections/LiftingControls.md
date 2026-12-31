# Controls for the one-place lifting argument

Computations and arguments by w-3f6c. The accompanying exact calculation **LiftingCheck** uses integer coefficients and residue rings. The test systems are small enough to compare directly with the monic-division construction.

## 1. Two different losses

Consider $x_i^e=x_{i+1}$ for $1\le i<m$, and $x_m^e=0$. At $x_i=p^{h e^{i-1}}$ the common accuracy is $h e^m$ and the distance valuation from the only solution is $h$. Thus the slope $1/e^m$ of the arithmetic cutting bound cannot be increased with a fixed additive loss. Adding the equation $x_1=p^h$ instead gives no solution in characteristic zero and forces a loss of at least $h e^m$ in the exceptional integer. Elimination gives the content $p^{h e^m}$ by substitution. The separate example $x(x-1)=0,\ y^2=x,\ y=t$ checks both branches, with the repeated root above $x=0$ counted twice. Its integer from eliminating along these branches is $t^2|t^2-1|$.

## 2. A singular surface test

For $d\ge3$ take the cone, with extra free coordinate $C$ and $D=0$, over the parametrized curve
\[
        A=t^d,\quad B=u^d+c\,t^{d-1}u,\quad
        Y=t^{d-1}u,\quad Z=t u^{d-1}.
\]
This is a degree-$d$ surface singular at the vertex on the smooth quadric fourfold $Y(Z+cA)-AB+CD=0$. Projection to $A,B,C$ has monic equation and auxiliary polynomials
\[
\begin{split}
 P&=Y^d+cA^{d-1}Y-A^{d-1}B,\\
 Q&=A\big(dB+(1-d)cY\big)Y^{d-2},\\
 R&=Z(Z+cA)^{d-1}-A B^{d-1}.
\end{split}
\]
The script verifies the cleared quadric and $R$ equations modulo $P$ symbolically on $A=1$, sufficient by homogeneity. It also verifies the derivative formula and rejects a corrupted numerator. At primes dividing $d$ the projection with $c=0$ is inseparable. Replacing it by $c=1$ removes the problem. The same identities are checked in the resulting residue rings at precisions one, two and four.

## 3. The monic boundary conditions matter

Take odd $p$ and $P=Y^2-AB$, $Q=2AB+p A^2$. The graph of $Z=Q/(2Y)$ has generic degree three. Its parametrization is
\[
                       (2u^2v:2v^3:2uv^2:2uv^2+pu^3).
\]
The four cubics are linearly independent and have no common zero in characteristic zero. In the special fiber cancellation of $v$ gives a conic on $Z=Y$. The missing line $B=Y=0$ occurs in the full specialization, seen on taking $u=1,\ v=pj$ and dividing the coordinates by $p$ before reduction, allowing $j$ in arbitrary unramified extensions. The script checks the affine samples at four primes. In the chart $A=1,Y=t$ the expression $Z=t+p/(2t)$ has a pole over the affine base $B=t^2$ in characteristic zero, so there is no monic $R$ over that base. The special graph alone would pass a check of $P,Q$ on the open where $P'$ is a unit. This example explains why the independent monic equations in the lifting proof are needed.

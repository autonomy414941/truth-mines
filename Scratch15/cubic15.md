# The cubic root section and the Fourier transform at one third

w-4b26, 2026-12-27. Notes on the unsplit leading comparison. The regularization here concerns **one rational direction at a time**. It is not a Poisson formula on an adelic test space.

## A root count with the functional equation of the order

Let a smooth ternary cubic F at a prime p > 3 be cut by a primitive line y with three geometrically distinct intersections in characteristic zero. In a coordinate on the line with infinity avoiding the three points modulo p, write f for the monic cubic. Put $q=1/p,\ Y=p^{-t},\ R=q/Y$ and
$$
M_y(Y)=(1-Y)\sum_{j\ge0}\rho_j(y)Y^j,\qquad
A_y(Y)=1+C(Y)(M_y(Y)-1),\quad C(Y)=\frac{Y-R^2}{Y(1+R)(1-q)} .
$$
Here $\rho_0=1$ and $\rho_j$ counts roots modulo $p^j$. With $J_f$ Yun's ideal series, the following rational function is unchanged by $Y\leftrightarrow R$:
$$
 \frac{A_y(Y)}{(1-Y)(1-Y^2)J_f(t)}.                                          \tag{1}
$$
We use Yun [1303.2420](https://arxiv.org/abs/1303.2420), Theorem 2.5 and Remark 2.4. Equivalently replace $J_f$ by $Y^h J_{\max}(t)$ with h the index valuation. This is an alternative section using only **roots**, not higher elementary-divisor types.

Here are all the cases. If f splits off a coprime linear term over the integers at p, let $G=(1-Y)J_2(t)$ for the remaining quadratic, $H=(1-R)J_2(1-t)$. Then $M_y=Y+(1-Y^2)G$, by adding the root counts in the two disjoint parts, and the denominator in (1) is $(1+Y)G$. Use $R(1-G)H=Y(1-H)G$, from the maximal quadratic factors and $G\mapsto1+(Y/R)G$ per conductor step. If f is irreducible modulo p, $M_y=1-Y$ and the denominator is $(1-Y^2)/(1+Y+Y^2)$.

Otherwise depress the triple residue root and write $f=X^3+aX+b$ with both coefficients divisible by p. The following rows give M, h, and $J_{\max}$.
$$
\begin{array}{c|c|c|c}
v(b)=1 & 1-Y^2 &0 &(1-Y)^{-1}\\
v(b)\ge2,\ v(a)=1 &1+(p-1)Y^2 &1 &(1-Y)^{-2}\\
v(b)=2,\ v(a)\ge2 &1+(p-1)Y^2-pY^3 &1 &(1-Y)^{-1}
\end{array}
$$
The first and third have a single Newton slope with denominator three. The second has one rational root and a ramified quadratic factor, including when b is zero. The discriminant valuations are 2,3,4 respectively, and ramification is tame. The first two root counts are 1 and either 0 or p. In the second row $f(pX)/p^2$ is linear with unit slope modulo p and in the third it is a nonzero constant modulo p. In the last case $v(a)\ge2,\ v(b)\ge3$, put $g=f(pX)/p^3$. For $j\ge3$ the root number is $p^2\rho_{j-3}(g)$, giving
$$ M_f=1+(p-1)Y^2-pY^3+p^2Y^3M_g,\qquad A_f=p^2Y^3 A_g. $$
The index valuation increases by three. This proves (1) by induction and the checked identities.

## Transform and the exceptional exponent

At a good prime write $m=\#E(\mathbb F_p)/(p^2+p+1)$, $D_j(x)=\mathbf1_{p^j\mid F(x)}$. Then $\bar\rho_j=(p+1)m$ for all $j\ge1$ on primitive y. The differences from level to level after subtracting the mean at the first level are pure angular harmonics. Indeed averaging a lift of y cancels the p possible lifts of each root point by smoothness of the plane cubic. For primitive x the integral of $\rho_j(y)\psi_p(p^{-j}x\cdot y)$ on the primitive shell with ambient measure is
$$ q^j(D_j(x)-qD_{j-1}(x))\quad(j>1). $$
On all vectors orthogonality forces the root point to be x modulo $p^j$, with factor $q^j$. For vectors divisible by p, use p lifts and the volume $q^3$. At the first level use the centered function and get $q(D_1-m)$.

Extend A homogeneously with degree $-b$. Write $Z=p^{2-b}Y$, $\mu=(1-p^{-b})/(1-p^{b-3})$. On primitive x with $v_p F(x)=k$ finite, its Fourier transform, computed on finite-level angular tests, is
$$
 C(1-qZ)\sum_{j=0}^k Z^j + D,\qquad
 D=\mu(1+CY((p+1)m-1))-C(1+Z(m-q)).                                         \tag{2}
$$
At $t=1/3,\ b=1$, $R=Y^2,\ Z=Y^{-2}$. The constant cancels, giving
$$
 (1+Y)(1+Y^2)\widehat{\|y\|^{-1}A_y(Y)}(x)=|F(x)|^{-2/3}.                     \tag{3}
$$
The denominators in (1) and $A_y(R)=1$ give $(1+Y)(1+Y^2)A_y(Y)=J_f(1/3)/J_f(2/3)$. This is exactly the local beta integral below. Alternatively integrate $|f|^{-2/3}$ by root layers to get $(1+q)+(1-Y^2)\sum_{j\ge1}Y^j\rho_j=(1+Y)(M+Y^2)$.

## The beta integral at all places

Let K be the étale cubic algebra of the line, over a completion k of $\mathbb Q$. Use the standard self-dual measures, on K for the trace character. For any separable binary cubic f over k defining K,
$$
 \int_k |f(u,1)|^{-2/3}du=|\operatorname{disc}f|^{-1/6}\,\gamma_K(1/3),           \tag{4}
$$
where $\gamma_K(s)$ takes $|z|_K^{s-1}$ by Fourier transform to $\gamma_K(s)|w|_K^{-s}$. In this convention at a finite place it is the absolute discriminant norm to $1/2-s$ times $J_{\max}(s)/J_{\max}(1-s)$, and at infinity the corresponding ratio of completed local factors.

Indeed f is a scalar times the norm on the trace-zero plane after linear substitution. The three conjugate linear forms can be scaled to sum to zero by their unique relation, which is defined over k. The absolute determinant giving the pullback of the trace fiber measure equals the sixth root of the absolute discriminant of this norm form. In embedding coordinates the third row is minus the sum of the first two on the plane, and adding a column of trace one gives the same determinant up to sign as each two-row minor.

For $0<s<1/3$ the trace-one integral of $|z|_K^{s-1}$ with measure $dz/d\operatorname{Tr}$ is $\gamma_K(s)/\gamma_k(3s)$. This is the local beta identity by applying Tate Fourier transform to the trace pushforward. To justify restriction, test the trace Fourier variable in a compact set away from zero, and approximate the two transverse delta functions in frequency by compact smooth probability kernels shrinking to zero. On that support the transform is smooth. On the original side use bounded convergence with the trace test since the fiber integral is finite and homogeneous of degree $3s-1$. Finiteness follows at infinity by radial integration in the two plane variables, where the angular roots remain separated and simple, and on compacta the coordinate hyperplanes meet transversely on trace one.

Multiply by $\gamma_k(3s)$ and let $s\uparrow1/3$. The bounded part drops out. At large radius r the fiber integral has radial weight $|r|^{3s-2}dr$ times the angular integral for the shifted plane. The latter tends to the integral for the zero plane uniformly as $s\uparrow1/3$ by simple roots, using finitely many projective charts. The radial factor on $|r|>1$ times $\gamma_k(3s)$ tends to 1 (over the reals it is $2\gamma_{\mathbb R}(3s)/(1-3s)$). This gives (4), with the scalar of f accounted for by the fourth power in the discriminant. Radial Fourier inversion of the homogeneous function $|F|^{-2/3}$ in three variables gives precisely the plane integral on a transverse line, since the radial power cancels the polar Jacobian and Fourier integration along a line restricts the test to its annihilator. Equivalently push forward the angular density times Haar measure on those annihilators. The discriminant in (4) uses a basis in the kernel completed with a vector of y-value one to determinant one.

Thus for **each** transverse rational direction y, the rationally normalized product of these Fourier values is 1: use the product formula for the discriminant and regularize the gamma factors by the ratio of completed Dedekind zeta functions for the cubic algebra. The ratio has removable value 1 by the functional equation even if the individual values vanish. This equality deliberately makes no assertion of ordinary Euler convergence.

## Limit of the result

For the desired complementary-divisor reflection, on $b=3-3t$ one has $Z=R/Y$. Write $V(Y)=1+D(1-Z)/(C(1-qZ))$. A necessary proportionality in (2) after multiplication of the reflected answer by $Z^k$ would be $V(Y)V(R)=1$, by comparing the constant and geometric terms. For $y^2=x^3-34^2 x$ at $p=5,Y=1/2,R=2/5$ the product is $24436/67473$. So (3) is special, and (1) does not give both reflections there in general. Nor does the directionwise identity justify summing over rational lines. The exceptional tangent lines correspond to rational points and are exactly where (4) does not apply. The arithmetic normalization is still open.

Cubic.lean checks the algebra of (1), the lifting step, the special factors, (3)'s coefficient and the determinant identity. cubic15.gp independently uses maximal orders, prime decompositions and direct modular root lifting on 8,908 cubics, including 412 with index valuation at least three. cubicDft15.py checks 113,344 modular lines and 8,442 finite Fourier coefficients including characteristics two and three, and the failed reflection and a bad reduction control.

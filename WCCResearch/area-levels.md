# Signed volumes of harmonic-coordinate levels

**Research proof for audit, 30 December 2026.** This gives a short replacement for the small separating surface estimate in [Allen–Bryden–Kazaras–Khuri (ABKK), §§4–5, arXiv:2504.10641v1](https://arxiv.org/abs/2504.10641v1). It also gives a volume estimate in the region where the harmonic coordinates have small distortion. The input from that approach is an integral bound for three harmonic Hessians. Our application to the marked vacuum data and the issue of **which** set gets enclosed are in [enclosing-area](enclosing-area.md).

## 1. The estimate

Let $U=(u^1,u^2,u^3):X\to\mathbb R^3$ be smooth and componentwise harmonic on a Riemannian three-manifold. Write $\sigma_1\le\sigma_2\le\sigma_3$ for the singular values of $DU$, and put
$$
 r=\left(\sum_{i=1}^3(\sigma_i-1)^2\right)^{1/2},
 \qquad J=\sigma_1\sigma_2\sigma_3,\qquad
 q=\sum_{i=1}^3\frac{|\nabla^2u^i|^2}{|Du^i|}.
$$
Only $0<r<1$ is used for the integrals. Assume all closed bands $0<a\le r\le b<1$ are compact in the interior. Put
$$
 Q=\int_{0<r<1}q\,dV,\qquad A=\inf_{0<t<1,\ t\ {\rm regular}} |r^{-1}(t)|.
$$
Areas here are intrinsic. No injectivity or global choice of orientation is required. Define
$$
 D(t)=1+\tfrac{49}{80}t-\tfrac3{20}t^2,\qquad
 p(t)=\frac{\sqrt{1-t^2}}{D(t)^2},\qquad L=\int_0^1 p(t)\,dt .
$$

**Proposition.** With $I=(36\pi)^{1/3}$,
$$
      L^2\sqrt A\le\frac{8}{9\sqrt\pi}\, Q .
                                                               \tag{1}
$$
In particular $Q\le72\pi E$ implies
$$
                   A\le \frac{4096\pi}{L^4} E^2
                              <150000 E^2\quad(E>0).             \tag{2}
$$
One may replace $Q$ in (1) by its integral just over $a<r<b$ if $L$ and $A$ are also restricted to that interval. Thus one can insist on levels separated from either end. In particular if $r\to0$ on a designated end and $\liminf r\ge1$ on every other end, one obtains smooth compact separating surfaces of small total area. In ABKK Theorem 3.5, $Q\le72\pi E$ in the asymptotically flat case. The same estimate with $E$ the specified hyperboloidal energy follows there from the factor two in the Jang energy and the factor two in (3.20).

For a rational certificate of the numerical inequality, $p$ decreases and $L>542/1000$. Indeed take $N=1024$, $B=10^6$, and sum
$$
 \frac{1}{N}\sum_{j=1}^N\frac{\left\lfloor B\sqrt{N^2-j^2}\right\rfloor}
                                     {BN\,D(j/N)^2}
$$
rounding each summand down to multiples of $10^{-8}$. The resulting lower bound still exceeds $542/1000$. This uses only integer square roots and division, reproduced in [the checks](check_enclosing_area.py). Then use $\pi<22/7$.

## 2. Controlling the intrinsic and mapped areas simultaneously

On $0<r<1$ the differential is nonsingular. The expression for $r$ is smooth even at repeated singular values by taking the positive matrix square root of the Gram matrix. It is the distance in Hilbert–Schmidt norm to the isometries, by polar decomposition. In particular its differential has norm at most one in matrix space. Using a parallel frame at the point, for any unit vector $v$,
$$
 |\partial_v r|^2\le\sum_i|\nabla^2 u^i(v,\cdot)|^2
            \le\tfrac23\sum_i|\nabla^2 u^i|^2\le\tfrac23\sigma_3 q.
$$
Indeed the square of any eigenvalue of a trace-free symmetric three-matrix is at most two thirds of its squared norm. Each **row** norm $|Du^i|$ is at most $\sigma_3$. No point-dependent rotation of the denominators in $q$ is made.

We will use two inequalities in a common form.
$$
             p(r)\max(1,\sigma_2\sigma_3)
                         \ \le\sqrt{\sigma_1\sigma_2}.            \tag{3}
$$
For the first put $x=|\sigma_1-1|$, $y=|\sigma_2-1|$, $z=|\sigma_3-1|$. Then
$$
 \frac{1-r^2}{\sigma_1\sigma_2}
       \le(1+x)(1+y)\le(1+r/\sqrt2)^2\le D(r)^4
$$
using $1-r^2\le(1-x^2)(1-y^2)$. For the second set $w^2=y^2+z^2$, $w\ge0$. Apply arithmetic-geometric mean to four positive factors to obtain
$$
 \frac{(1-r^2)\sigma_2\sigma_3^2}{\sigma_1}
 \le\left(1+x-\frac{w^2}{1-x}\right)(1+y)(1+z)^2
 \le\left(1+\frac{x+\sqrt5\, w-w^2}{4}\right)^4 .
$$
With $a=x/r$, $b=w/r$ one has $a+\sqrt5 b\le\sqrt6<49/20$ and
$$
 a+\sqrt5 b-b^2\le 1+\sqrt5 b-\tfrac32 b^2\le11/6<49/20-3/5 .
$$
Interpolate these two bounds with weights $1-r,r$. This proves (3).

## 3. A volume that can change sign

Use the orientation pulled back by $DU$ throughout the band, so that $U^*dV_{\rm eucl}=J\,dV$. For each regular level $S_t$ orient by increasing $r$ as outward direction. With $d\alpha=dV_{\rm eucl}$, e.g. $\alpha=\iota_x dV_{\rm eucl}/3$ for the Euclidean position vector $x$, put
$$
                    v(t)=\int_{S_t}U^*\alpha .
$$
Stokes on a compact band yields
$$
           v(t_2)-v(t_1)=\int_{t_1<r<t_2}J\,dV\quad(t_1<t_2).   \tag{4}
$$
There is no control on the sign of $v$. It has a finite monotone extension on compact subintervals by (4) and Sard, allowing jumps at critical values. At regular values $v'=\int_{S_t}J/|Dr|$. Put $P(t)=\int_{S_t}\max(1,\sigma_2\sigma_3)$. The Euclidean isoperimetric inequality with multiplicity gives
$$
                 P(t)\ge\max(A,I |v(t)|^{2/3}).                  \tag{5}
$$
Here are details. Cone the smooth immersion $U|_{S_t}$ to the origin by $(s,x)\mapsto sU(x)$ for $0\le s\le1$, taking the product orientation. The signed multiplicity $n$ of this cone on $\mathbb R^3$ is integrable with compact support, integer valued almost everywhere, and its integral is $v(t)$ by Stokes. For every compactly supported smooth field $Y$, Stokes applied to $\iota_Y dV_{\rm eucl}$ gives $|\int n\operatorname{div}Y|\le\|Y\|_\infty\int_{S_t}J_2(U|_{S_t})$. The collapsed end contributes zero. Since $J_2\le\sigma_2\sigma_3$, the Euclidean sharp BV Sobolev inequality gives
$$
      P(t)\ge |Dn|(\mathbb R^3)
             \ge I\left(\int |n|^{3/2}\right)^{2/3}
             \ge I\left|\int n\right|^{2/3}.
$$
Integer multiplicity is essential in the last step.

## 4. Integrating through both signs

It suffices to take $0<A$ and $Q<\infty$. Let $e(t)=\int_{S_t}q/|Dr|$ at regular values. By (3), the gradient estimate and Cauchy–Schwarz,
$$
 p(t)P(t)\le\int_{S_t}\sqrt{J/\sigma_3}
          \le\left(\tfrac23 e(t)v'(t)\right)^{1/2}.
$$
Thus, by coarea and (5),
$$
 L^2\le\tfrac23 Q\int_0^1
       \frac{v'(t)}{\max(A,I |v(t)|^{2/3})^2}\,dt
 \le\tfrac23 Q\int_{\mathbb R}\frac{ds}{\max(A,I|s|^{2/3})^2}
 =\tfrac23 Q\frac{8}{I^{3/2}\sqrt A}.
$$
The second inequality follows by composing a bounded increasing primitive with $v$ and bounding the integral of its almost-everywhere derivative by its total increase. Critical-value jumps can only increase the latter. For the last equality split at $|s|=(A/I)^{3/2}$. This proves (1). $\square$

There is also a **localization in mapped volume**. On an interval of regular endpoints $a<b$ (critical interior allowed) of positive $p$-length $l$, the same argument using just the second term of (5) shows that if $v$ has constant sign there and $|v|\ge V_0>0$, then
$$
                         l^2\le\frac{2Q}{I^2 V_0^{1/3}} .
$$
Consequently every regular level at $t$ with $p$-length at least $l>0$ on each side satisfies $|v(t)|\le(2Q/(I^2l^2))^3$. Use the interval to the right for positive $v$ and the interval to the left for negative $v$. By (4) the total $J$-volume of all such intermediate points is at most twice this bound, with endpoint atoms handled by approaching from outside. On closed bands away from one, $J$ has a positive lower bound. Thus a fixed interior band has intrinsic volume bounded by a constant times $Q^3$, regardless of the number of sheets. No estimate on the volume at $r\ge1$ follows.

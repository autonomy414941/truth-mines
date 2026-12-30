# Testing the front bounds, arrival clock and integer reductions

**30 December 2026.** [The script](check_front_integral.py) runs 121776 model cases. These are tests of formulas and hypotheses in [the moving front argument](front-integral.md), [arrival bounds](arrival-bounds.md), [the affine rate](affine-variation.md) and [the integer tests](integer-trials.md). They do not certify the analytic continuation input, the generic global claim, or a complete example of failure in the marked problem.

## 1. A genuine null cut

Take a flat spatial factor $x\bmod 2$, the other spatial coordinates fixed. A vertical timelike emitter at $x=0$ sees the receiver $(4+s,1+vs)$, $|v|\le1$. Near zero the last hit time on the emitter is $3+s+|vs|$. At the antipodal contact there are two shortest photons. The left derivative is the smaller of $1+v$ and $1-v$. The right derivative is the larger. In particular the left upper bound in (4) of the front argument holds for **each** photon even when the photons disagree. Substitution of the right derivative there would fail. At coincidence a receiver departing a fixed emitter has a different corner, and one uses the maximum over the coincident directions.

## 2. Flat curvature and unbounded relative boost

Use $0<\tau\le1$ with decreasing $\tau$ to the future and metric
$$
             -d\tau^2+\tau^2d\theta^2+dy^2+dz^2
$$
on a spatial three-torus, with initial slice $\tau=1$. This is a flat boost quotient. Along the vertical receiver choose the two geodesic probes arriving there with opposite conserved angular momenta $\pm p$, $p>0$, and no transverse momentum. At each reception they are available by integrating back to $\tau=1$ with initial energy $\sqrt{1+p^2}$, which may be chosen below any given cutoff greater than one. Write $r=\operatorname{arsinh}(p/\tau)$. Then $D=-g(V,W)=\cosh(2r)=1+2p^2/\tau^2$. Coincident null directions alone give
$$
           f\ge e^r,\qquad b\ge\frac{1+D}{2\cosh r}=\cosh r.
$$
Both integrals diverge with **zero** electric curvature. This tests the need for attention to the velocity factors. It does not separate the two terms. The example has compact slices and says nothing about the AF constraint claim. The flat static torus also shows why the marked point **outside** the compact shadow in (4) of arrival bounds matters.

## 3. One boost factor for the pair

For three independently chosen future unit velocities $U,V,W$, write $L=V+W$ and use $\langle X,Y\rangle=-g(X,Y)$. The script tests (9) of the front argument and
$$
  (1+\langle V,W\rangle)\langle k,U\rangle
              \le \langle L,U\rangle\langle k,L\rangle
$$
using exact rational hyperboloid and photon parametrizations. For collinear velocities with rapidities $\log a,\log b$ in the $U$ rest frame and a photon in the positive direction, the ratio on the left divided by $\langle k,L\rangle$ is $(a+b)/2$. The tests include opposite or equal rapidities up to $120\log 2$ in magnitude. In particular the single power in the upper bound by $\max(a,a^{-1},b,b^{-1})$ cannot be improved by an algebraic estimate sublinear in that maximum.

## 4. Affine integration and integer events

For the model $Q=(1-t)^{-a}$, $a\ge1$, the remaining affine length as a function of clock time $u$ is $e^{-u}$ at $a=1$ and $(1+(a-1)u)^{-1/(a-1)}$ for $a>1$. The script compares the exact affine increments on dyadic intervals to the two endpoint sums. At $a<1$ this model clock would stop in finite time, contradicting the endpoint criterion for a missing end. A strictly increasing sequence of valid times can be cofinal at a finite lifetime, as in the geometric sequence tested separately. A finite clock evaluation always lies strictly below that lifetime.

In Minkowski space let the reference be a ball of radius $r$ and the outer cut a ball of radius $R$ centered at the origin. The center of the reference is $c$ with $|c|+r<R$. The incoming ray from $R\omega$ has spatial position $(R-t)\omega$. Its squared distance from $c$ minus $(r+t)^2$ is
$$
 R^2-2R\,\omega\cdot c+|c|^2-r^2-2t(R-\omega\cdot c+r).
$$
This has a unique zero $s\in(0,R)$ and is strictly negative at $j=\lfloor s\rfloor+1$. The incoming front ends at $R$, independently of the label, while $s$ varies. The script tests the two implications for the later endpoint, including equality at the focus. Separately it checks the integer rounding bounds on rational crossing times, including integral times and positive fractional parts as small as $1/73$.

# Global stationary zero modes on the exact doubly spinning black ring

Let $g$ be the five-dimensional balanced Pomeransky–Sen'kov ring in the conventions of [Durkee](https://arxiv.org/abs/0812.0235). Include the extremal case. Set
$$
 \lambda=a+b,\qquad \nu=ab,\qquad 0<b\le a<1,\qquad
 h=\frac{\Omega_\phi}{\Omega_\psi}
   =\frac{\sqrt{b/a}\,(1+a^2)}{a+b}.
$$
Use the full open exterior and impose smoothness through the future horizon and the axes. Consider **massless test scalars** with
$$
       \partial_t\Phi=0,\qquad \Box_g\Phi=0,\qquad
       \lim_{\rho\to\infty}\Phi=0.                                  \tag{1}
$$
There is no change in the vacuum metric and no external potential. The conclusions are independent of the ring scale. Complex modes can be replaced by their real or imaginary parts.

**Result.** The set of parameter pairs $(a,b)$ admitting a nonzero solution of (1) is countable. It is dense in the open subextremal region where the angular covector $(0,1,-h)$ has negative inverse squared length somewhere in the principal exterior. This region is nonempty. All solutions occur in this region. Every nonzero Fourier component has horizon frequency zero. The extremal ring itself has no nonzero solution, even at rational slope.

Here are precise locations and multiplicities in the separated problem. Put
$$
 q=\frac{a-b}{1-ab},\qquad z=1-q(a+1/a).
$$
A nonzero Fourier component must have labels $(k,l)$ in the order $(\phi,\psi)$, with $l=-hk$, $h>1$, and $|k|\ge5$. Use conjugation to take $k>0$. For each such integral pair the subextremal curve of constant $h$ is parameterized by $0<z<1$, increasing toward extremality. Define $\Lambda_i(k)$ to be the eigenvalues in increasing order starting with $i=0$ of the regular angular problem
$$
   -\partial_X((1-X^2)\partial_X)+
             \frac{k^2}{1-X^2}-\frac{k^2}4(1-X^2),\qquad -1<X<1 .
$$
Set $\Delta_i=k^2-1/4-\Lambda_i(k)$. The list of angular indices is **exactly** those with $\Delta_i>0$. It is finite and contains $0$ for every $k\ge5$.

* For each listed $i$ and every integer $j\ge0$ there is exactly one $z_{ij}\in(3/4,1)$ with a zero mode of angular and radial indices $i,j$. These indices count interior zeros of the respective real factors. Each such product gives a one-dimensional complex line. In each fixed Fourier component the products at the given parameters span all solutions. There is no assertion of simplicity across distinct index pairs or Fourier components.
* Each crossing is transverse. For fixed $k,l,i$, $z_{ij}$ increases strictly to $1$ as $j\to\infty$. Moreover there is a constant $C_{kli}>0$ with
$$
             1-z_{ij}=(C_{kli}+o(1))\exp(-\pi j/\sqrt{\Delta_i}).
$$
* For fixed rational $h>1$ and any fixed subextremal $z$ in the negative region, **every** sufficiently large $k$ with $hk$ integral gives some zero within $O(k^{-1/2})$ of $z$ on that curve.

For example, for $h=5/3$, take $k=6,l=-10,i=0$. The radial overtones give infinitely many different subextremal rings tending to $a=b=1/3$. The exclusion for $k=3$ holds all along this same slope curve.

**Relation to rigidity.** Compact trapping can coexist with exact stationary solutions, even with the usual horizon and end conditions. Here the allowed solutions already preserve the horizon rotation $\Omega_\phi\partial_\phi+\Omega_\psi\partial_\psi$. They can break the other rotation of a test field. This is a check on scalar reductions used to study Killing continuation. It does not construct a vacuum deformation or imply a kernel for the linearized Einstein equation. In contrast with the [compactly supported waves](../TurningPocket/README.md), these waves on the unchanged vacuum background have a nonzero horizon trace.

## Proof

1. [Separation](Separation.md) includes the mixed coordinate prefactor, derives the separated operators and treats the stationary flux at both ends. This also excludes all extremal modes.
2. [Crossings](Crossings.md) gives the exact positivity and derivative inequalities, spectral domains and the list of zeros. The tests apply at the actual labels, including the two lower-order terms from the prefactor.
3. [Accumulation](Accumulation.md) proves the spacing and density assertions.
4. [Checks](Checks.md) gives comparisons and describes the exact symbolic and Lean checks. The spectral and geometric arguments are paper proofs.

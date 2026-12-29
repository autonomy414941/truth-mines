# A single derivative test for local continuation

Here we give a sufficient condition for (L) of [Deformation](Deformation.md). It works with a variable smooth vacuum background and a nonhomogeneous receiving side. There is no frequency lattice assumption. It can be used only where other local continuation methods do not already apply.

Fix a point of a stationary timelike face and an incoming Killing field $Z$ commuting with $T$. In Gaussian normal coordinates take $\rho<0$ as the known side, $L=\partial_\rho$, and set $T=\partial_{y^0}$. Extend $Z$ by
$$
 \partial_\rho Z^\rho=0,\qquad \partial_\rho Z^a=-h^{ab}\partial_b Z^\rho
$$
for $g=d\rho^2+h$. Write $\pi=\mathcal L_Z g$ and take the variation $W$ of the orthonormal frame components of curvature for $g+s\pi$ using parallel frames along $L$ from a fixed negative slice. This is a computable linear differential and transport operation, regardless of whether the extended field is Killing. As shown in [Interface §§2–3](../StationaryLimit/Interface.md), $W$ and the accompanying frame and connection variations $Q$, including first derivatives in $Q$, satisfy
$$
 |\Box_g W|+|LQ|\le C\left(|W|+|\partial W|+|Q|\right). \tag{1}
$$
Both vanish on the known side. Vanishing of $W$ in a neighborhood of the point implies vanishing of $\pi$ in a smaller neighborhood, by the normal transport equations with zero data and the frame metric identity. One may take the initial frame invariant by $T$. With this choice $TW=0$ in components.

Take a smooth phase $\phi$ with
$$
 \phi(0)=0,\qquad L\phi>0,\qquad |d\phi|_g^2>0,\qquad
 \phi>0\text{ on }\{\rho\ge0\}\setminus\{0\}
$$
in a compact small coordinate box centered at the point. For example use $\rho+\epsilon |y|^2$ for any fixed $\epsilon>0$ on a small enough box. Let $\chi$ have compact support there and equal one near zero. Write
$$
 v_\tau=\chi e^{-\tau\phi}W,\quad E_\tau=\|v_\tau\|_2^2
$$
using the metric volume density and positive component norms. Use any smooth timelike vector field $B$ near the support.

**Theorem.** If extension fails at the point, then $E_\tau>0$ and
$$
 \int_1^\infty
 \frac{\tau E_\tau}{\tau^2 E_\tau+\|B v_\tau\|_2^2}\,d\tau <\infty. \tag{2}
$$
Consequently it suffices for local continuation that the integral diverge for some such choices, with zero denominator interpreted as the integrand $1/\tau$. The same statement holds if one uses $\chi e^{-\tau\phi}BW$ in the denominator, by the product rule and exponential smallness of cutoff errors in the failure case. This uses only the derivative in **one** timelike direction of the variation. In particular a bound by $C\tau\sqrt{\log(2+\tau)}\,\|v_\tau\|$ on that derivative suffices, even if restricted to a set on which $d\tau/(\tau\log(2+\tau))$ has infinite mass. No such bound has been established here for general vacuum metrics.

## Proof

If the field fails to extend, the transport observation above gives nonzero $W$ arbitrarily near zero, so $\log E_\tau=o(\tau)$. Indeed every small box of positive weighted mass gives the lower exponential estimate, and $\phi\ge0$ on the support of $W$. Errors on the supports of cutoff derivatives are then bounded by $O(e^{-c\tau})\|v_\tau\|$ for some $c>0$, including any fixed powers of $\tau$ from product rules. Suppress $\tau$ on $v$.

Put $V=\nabla\phi$, $a=g(V,V)$. The conjugated scalar wave operator has symmetric and skew parts
$$
 P_\tau=e^{-\tau\phi}\Box_g e^{\tau\phi}=S+A,\quad
 S=\Box_g+\tau^2 a,\quad A=2\tau V+\tau\Box_g\phi .
$$
Here $V$ acts by differentiation in $A$. Estimates below are componentwise with Euclidean norms for coordinate derivatives. Conjugating the transport equation gives
$$
 \tau\|\chi e^{-\tau\phi} Q\|\le
 C(\|\partial v\|+\tau\|v\|),\qquad
 \|P_\tau v\|\le C(\|\partial v\|+\tau\|v\|). \tag{3}
$$
The first follows by integration against the weighted $Q$ since $L\phi$ is bounded below, absorbing the bounded divergence of $L$ and undifferentiated $Q$. The second follows from (1) and the first. In particular potential derivative loss on the connection has already been accounted for by the differentiated transport system.

There are two useful bounds. First, the identity for $\langle v,Sv\rangle=\operatorname{Re}\langle v,P_\tau v\rangle$ and (3) imply
$$
 \|\partial v\|^2\le C(\|Bv\|^2+\tau^2\|v\|^2).
$$
Indeed $g^{-1}+C_0 B\otimes B$ is positive definite for large $C_0$. Integrate by parts and absorb the product $\|v\|\|\partial v\|$. Second, integrating the symmetric-skew cross term as in [Interface §1](../StationaryLimit/Interface.md#1-the-scalar-estimate), with the sign of the phase reversed, gives
$$
 |2\operatorname{Re}\langle Sv,Av\rangle|\le C\tau(\|\partial v\|^2+\tau^2\|v\|^2).
$$
Only upper bounds for the Hessian and derivatives of $\phi$ are needed. Thus (3) and the square of $S+A$ give
$$
 \|Vv\|^2\le C\tau^{-1}(\|Bv\|^2+\tau^2 E_\tau). \tag{4}
$$

Use the probability density $|v|^2/E_\tau$, with mean $m_\tau$ and variance $s_\tau^2$ of $\phi$. Differentiation gives $m_\tau'=-2s_\tau^2$, so the variance is integrable since $\phi$ is bounded. Integration of the divergence of $(\phi-m_\tau)|v|^2 V$ and $V\phi=a\ge c>0$ give
$$
 c E_\tau\le C s_\tau \sqrt{E_\tau}\left(\|Vv\|+\sqrt{E_\tau}\right).
$$
Use (4), square and divide to get the integrand of (2) bounded by $C s_\tau^2$. This proves the assertion.

## A background matrix test

For clarity, in a given box one may carry out this test using only the bundle of Killing jets and the background metric. Take a fixed point of the negative slice. For each initial jet transport it along fixed smooth families of paths in that slice to the starting points of the normal segments. Use the resulting vector components as the initial functions for the two Gaussian equations above. For jets of actual incoming fields this recovers their data. To make the frame prescription linear on all jets, orthonormalize the initial frame at first order using the symmetric correction for the varied metric. The initial correction is zero for incoming fields. All operations defining $W$ now give a smooth rectangular matrix $D(x)$ on a fixed finite-dimensional jet space. Smooth paths and frames exist in a sufficiently small box. One can restrict the domain to jets of fields on the known side, which are found by the Killing transport connection.

Form the two nonnegative matrices for the quadratic forms
$$
 H_\tau(j)=\|\chi e^{-\tau\phi}D j\|^2,\qquad
 J_\tau(j)=\|B(\chi e^{-\tau\phi}D j)\|^2 .
$$
They have the same domain and $\ker H_\tau\subset\ker J_\tau$. The maximum $b_\tau$ of $J_\tau/H_\tau$ over the nonzero quotient is finite. Take zero if the quotient is zero. Then
$$
 \int_1^\infty\frac{\tau}{\tau^2+b_\tau}\,d\tau=\infty
$$
is sufficient for continuation of all the incoming commuting fields at the point. This test can use a larger space of jets than the actual incoming ones. The extension of data to the larger space need not solve (1). Only the incoming fields use that estimate. Conversely failure forces convergence even for the maximum over the actual incoming space.

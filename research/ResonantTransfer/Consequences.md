# Growth costs and an explicit harmonic

Use [the transfer theorem](README.md) for a single pair of incident labels. The conclusions concern the Taylor coefficients of an amplitude family, with high frequency taken after fixing the labels and Taylor order.

## 1. Opposite temporal signs

Replace the two parameters by $e^{-\lambda H_1}z_1$ and $e^{-\lambda H_2}z_2$ with fixed real $H_1,H_2$. These are the logarithmic costs per frequency at the resonance, since the incident exponential on the left was normalized to give order-one linear amplitude at zero. For each target as in the theorem the resulting coefficient at $R$ has exponential rate
$$
 \lim_{\lambda\to\infty}\lambda^{-1}\log|h_\nu(R)|
  =\int_0^R q_\nu\,d\rho-i H_1-j H_2 . \tag{1}
$$
The same holds for the radial curvature coefficient.

Suppose all fixed mixed extreme coefficients at $R$ of **nonzero** temporal frequency $m_\nu$ have nonpositive upper exponential rate. Here temporal frequency refers to the $\theta$ component, which is a time direction after eliminating the spacelike translation. Choose coprime positive pairs $(i,j)$ approaching the cancellation slope $i/j=|m_2|/|m_1|$ without attaining it, with $i,j$ unbounded. One can take solutions of $i|m_1|-j|m_2|=\gcd(|m_1|,|m_2|)$ after choosing the signs. Then $|m_\nu|/A_\nu\to0$, and condition (4) of the theorem holds eventually on the whole fixed interval. Indeed $|m_\alpha|/A_\alpha$ is bounded by the maximum of the two input ratios for every nonnegative label. The target stays strictly evanescent as well.

Since $\int_0^R q_\nu\,d\rho / A_\nu\to s(R)-s_*$ by (2) of the theorem, divide (1) by the common asymptotic scale $i|m_1|\sim j|m_2|$ and pass to the limit in the resulting inequalities. This gives
$$
 \frac{H_1-(s(R)-s_*) A_1}{|m_1|}
 +\frac{H_2-(s(R)-s_*) A_2}{|m_2|}\ \ge 0 . \tag{2}
$$
There is no interchange of a Taylor series and a frequency limit. Inequality (1) is first used separately at each of the fixed labels. For the normalized real families of Construction, a uniform bound on each fixed parameter derivative on the final slice would suffice. A bound at one parameter value does not imply this premise.

Here is why (2) matters for a binary tree of pure growth rates. Suppose splits accumulate at $s=0$ from the right. At a split the parent label $m=m_1+m_2\ne0$, its positive growth rate $K=K_1+K_2$, and its cost $H\ge H_1+H_2$ use the children evaluated at the split. When moving down an edge of length $\delta$ toward earlier $s$, the rate increases weakly and the cost increases by at most $\delta$ times the new rate. In the geometry above the rates per $ds$ at the split are $A_i$. If (2) holds at each opposite-sign split with a fixed positive length $c$ in place of $s(R)-s_*$, such a tree with nonzero integer labels and positive costs cannot have costs tending to infinity along every descending path.

For completeness, the rate argument is as follows. Write $r=H/K$. In any subtree below height $c/8$ there is a vertex with $r<c/4$. Otherwise going from earlier to later heights on an edge gives a cost at least $(1-4\delta/c)$ times the earlier one. The product of these factors down any path is at least $1-4\sum\delta/c>1/2$, contradicting divergence of costs. Start at a vertex with $r<c/4$ and follow $J=(c-r)/|m|$. At a same-sign split choose the child with $r_i\le r$ by the cost inequality and additivity of rates. Then $J_i/J\ge |m|/|m_i|>1$. At an opposite-sign split write $M>N$ for the larger and smaller frequency magnitudes and $D=cK-H$. By (2),
$$
 0<D\le D_M+D_N\le(1-N/M)D_M .
$$
Consequently the larger child has $r_M\le r$ and $J_M\ge J$. Going down an edge costs at most $\delta$ in increasing $r$, and loses at most a factor $1-\delta/(c-r)$ in $J$, using the pre-edge value of $r$. Thus $r<c/2$ throughout the path and the cumulative factor is at least $1-2\sum\delta/c$. Since $J$ stays positive and bounded below, the integer labels are bounded. Only finitely many same-sign steps are possible because each increases $J$ by a factor bounded away from one, and $J\le c$. The remaining opposite-sign steps strictly increase the integer magnitudes. This is impossible.

This last paragraph is a rate model. Applying it to an arbitrary metric would require an actual tree decomposition, control of all incident channels, and bounds on the individual amplitude coefficients. None of these follows from smoothness alone in the argument here.

## 2. A thirteenth-order competing harmonic

Choose $u=301$, $m=u^2-1$, $b=u^2+1$ and take
$$
 k_1=(8m,8b,u),\qquad k_2=(-7m,-7b,u),\qquad
 d=8u^2/m^2,\qquad v_*=d/2 .
$$
The resonance is exact since $b^2-m^2=4u^2$. Both $A_i=u$, and $0<d<10^{-4}$. The sum has label $(m,b,2u)$ with turning value $v=d$. Take the final slice $v=2d$. The label $\nu=(6,7)$ gives $m_\nu=-m$ and $A_\nu=13u$. No proper nonempty sublabel has $m_\alpha=0$, since the first positive cancellation is $(7,8)$. Every such sublabel has $|m_\alpha|\ge m$ and $A_\alpha<13u$, proving (3). The two basic inputs have already turned by the final slice, whereas
$$
 A_\nu^2-(2d-v_*)m_\nu^2=157u^2 .
$$
For $W=m d^{3/2}$ the normalized output growth satisfies
$$
 \frac{\theta_\nu(R)}{W}
 \ge\frac{\sqrt{157}}{8\sqrt2(1+2d)^{5/6}}>\frac{11}{10}.
$$
Indeed $ds/dv=(1+v)^{-5/6}/6$. Thus for $6H_1+7H_2\le0.43 W$ the extreme coefficient has exponential rate strictly greater than $0.67 W$, including for the radial curvature. This conclusion uses all terms in that Taylor coefficient. It does not infer growth of the sum of different Taylor coefficients at a fixed nonzero amplitude.

## 3. Numerical check independent of the limiting recurrence

[Direct integration](integrate.py) uses the spacelike-line product subfamily, keeps the Lorentzian $3\times3$ block, and evolves the two linear Fourier modes and their quadratic mixed coefficient. It includes the nonlinear intrinsic Ricci and extrinsic terms. The initial data solve the Fourier Hamiltonian and momentum constraints at these orders by bounded linear corrections. No limiting quadratic transfer coefficient is used in evolution.

The test takes $s_*=0$, input labels $(2,2,1)$ and $(-1,-1,1)$, and the sum on $-.035\le s\le.055$. The first input turns before the final point. The output weights are as in (3) of the statement. Pull the final testing vector along the projected connection and divide out the scalar transport and the two measured incident components at the saddle. Formula (4) of Transfer predicts
$$
 -\frac94\sqrt{\frac{\pi}{27/4}}=-\frac{\sqrt{3\pi}}{2}
 \simeq -1.53499006 .
$$
For reproducibility, one run using double precision and DOP853 gave the following. The last column uses the normalized scalar and momentum residuals of the mixed mode at zero.

| Frequency | Measured value | Absolute error | Constraint norm |
|---:|---:|---:|---:|
| 128 | $-1.32014701$ | $0.215$ | $5.11\,10^{-12}$ |
| 512 | $-1.51069194$ | $0.0243$ | $7.15\,10^{-13}$ |
| 2048 | $-1.53023869$ | $0.00475$ | $2.16\,10^{-13}$ |
| 8192 | $-1.53379304$ | $0.00120$ | $8.12\,10^{-13}$ |

This diagnostic is separate from the proof and does not compute the full order-thirteen solution. The [exact checks](check.py) at order thirteen enumerate the sign counts by a finite recurrence. There are 34,775,040 ordered binary histories with every vertex nonparallel, all with the same sign in the selected component.

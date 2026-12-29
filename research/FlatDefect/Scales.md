# A constraint on the frequency scale

There is a restriction independent of the quadratic identity. Fix a smooth real phase $\phi(\rho)$, $\phi(0)=0$, $\phi'\ge c>0$ on the slab. It need not come from a target. Use (1) of [Weighted](Weighted.md) with $W=e^{-\lambda\phi}$ and $d=1/\lambda$. The weight can now be varied continuously through $\lambda\ge1$. Write
$$
 dP_\lambda=\varepsilon^{-2}W^2\big(|u|^2+\lambda^{-2}|Du|^2\big)\,d\rho\,dx
$$
for the normalized probability measure before cutoff. Orthogonal angular projection to $|k|\le M\lambda$ in both $u$ and $Du$ gives a fraction $F_M(\lambda)$ of that integral, retaining the original denominator. Here $M$ is any fixed finite constant. Then
$$
 \int_1^\infty F_M(\lambda)\,\frac{d\lambda}{\lambda}<\infty. \tag{1}
$$
Thus, for each fixed threshold, the set of scales with at least that much mass at comparable or lower angular frequencies has finite logarithmic measure. This is an integral bound. It allows isolated scales, including sequences tending to infinity.

## 1. Variance

Let $\bar\phi_\lambda$ and $V_\lambda$ be the mean and variance of $\phi$ for $P_\lambda$. Differentiation gives
$$
 \bar\phi_\lambda'=-2V_\lambda-\frac2\lambda\operatorname{Cov}_\lambda(\phi,B_\lambda),
 \qquad B_\lambda=\frac{\lambda^{-2}|Du|^2}{|u|^2+\lambda^{-2}|Du|^2},
$$
setting the ratio zero at zeros of the density. Since $0\le B_\lambda\le1$, Cauchy–Schwarz gives $V_\lambda\le-\bar\phi_\lambda'+\lambda^{-2}$. Hence $\int_1^\infty V_\lambda\,d\lambda<\infty$. In particular no regularity or monotonicity of the angular spectrum is required.

## 2. Lower bound for the radial width of bounded angular frequencies

Denote the angular frequency by $k$, put $\zeta=k/\lambda$, and use the weighted Fourier pair
$$
 Z_k=\varepsilon^{-1}\chi W(\widehat u_k,d\,\partial_\rho\widehat u_k).
$$
For brevity write $\|\cdot\|$ for the norm in $L^2(d\rho)$ summed in squares over $|\zeta|\le M$. Then
$$
 \|\partial_\rho Z\|\ \le\ C_M\sqrt{\lambda}\,\|Z\|+O(\lambda^{-\infty}). \tag{2}
$$
To prove this, (2)–(3) of Weighted, valid for this phase, give the equation
$$
 d Z_k'=(M_{\rho,\zeta}-\phi' I+dB_{\rho,\zeta,d}) Z_k+f_k,\qquad
 \|f\|=O(d^\infty).
$$
Here $M_{\rho,\zeta}$ is the leading matrix in the twice weighted calculation before conjugation, with label $\zeta$. It is smooth also when $p=h_0^{-1}(\zeta,\zeta)\le0$, by [the polynomial formula](../ResonantTransfer/Propagation.md#1-spectral-projection). Its eigenvalues have real parts at most $\sqrt{p_+}$. The lower matrix is bounded on this compact range of labels.

It suffices to work in a fixed small neighborhood of zero, since the other pieces and their derivatives have exponentially small norm by flatness and (1) of Weighted. Use a smaller cutoff there, still identically one near zero. For $p(0,\zeta)\le c^2/4$, shrink the neighborhood uniformly so the leading shifted matrices have real parts of eigenvalues strictly below a fixed negative constant. On the complementary labels shrink it so $p(\rho,\zeta)\ge c^2/8$. There one has the smooth real growing projector $P_+$ and stable complement of [Propagation](../ResonantTransfer/Propagation.md#1-spectral-projection). All bounds including derivatives are uniform by compactness. Thus the first range, including all turning frequencies at zero, needs no eigenbasis.

For a strictly stable block $D$ choose its smooth positive definite Lyapunov metric $H$ with $D^*H+HD=-I$. Applied to $d v'=D v+g$ with compact support, integration of $d(v^*Hv)'$ gives $\|v\|\le C\|g\|$ after absorbing the bounded $dH'$ term for small $d$. Here $g$ is bounded in norm by $C d\|Z\|+O(d^\infty)$, including moving-frame terms, so $\|d v'\|\le C d\|Z\|+O(d^\infty)$. One may use finitely many smooth frames on the second label range or extend the stable matrix by $-I$ on the growing subspace.

The remaining component $w=P_+ Z_k$ obeys
$$
 (d\partial_\rho-b)w=g,\qquad b=\sqrt p-\phi',
$$
with the same bound on the summed norm of $g$. Here $b$ is real with bounded derivative. Integrating the squared norm gives
$$
 \|g\|^2=\|d w'\|^2+\|b w\|^2+d\sum_k\int b'|w|^2,
$$
hence $\|d w'\|\le C\sqrt d\|Z\|+O(d^\infty)$. Adding the estimates proves (2).

Finally $\|(\phi-\bar\phi_\lambda)Z\|^2\le V_\lambda$ by angular orthogonality, using a cutoff between zero and one. Integrating $(\phi-\bar\phi_\lambda)\partial_\rho |Z_k|^2$ by parts gives
$$
 c\|Z\|^2\le 2\sqrt{V_\lambda}\|\partial_\rho Z\|
 \le C_M\sqrt{\lambda V_\lambda}\|Z\|+O(\lambda^{-\infty}).
$$
On the bounded label range, inserting scaled angular derivatives increases the squared pair norm by at most the factor $1+M^2$. Restoring the outer cutoff region costs an exponentially small error. We obtain
$$
 F_M(\lambda)\le C'_M\lambda V_\lambda+O(\lambda^{-\infty}).
$$
Integrating proves (1).

## 3. Integer target scales

For a fixed integral spacelike target direction $\nu$, the phase $\psi$ in Weighted is fixed along $K=j\nu,\lambda=j$. In fact
$$
 \sum_{j\ge1} F_M(j)/j <\infty.
$$
For $j\le\lambda\le j+1$, the unnormalized spatial densities at $\lambda$ and $j$ are uniformly comparable both for the full fields and for a fixed angular projection, since $\phi$ is bounded and $\lambda/j\le2$. The allowed frequency ball only increases. Thus $F_M(j)\le C F_M(\lambda)$ and the series follows from (1). The same proof works on each fixed-step arithmetic progression of positive scales.

Along any sequence with $F_M\to0$ for every finite $M$, the finite part of the correlation (1) in [Correlation](Correlation.md) vanishes by Cauchy–Schwarz. In the fixed integral direction case such sequences can be chosen by the summability just proved. For them the total stress of each of the two null lines at infinity must vanish separately by (2), (5), (6) of Correlation, since their tensor squares are linearly independent. The stress here is a shifted complex correlation. This conclusion does not give vanishing of the positive unshifted energy.

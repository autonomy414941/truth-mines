# Radial cost of a stationary angular commutator

Use $s=-\log\rho$, $D=\partial_s$ on the chosen positive side. All compact cut norms and the connection $\nabla$ are fixed at zero. For functions of $s$ use the measure $ds$ times the cut density. Compactness and the rank argument in [Degenerate collar](../DegenerateCollar/README.md) apply to the rotations $S,K$, including when they generate only a circle. Both actions preserve $\Gamma$. All jets of the coefficient triple in these coordinates are invariant under their joint closure by [Intrinsic jets](../IntrinsicJets/README.md). In particular $\mathcal T$ and $b$ in (1) are flat at zero.

## 1. Angular equation

Let $\mathcal U=(b,(I-\Pi)h,(I-\Pi)F)$ and $y=e^{-s/2}b$. Take a fixed cutoff $\eta$ in a sufficiently far cylinder, equal to one above it, and zero below. Use
$$
           v=e^{\tau s}\eta y,\qquad \tau\gg1 .
$$
The averaged metric construction of [Projection](../Dense/Projection.md) gives
$$
 \|P_\tau v\|^2+\|e^{\tau s-2s}\mathcal U\|^2
 \le C\left(\|Dv\|^2+\|\nabla v\|^2+\|Hv\|^2+\tau^2\|v\|^2\right)
          +C e^{C_0\tau},                                        \tag{2}
$$
where the $\mathcal U$ norm is over the given tail of full cuts. Here
$$
\begin{aligned}
 H&=e^s\mathcal L_S/c,\qquad Z=\mathcal L_K/c,\qquad
 Y=H+Z+Y_e,\qquad R=D+Y,\\
 \mathcal A&=\mathcal A_*+\nabla^*(a-a_*)\nabla,\qquad
 \mathcal A_*=2\mathcal H/c+1/4,\qquad
 \mathcal Q=\mathcal A+Y^2,\\
 P_\tau&=e^{\tau s}(-R^2+\mathcal Q)e^{-\tau s}
            =L+2\tau R,\qquad L=-R^2+\mathcal Q-\tau^2 .
\end{aligned}
$$
The constant $c>0$, $a$ and $Y$ are formed as in [Critical, Radial §4](../Critical/Radial.md#4-symmetric-form) from the averaged coefficients. The operator $Y_e$ is skew, a first-order term of size $O(e^{-s})$ in $\nabla,H,1$, with the same bounds for its first few cylinder derivatives. In particular it is the sum of the skew divergence adjustment of a small ordinary drift and a small invariant scalar times $H$. The self-adjoint $\mathcal H$ is [Indicial (6)](../IntrinsicJets/Indicial.md). The principal $a_*$ is positive definite, and all averaged angular coefficients are invariant under the compact torus.

Here are details of the use of the earlier estimates. Linearize the scaled Ricci equations at the invariant mean and project onto all nonconstant characters. The mean itself need not be Ricci flat. The error on the right contains two factors of derivatives of the flat triple. Equations (1)–(3) of Projection use only invariant jets, compact group projection and the radial equations. They use neither the critical sign nor an arithmetic property, and hold also with $H=0$ on some nonconstant characters. Take slope $\ell=\tau$, add the squared estimates over those characters and discard small factors $O(e^{-s})$ in front of the first derivatives. For the projected remainder the norm on each full cut, after the fixed differentiations and exponential losses in (3) there, is bounded by
$$
 C e^{C_1 s} W(s)^{3/2},\qquad
 W(s)=\|e^{-2s'}\mathcal U(s')\|_{s'\ge s}.
$$
This follows by Taylor interpolation on adjacent smaller radii, using only fixed orders of smoothness. Since $e^{\tau s}W(s)\le\|e^{\tau s'-2s'}\mathcal U\|$ and $e^{C_1s}W^{1/2}$ has arbitrarily small tail in $L^2(ds)$, this error is absorbed with the $\mathcal U$ term. The bounded initial regions, the cutoff errors and the transition from the fixed-$r$ domain cost $C e^{C_0\tau}$. This proves (2). The gain of an angular derivative needed for (2) comes from integrating the angular equation once along the original Gaussian rays before applying the cut elliptic estimate, as in [Critical, Radial §§2–3](../Critical/Radial.md). No condition is imposed on the number of angular derivatives of the solution beyond ordinary smoothness.

If $y=0$ for all large $s$, (2) forces $\mathcal U=0$ on a smaller collar by letting $\tau\to\infty$. Otherwise let
$$
   F_0(\tau)=\log\|e^{\tau s}\eta y\|,\qquad U=e^{-F_0}v,\qquad
   \|U\|=1,\qquad F_0(\tau)/\tau\longrightarrow\infty .
$$
The last limit follows by testing on fixed intervals arbitrarily far out. The normalized initial errors in (2) therefore tend to zero faster than any $e^{-C\tau}$ for fixed $C$.

## 2. Returning the cost to the radial derivative

Use real inner products. From
$$
   [R,\mathcal Q]=\mathcal A'+[Y,\mathcal A]+Y'Y+YY'
$$
we get
$$
 \langle(\mathcal Q-[R,\mathcal Q])U,U\rangle
 \ge c_2(\|\nabla U\|^2+\|H U\|^2)-C_2(\|Z U\|^2+1).              \tag{3}
$$
Indeed $\mathcal A$ is uniformly elliptic on the cut and $\mathcal A'$ is small in form norm. $H,Z$ commute with it. For the ordinary small drift the commutator has order at most two with small coefficients since the principal symbols are scalar. For the part $pH$ of $Y_e$, the commutator is $[p,\mathcal A]H$ with $p=O(e^{-s})$ in smooth norms, so move the ordinary derivative to the other factor. Finally $Y'=H+O(e^{-s})(\nabla,H,1)$ with this notation. Thus
$$
        -\|YU\|^2+2\langle YU,Y'U\rangle
      =\|HU\|^2-\|ZU\|^2+O(e^{-s_0})(\|\nabla U\|^2+\|HU\|^2+1)
$$
for support in $s\ge s_0$. This proves (3) for large $s_0$.

Put $J=\|ZU\|^2$, $E_1=\|DU\|^2+\|\nabla U\|^2+\|HU\|^2$. The exact square is
$$
  \|P_\tau U\|^2=\|LU\|^2+4\tau^2\|RU\|^2-
                                      2\tau\langle[R,\mathcal Q]U,U\rangle.
$$
Add $2\tau\langle LU,U\rangle$ on the right in a lower bound, paying $\tfrac12\|LU\|^2+2\tau^2$. Use (3), (2) and $\|DU\|\le\|RU\|+C(\|\nabla U\|+\|HU\|+1)$, absorbing fixed multiples of $E_1$ for large $\tau$. We obtain
$$
       \|LU\|^2+\tau^2\|RU\|^2+\tau E_1
                                      \le C\tau(J+\tau^2).         \tag{4}
$$
There is no upper bound on $J$ with a small constant from the horizon data. Instead, expanding **both** squares involving $Y$ in the real pairing gives the cancellation
$$
 \langle LU,U\rangle
 =\|DU\|^2+2\langle DU,YU\rangle+
                     \langle\mathcal A U,U\rangle-\tau^2 .         \tag{5}
$$
In particular for every $\epsilon>0$, using ellipticity, $J\le C(\|\nabla U\|^2+1)$ and Young's inequality,
$$
      J\le C_\epsilon(\tau^2+\|DU\|^2)
                         +\epsilon E_1+C\|LU\| .
$$
By (4), $E_1\le C(J+\tau^2)$ and $\|LU\|\le C\sqrt{\tau(J+\tau^2)}$. Choose $\epsilon$ small and absorb by Young's inequality. Equations (4)–(5) now give
$$
         J\le C(\tau^2+\|DU\|^2),\qquad
         \|RU\|^2\le C(\tau+\|DU\|^2/\tau).                       \tag{6}
$$
All pairings are justified by flatness with a fixed exponential weight for each $\tau$.

## 3. The width

Use probability $|U|^2 ds\,d\mu_*$. Write
$$
      m=F_0'=\mathbb E s,\qquad V=F_0''/2=\mathbb E(s-m)^2,\qquad
      G=\tau F_0'-F_0+F_0(0),\qquad G'=2\tau V .
$$
Since $[R,s]=1$ and $R$ is skew, $1\le 2\sqrt V\,\|RU\|$ by pairing with $s-m$. Thus
$$
             1\le C V\left(\tau+\|DU\|^2/\tau\right).             \tag{7}
$$
This is the only wave estimate required below. In particular no derivative of order growing with $\tau$ has fallen on any unknown coefficient.

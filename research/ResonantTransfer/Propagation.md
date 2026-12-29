# Growth, constraints and parallel inputs

Use proper distance $\rho$ and the extreme-mode system (4) of [Construction](Construction.md). This section proves the linear estimates and controls the pure powers of a single incident amplitude. Only a fixed finite set of modes is used.

## 1. Spectral projection

Suppress a mode index and put $p=h_0^{-1}(k,k)$. The leading linear matrix in (4) is
$$
 M(H,V)=(V,\mathcal A H),\qquad
 \mathcal A H=p H+k\otimes k\,\operatorname{tr}H
       -k\otimes H(k^\sharp,\cdot)-H(k^\sharp,\cdot)\otimes k . \tag{1}
$$
Indeed this is twice the linearized intrinsic Ricci symbol in (1) of Construction. The index raising and trace use $h_0$. For $p>0$ work with $e=k/\sqrt p$, a unit spacelike covector. Use $H_\perp$ for the block on the orthogonal complement, extended by zero in the $e^\sharp$ direction, and $H_\parallel=H(e^\sharp,e^\sharp)$. Then
$$
 \mathcal A=p\Pi,\qquad \Pi H=H_\perp+(\operatorname{tr}H_\perp)e\otimes e .
$$
This includes a trace mode before imposing the constraints. For $q=\sqrt p$ the growing spectral projection is
$$
 P_+(H,V)=(J,qJ),\qquad J=\tfrac12\Pi(H+V/q). \tag{2}
$$
There is a decaying eigenspace and a possible nilpotent block at zero. The identity $\mathcal A^2=p\mathcal A$ follows directly from (1) for any $p$. Thus for all signs the maximum real part of the spectrum of $M$ is at most $\sqrt{p_+}$, including $p=0$. We use no diagonalization at a turning point.

Where $p$ stays positive, the weight $e^{-\lambda\int q}$ gives a homogeneous equation with leading term $\lambda(M-qI)$ and remainder $B+O(\lambda^{-1})$. The leading kernel is the image of $P_+$. Its complement is uniformly strictly stable, meaning the real parts are at most $-c<0$. Use smooth frames for this splitting on the interval. In those frames the two components $u,w$ satisfy, with a possible right side $f$,
$$
 \begin{split}
 \dot u&=B_{11}u+B_{12}w+O(\lambda^{-1})(u,w)+f_1,\\
 \dot w&=\lambda S w+B_{21}u+B_{22}w+O(\lambda^{-1})(u,w)+f_2 ,
 \end{split} \tag{3}
$$
where the coefficients include the frame derivative. The strictly stable evolution with bounded linear perturbations has a kernel bound $C e^{-c\lambda(\rho-r)}$ for $r\le\rho$, allowing a smaller $c$. For example the positive definite solution of $S^*D+DS=-I$ is smooth with bounded derivative, by the invertible finite-dimensional Lyapunov equation and the integral representation $D=\int_0^\infty e^{tS^*} e^{tS}\,dt$. Differentiate $w^*D w$ to obtain the bound.

Consequently the full normalized homogeneous evolution is bounded on the interval, by substitution of the stable integral bound in the first equation and Gronwall's inequality. For bounded initial data the stable part is $O(\lambda^{-1}+e^{-c\lambda(\rho-r)})$, and the growing part differs by $O(\lambda^{-1})$ from transport by $\dot u=B_{11}u$ starting at the initial projection. Indeed the stable error has integral $O(\lambda^{-1})$. The transport is invertible on the growing subbundle. These facts are uniform on any fixed interval separated from the turning set. They also give the corresponding integral estimates with sources.

## 2. Transport of the physical data

Let $(H,qH)$ be a growing section, with $\Pi H=H$. The order-one term in the pair equation has second component
$$
 C_1(V)=-\tfrac12\operatorname{tr}(h_0^{-1}\dot h_0)V
        -\tfrac12(\operatorname{tr}V)\dot h_0
        +Vh_0^{-1}\dot h_0+\dot h_0 h_0^{-1}V .
$$
It comes from terms involving one background derivative in (1) of Construction. There are no slice derivatives of the background. The growing transport in (3) says that
$P_+((H,qH)^{\displaystyle\cdot}-(0,C_1(qH)))=0$, or
$$
 2q\Pi\dot H+\dot q H=q\Pi C_1(H). \tag{4}
$$
For transverse trace-free data this reduces to
$$
 \nabla^\perp_\rho H=
    -\left(\frac{\dot q}{2q}+\frac14\operatorname{tr}(h_0^{-1}\dot h_0)\right)H , \tag{5}
$$
using the metric connection projected onto the orthogonal block. In components $\nabla^\perp_\rho H$ is the block of
$\dot H-(\dot h_0 h_0^{-1}H+Hh_0^{-1}\dot h_0)/2$.
The connection preserves the screen metric. Thus (5) preserves trace freeness and gives a solution of (4) by reinstating the block and the projected trace. Uniqueness gives the asserted restriction and isomorphism of transport. The linear inputs normalized by their phases satisfy (5) up to $O(\lambda^{-1})$ in the pair norm, on every interval from the left where their $p$ stays positive.

## 3. Frozen parallel waves

For later use, freeze $h_0$ at a point and use orthogonal coordinates with $e=dy$ on the slice and other coordinates $\eta^A$. Consider arbitrary waves in the transverse block, depending only on the common complex null coordinate $u=\rho+\mathrm i y$. Their formal frozen metric has the form
$$
 d\rho^2+dy^2+G_{AB}(u)d\eta^A d\eta^B .
$$
The Ricci tensor has only the component $Q\,du^2$ where
$$
 Q=-\tfrac12\operatorname{tr}(G^{-1}G'')
                 +\tfrac14\operatorname{tr}(G^{-1}G'G^{-1}G'). \tag{6}
$$
Here primes mean differentiation in $u$. This identity is algebraic in derivatives. The nonzero mixed Christoffel arrays are $\Gamma^A_{aB}=u_a(G^{-1}G')^A{}_B/2$ and $\Gamma^a_{AB}=-u^a G'_{AB}/2$ for base indices $a=\rho,y$. The transverse contractions in Ricci vanish because $du$ is null, giving (6).

Two consequences are important. First, the leading quadratic source from collinear transverse waves in the same positive direction has zero growing projection by (2), since its tangential component is purely longitudinal. Second, this remains true at any order as long as the preceding waves have the stated transverse form. The trace of $G$ in an expansion need not vanish at higher orders.

## 4. Pure harmonics stay bounded after removing the exponential

Consider multiples $n k_i$ of one input. On a fixed interval from $-l$ where $p_i$ stays positive, normalize the pair for this pure label by $e^{-n\lambda\theta_i}$. We claim the resulting pair $(H,V)$ is uniformly bounded and, with $q=n q_i$,
$$
 H=H_\perp+O(E),\qquad V=q H+O(E),\qquad
 e^{-n\lambda\theta_i}\lambda^{-2}\ddot h_{n k_i}=q^2 H+O(E),
 \qquad E=\lambda^{-1}+e^{-c\lambda(\rho+l)}. \tag{7}
$$
Here $h_{n k_i}$ denotes the coefficient at the corresponding pure label. Constants and $c>0$ may change with the finite order. Also $\dot H,\dot V=O(1+\lambda e^{-c\lambda(\rho+l)})$. For the inputs these assertions follow from §§1–2 and the incident data.

For the induction, at a fixed $\rho$ form the transverse series with lower coefficient blocks $H_{j,\perp}$ and factors $\exp(j q_i u)$, $j<n$, with the index carried by an auxiliary formal variable. Write $Q_n$ for the coefficient of degree $n$ in (6) at $u=0$, omitting the degree-$n$ input. It is bounded with derivative $O(1+\lambda e^{-c\lambda(\rho+l)})$ by induction and smooth dependence of the splitting. All the exponential weights for the pure labels multiply exactly. Equations (6) and (7) for the lower orders now give the source for the normalized pair:
$$
 \lambda f+O(1+\lambda e^{-c\lambda(\rho+l)}),\qquad
 f=(0,-2 Q_n\, e\otimes e).
$$
The factor $-2$ is from $2R_{yy}=-2Q_n$ for these frozen nonlinear terms. All differentiated-background terms cost at most order one in the pair equation. The corresponding lower-order nonlinear terms of $R_{\rho\rho}$ divided by $\lambda^2$ and normalized by the phase are $Q_n+O(E)$. For this last assertion (7) supplies the lower second derivatives.

Since $P_+ f=0$, set $A=-(M-qI)_{\mathrm{stable}}^{-1} f$ in the stable complement. This is bounded with the same derivative bound as $Q_n$. Subtract $A$ from the pair. The new source is $O(1+\lambda e^{-c\lambda(\rho+l)})$ in both components. Its integral is bounded, so §1 and the incident bound give boundedness of the pair. Its stable component is $A+O(E)$ by the stable convolution estimate, reducing $c$ if needed. Thus
$$
 (M-qI)(H,V)+ f=O(E).
$$
This gives the derivative bound in (7), $V=qH+O(E)$, the corresponding second derivative estimate by the pair equation, and
$$
 q^2(H-\Pi H)=-2Q_n e\otimes e+O(E).
$$
In particular mixed components are $O(E)$ and
$q^2(H_\parallel-\operatorname{tr}H_\perp)=-2Q_n+O(E)$.
On the other hand the normal Ricci equation gives
$$
 -\tfrac12 q^2(H_\parallel+\operatorname{tr}H_\perp)+Q_n=O(E).
$$
Adding the two relations in the appropriate normalization yields $H_\parallel=O(E)$. This proves (7). Merely discarding the trace and longitudinal modes of the evolving metric without this constraint argument could change the size of the higher interactions.

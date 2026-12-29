# Homogeneous data and a mode-dependent Lorentz frame

We prove smooth vacuum uniqueness under the **first** condition in [Weight (1)](Weight.md) alone when the two prescribed forms on the face are translation invariant. This includes persistent tangent null lines. In particular no strict second derivative is assumed. All Fourier transforms below are in periodic tangential variables. No periodicity of a transformed wavevector will be needed.

## 1. The homogeneous reference

Take $(t,y)\in\mathbb R\times\mathbb T^{d-2}$, $T=\partial_t$ spacelike on the timelike face $r=0$ of a stationary vacuum metric in Gaussian gauge. Suppose $h_0$ and $K_0=h_0'/2$ have constant entries there. Let $A=h_0^{-1}K_0$ and $C=\operatorname{tr} A$. The angular and radial Ricci equations imply
$$
                   \operatorname{tr}(A^2)=C^2 .
$$
Indeed the angular equation in [System §3](System.md#3-comparing-two-metrics) gives the normal derivative of $h^{-1}K$ as $-CA$ at zero since the section is flat, and the $rr$ equation is $-\partial_r\operatorname{tr}(h^{-1}K)-\operatorname{tr}((h^{-1}K)^2)=0$.

Use the homogeneous reference $g_*=dr^2+h(r)$ with
$$
 f(r)=\int_0^r\frac{dx}{1+Cx},\qquad
             h(r)=h_0\exp(2f(r)A).
$$
It is Lorentzian for small $r$, and $h^{-1}h'/2=f'A$. The angular Ricci equation holds because $f''=-C(f')^2$, the $rr$ equation holds by the trace relation, and the mixed equations hold by constancy in the slice variables. Thus this is an exact vacuum metric matching both prescribed forms. It also has the prescribed second inverse-form derivative by the angular equation. Any stationary metric with these data as in the hypotheses has flat difference $b$ from this reference.

Write $Q_r=h(r)^{-1}$ on the whole cotangent space of the slice, $V=\operatorname{Ann}(T)$ and $q_r=Q_r|_V$. Here $Q_r$ denotes a bilinear form, distinct from the transport array of [System](System.md). The covector space splits as $V\oplus\mathbb R e$ where $e$ is a $Q_0$-unit spacelike normal to $V$. The hypothesis is
$$
             q_0'(k)\ge0\qquad(k\in V,\ q_0(k)=0).
$$
The separation argument in [Weight §1](Weight.md#1-linear-opening), applied with a positive perturbation and then passing to a bounded subsequence of multipliers, gives a real $a$ with
$$
 W=Q'_0-aQ_0,\qquad D=W|_V\ge0.
$$
Put $\beta(k)=W(e,k)$, $d(k)=D(k,k)$ and
$$
          L=Q_0^{-1}W,\qquad m(k)=\sqrt{1+|q_0(k)|+d(k)+\beta(k)^2}.
$$
Here $L$ acts on covectors. We use $q(k)$ for the quadratic evaluation $q(k,k)$. The auxiliary Euclidean norm is given by one fixed Lorentz orthonormal basis respecting $V$.

## 2. Normal growth

There are constants $c_0,C_0>0$, independent of $k\in V$, such that on a fixed sufficiently short positive interval
$$
\begin{aligned}
 q'_r(k)-a f'(r)q_r(k)&\ge c_0\big(d(k)+r\beta(k)^2\big),\\
 |q_0(k)|&\le C_0\big(|q_r(k)|+r d(k)+r^2\beta(k)^2\big).
\end{aligned} \tag{1}
$$
Indeed the explicit inverse is $Q_0\exp(f Q_0^{-1}Q'_0)$ as a bilinear matrix. Therefore
$$
   e^{-af}q_r(k)=Q_0(\exp(f L)k,k).
$$
The derivative in $f$ on the right at zero is $d(k)$. Its second derivative is
$$
 Q_0(Lk,Lk)=\beta(k)^2+q_0(q_0^{-1}Dk,q_0^{-1}Dk)
                         =\beta(k)^2+O(d(k)).
$$
In this notation $Dk$ denotes $D(k,\cdot)$ on $V$. The last bound follows from $|Dk|\le C\sqrt{d(k)}$ by positive semidefiniteness. The third derivative at any small $f$ is $Q_0(\exp(fL)L^2 k,Lk)$ and has size at most $C(d(k)+\beta(k)^2)$, since $L$ is fixed and self-adjoint for $Q_0$. Thus the first derivative equals
$$
 d(k)+f\beta(k)^2+O\big(f d(k)+f^2(d(k)+\beta(k)^2)\big).
$$
It is bounded above and below by fixed positive multiples of $d(k)+f\beta(k)^2$ for small $f\ge0$. Use $f'\asymp1$, $f\asymp r$ and integrate to get (1). When $d=\beta=0$, $Lk=0$, so $q_r(k)=e^{af}q_0(k)$ exactly. This includes the nonopening null directions.

## 3. Boost with controlled coefficients

There is a $Q_0$-orthogonal transformation $P=P(k)$ fixing $e$, with
$$
 \|P\|+\|P^{-1}\|\le C(1+|k|),\qquad
 |Pk|\le C m(k),\qquad \|P^{-\mathsf t} W P^{-1}\|\le C. \tag{2}
$$
Here and below constants can depend on the initial forms. The last bound is necessary for the connection and curvature coefficients. A transformation controlling the wavevector alone would not justify estimates for tensors.

Rotate the spatial basis of $V$ and change the time sign if needed to write
$$
 k=uN+vJ,\qquad u\ge |v|,\qquad
 q_0(N)=q_0(J)=0,\quad q_0(N,J)=1 .
$$
The Euclidean lengths of the two null basis vectors can be taken one using the standard sum and difference divided by $\sqrt2$. Thus $2uv=q_0(k)$. Write $m=m(k)$. If $u\le m$ use the identity. Otherwise $|v|\le m^2/(2u)\le m/2$ and take $PN=(m/u)N$, $PJ=(u/m)J$ with $P$ the identity on the remaining orthogonal directions. This gives the first two bounds in (2). For the third use
$$
   \sqrt{D(N,N)}\le\frac{\sqrt{d(k)}+|v|\sqrt{D(J,J)}}{u}\le C m/u,
   \qquad |\beta(N)|\le C m/u .
$$
The first is the triangle inequality for the seminorm of $D$. Its Cauchy–Schwarz inequality controls all cross terms involving $N$ on $V$ after applying $P^{-1}$. The second controls the only remaining cross term, with $e$. All other columns of $P^{-1}$ are bounded. This proves (2).

In this basis the transformed $Q_0$ is unchanged, and the transformed $Q'_0$ has a fixed bound. Hence the transformed $Q_r=P^{-\mathsf t}Q_r P^{-1}$ in matrix notation and its inverse, with any fixed number of $r$ derivatives, have uniform bounds from the explicit exponential. The value $Q_r(k,k)$ in the original basis is the transformed form at $Pk$. Each transformation is constant in $r$. It is used only on one coefficient ODE and need not preserve the angular lattice.

## 4. Uniform estimate at one Fourier label

For $k$ an angular frequency extended by $k(T)=0$, consider $P_k=\partial_r^2-q_r(k)$. Use the norm with weight $r^{-\tau}$ and measure $dr$. For smooth $w$ flat at zero and vanishing near the right endpoint,
$$
  \tau\|w'\|_\tau^2+
  (\tau^3+\tau m(k)^2)\|w\|_\tau^2
                  \le C\|P_k w\|_\tau^2 . \tag{3}
$$
In fact put $v=r^{-\tau}w$ and $\ell=\tau/r$. Use [Weight (5)](Weight.md) with $q_r'(k)$ in the angular term and $a f'$ in the second multiplier. The same computation now gives control by $\|P_k w\|_\tau^2$ of
$$
 \|(\partial_r^2+\ell^2-q_r(k))v\|^2+
 \int \left\{\tau r^{-2}|v'|^2+
      \left(\tau^3 r^{-4}+\tau d(k)/r+\tau\beta(k)^2\right)|v|^2\right\}
$$
using (1). To obtain the remaining $\tau |q_0(k)|$ bound, use
$e^{-af}q_r(k)=q_0(k)+O(r d(k)+r^2\beta(k)^2)$ from §2. Pair the displayed second-order operator on $v$ with $v$ and integrate by parts. The integral of $e^{af}|v|^2$ is comparable to $\|v\|^2$. Thus $\tau|q_0(k)|\|v\|^2$ costs at most a constant times the already controlled terms, using $\tau\|v\|\|(\partial_r^2+\ell^2-q_r(k))v\|$ for the pairing. Restoring the weight in $w'$ gives (3).

## 5. Closing the vacuum equations

Use [System (1)](System.md) with vacuum reference $g_*$ and flat difference $b$. Denote by $J_b$ the linearized Ricci tensor on $b$, quadratic in the difference because both metrics are vacuum. Write $\mathcal Q$ for the transport array and $\mathcal W$ for the curvature variation. Apply the Fourier transform in $y$ and change the basis at $k$ by (2), on all slots as specified in System. Mark the resulting components with a tilde, including the transformed Fourier label $\widetilde k=Pk$. In this frame the scalar wave operator at $k$ is $P_k$ plus a bounded first normal derivative. All coefficients in System are uniformly bounded by (2), and every tangential derivative of an unknown costs at most $C m(k)$ in this frame. Therefore
$$
\begin{aligned}
 |\widetilde b| &\le C|\widetilde{\mathcal Q}|,\\
 |\widetilde{\mathcal Q}'|+|P_k\widetilde{\mathcal W}| &\le C\left(
 |\widetilde{\mathcal Q}|+|\widetilde{\mathcal W}'|+m(k)|\widetilde{\mathcal W}|
 +\sum_{j\le2} m(k)^{2-j}|\partial_r^j\widetilde J_b|
 \right) .
\end{aligned} \tag{4}
$$
Use (3) and the transport bound (6) of Weight with the same fixed radial cutoff $\chi$ for both arrays. It is one up to $r_1$ and vanishes near $R$. Absorb the first three terms in (4) for large $\tau$ with a threshold independent of $k$. On returning to the original basis all changes of tensor slots cost only a fixed polynomial in $1+|k|$. So does $m(k)$ itself. Thus for some fixed integer $B$,
$$
 \|\chi\widehat b_k\|_\tau\le C(1+|k|)^B
 \left(\sum_{j\le2}\|\partial_r^j\widehat{J_b}_k\|_\tau
             +r_1^{-\tau} c_k\right),
$$
where $c_k$ decreases faster than any fixed inverse power by smoothness on the cutoff annulus. For this use the first equation in (4) on the same cut-off arrays. No differentiation of a frequency-dependent basis is used.

Square and sum, using the ordinary Fourier series in the original angles. The loss is only a finite number of angular derivatives on the error. By [Products (1)](Products.md) and the bound for the tail of $b$,
$$
         \|b\|_\tau\le C_N\tau^{-N}\|b\|_\tau+C r_1^{-\tau}.
$$
Absorption and the limit give $b=0$ on $0<r<r_1$. In particular the full metric is homogeneous in the original tangential coordinates on this collar. This argument handles real stationary metrics and does not impose a support restriction on signs of frequencies.

For a comparison through $r<0$ one must reverse the sign of the first derivative hypothesis. The case $q_0'=a q_0$ on $V$ meets both inequalities. If the metric agrees with the homogeneous one on an open negative side, the result on the positive side gives extension of all the translation symmetries across the face.

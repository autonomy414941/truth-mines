# Angular symmetry with inhomogeneous data

Here the prescribed data on the whole face may vary in transverse directions. In particular **no vacuum reference on the unknown side is required**. We obtain the symmetry by projecting the given metric and comparing it to the projection, which need not a priori satisfy the field equations.

## 1. Data and conclusion

Use stationary Gaussian coordinates $(r,t,z,y)$ with $T=\partial_t$, $z\in\mathbb T^m$, $m\ge2$, and $y\in Y$ closed. Write $d\widehat t=dt+\sum_i c_i dz^i$ with constant $c_i$. This notation specifies a global one-form, not necessarily the differential of a single-valued real function. Fix a constant Lorentz form $\eta$ on the $z$ variables. Call a slice tensor of the following form invariant:
$$
                  h=A\,\eta_{ij}dz^i dz^j+
                       H_{ab}\,\vartheta^a\vartheta^b,\qquad
                   \vartheta=(d\widehat t,dy), \tag{1}
$$
where $A,H$ depend only on $r,y$. For a metric require $A>0$, $H>0$. This is translation invariance in $z$ together with invariance under constant local Lorentz transformations on $dz$ fixing $\vartheta$. The transformations themselves need not descend to the torus.

Let $g=dr^2+h_r$ be a smooth stationary vacuum metric. Assume **only at $r=0$** that $h_0$ is a metric of form (1) and $h'_0$ has that tensor form. Define
$$
            B=A H^{-1}|_{T^*Y}.
$$
Use the data and their prescribed first derivatives to assume $B'_0>0$ as a form (vacuous for zero-dimensional $Y$). Then $h_r$ has form (1) on a positive collar. Thus the full angular translation torus acts by isometries there. These hypotheses allow null convexity to be non-strict on the entire face. Indeed, on covectors with no $T$ or $Y$ component and $\eta^{-1}(k)=0$, both $q_0$ and $q'_0$ vanish.

## 2. Why the projection gives quadratic errors

Let $\Pi$ on stationary symmetric two-tensors average the angular coefficients in $z$ in the coframe $(dr,d\widehat t,dz,dy)$, then keep the block without $dz$, replace the angular block by its $\eta$ trace times $\eta/m$, and kill mixed angular entries. This projection keeps $dr^2$ and Gaussian gauge. Put
$$
             \bar g=\Pi g,\qquad b=g-\bar g .
$$
Shrink the collar so $\bar g$ has the stated signature and positivity and $B'$ remains uniformly positive. By the radial recursion of [System §3](System.md#3-comparing-two-metrics), every normal derivative at zero is invariant. For this use naturality under translations and the indicated local Lorentz transformations, which are defined in charts of the universal cover, including the compensating constant linear change of $t$ that fixes $d\widehat t$. Hence $b$ is flat.

We have $\Pi\operatorname{Ric}(\bar g)=\operatorname{Ric}(\bar g)$ and
$$
                       \Pi D\operatorname{Ric}_{\bar g}[b]=0 . \tag{2}
$$
Indeed, by translation invariance of the reference, the angular average of the linearization uses only the angular average of $b$. On these averaged tensors the linearization uses only $r,y$ derivatives and intertwines the full Lorentz group of the angular slots. An invariant scalar functional of a covector on this block is zero by reflection, and an invariant linear functional on its symmetric two-tensors is a multiple of the $\eta$ trace. To see the latter, pair with a contravariant tensor. Independent sign changes in an orthonormal basis kill off-diagonal entries, spatial rotations equate spatial entries, and one boost equates the time entry to their negative. Apply these observations to each invariant output entry. The averaged input has only mixed angular and trace-free angular components, including after $r,y$ derivatives. This proves (2) without averaging over a noncompact group.

Write $0=\operatorname{Ric}(g)=\operatorname{Ric}(\bar g)+J_b+\mathcal N$ with $J_b=D\operatorname{Ric}_{\bar g}[b]$. It follows that $\operatorname{Ric}(\bar g)=-\Pi\mathcal N$ and $J_b=-(1-\Pi)\mathcal N$. The remainder has at least two factors of derivatives of $b$, including order zero, with fixed smooth coefficients, by pointwise Taylor expansion between the two close metrics. The bounds of [Products](Products.md) thus apply to the reference Ricci tensor, the linearized Ricci tensor and all their fixed derivatives, relative to $\|b\|_\tau$. They apply also to the extra non-vacuum terms of [System §1](System.md#1-linearization).

## 3. Partial Fourier estimate

For an angular label $k$ let $\lambda=\eta^{-1}(k,k)$. Use $A,H,B$ of the projected metric. On $T$-invariant scalar components, the operator $A\Box_{\bar g}$ on this label has the form
$$
     P_k=\partial_r(A\partial_r)+\operatorname{div}_y(B d_y)-\lambda
$$
up to uniformly bounded terms of order at most one in $r,y$. Use a fixed density on $Y$. There are no angular first derivatives since there are no inverse mixed $z,y$ or $z,r$ entries and the coefficients are independent of $z$. For functions flat at zero and vanishing near the other end,
$$
 \tau\|D_{r,y} w\|_\tau^2+(\tau^3+\tau|\lambda|)\|w\|_\tau^2
                       \le C\|P_k w\|_\tau^2 . \tag{3}
$$
Here the norm integrates in $r,y$. To prove (3) set $v=r^{-\tau}w$, $\ell=\tau/r$, $p=A\ell$. The conjugated symmetric and skew parts are $L=P_k+A\ell^2$ and $C_1=2p\partial_r+p'$. Expanding $2\langle Lv,C_1v\rangle$ and integrating by parts gives the integral of
$$
\begin{aligned}
 &(2A'p-4Ap')|v'|^2+2p B'(d_y v,d_y\overline v)
           -4\operatorname{Re} B(d_y v,d_y p)\overline{v'}\\
 &\qquad +\big\{(Ap'')'+\operatorname{div}_y(B d_y p')-2p(A\ell^2)'\big\}|v|^2 .
\end{aligned}
$$
The real part in the mixed term applies to the entire product. The radial coefficient is $4A^2\tau/r^2+O(\tau/r)$ and the last is $4A^2\tau^3/r^4+O(\tau^3/r^3+\tau/r^4)$. The angular coefficient controls $\tau |d_y v|^2/r$ and the cross term costs $C\tau|v'||d_y v|/r$. These give the three positive bounds for large $\tau$ and small $R$, retaining $\|Lv\|^2$. Pairing $Lv$ with $v$ then controls $\tau|\lambda|\|v\|^2$ as in [Boost §4](Boost.md#4-uniform-estimate-at-one-fourier-label). This proves (3), including the indicated lower-order freedom by absorption.

## 4. Tensor and nonlinear conclusion

Apply [System](System.md) using $\bar g$ as reference. All linear coefficients there depend only on $r,y$ in the product section frame. A constant angular Lorentz transformation chosen separately for each $k$ takes it to norm at most $C\sqrt{1+|\lambda|}$ with polynomial cost in $|k|$. Use the construction of [Boost §3](Boost.md#3-boost-with-controlled-coefficients) with $D=0$ and $\beta=0$ on the angular space. Now all transformed metric coefficients are exactly unchanged by (1). The frame changes are constant on the $r,y$ charts, so derivatives in those variables cost nothing extra.

For each label apply (3) to the curvature array and (6) of [Weight](Weight.md) to the transport array. In the transformed basis the right sides of [System (1)](System.md) involve at most first $r,y$ derivatives of the curvature, or a factor $C\sqrt{1+|\lambda|}$ times the curvature, plus the undifferentiated transport array and the errors from §2. The common large $\tau$ absorbs these linear terms. Cut off in $r$ as before and use partitions in $y$ as in System §2. The frame changes on the angular block commute with the transverse chart changes in the indicated coframe. Undoing the boost and summing costs finitely many angular derivatives on the errors, as in [Boost §5](Boost.md#5-closing-the-vacuum-equations). By §2 all such error norms are $O(\tau^{-N})\|b\|_\tau$ for every $N$. The Gram equation then gives $\|b\|_\tau\le C_N\tau^{-N}\|b\|_\tau+C r_1^{-\tau}$. Thus $b=0$ on the smaller collar as required.

For $r<0$ the same proof would require the opposite sign of $B'_0$. The argument uses the existence of a smooth vacuum metric on the side under study. It is not an existence theorem for arbitrary smooth timelike Cauchy data.

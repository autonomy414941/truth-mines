# Affine cuts and the normalized leading metric

This part records the geometric inputs, to specify exactly which horizon data the continuation argument uses. The affine cut step follows the [PC-3475 manuscript, §§1–5](https://github.com/bochencs/pc3475-degenerate-horizon-rotational-rigidity/blob/e28ff75d722f29d27e3a65f8922fe58a72f7214a/PROOF.md). See also [Chruściel, Theorem 1.3 and Proposition 3.1](https://arxiv.org/abs/2612.43415) for the smooth infinite jets and the affine cut. The transverse induction is the smooth jet step of [Hollands–Ishibashi, §2](https://arxiv.org/abs/0809.2659). The normalization follows [Dunajski–Lucietti, Theorem 1.1, Lemma 2.2 and Proposition 2.8](https://arxiv.org/abs/2306.17512). No claim of priority for these inputs is intended.

## The cut

Take a smooth nonexpanding null hypersurface with stationary cuts as in [the local theorem](README.md). The stationary field $T$ advances the cut coordinate $u$ with speed one. Write $n$ for the generator with $nu=1$ and $S=T-n$ for the tangential field on the cuts. Vacuum Raychaudhuri gives zero shear, so the section metric $\gamma$ is preserved by $n$ and hence by $S$. The stationary flow preserves the normalization of $n$, so $[T,n]=0$. In coordinates transported by $n$, $T=\partial_u+S$ with $S$ independent of $u$. The global cut parameter along generators is valid by the stationary product on the horizon and completeness of a smooth field on the compact section.

Launch affinely parametrized transverse null geodesics normal to the cuts with $g(n,\partial_r)=1$. Since $T$ preserves this construction,
$$
 g=2\,du\,dr-2r\alpha\,du^2-4r\omega_i\,du\,dx^i+\gamma_{ij}\,dx^i dx^j,\qquad
 \partial_u=-\mathcal L_S
$$
on the coefficient fields. In the rest of this section evaluate tensors at $r=0$, set $B=\tfrac12\partial_r\gamma$ there, and write $D$ for the connection of the section. The surface gravity for $n$ is $\alpha$. The $ui$ and $ij$ vacuum components are
$$
 d\alpha=-\mathcal L_S\omega,\qquad
 \mathcal L_S B-\alpha B=D_{(i}\omega_{j)}+\omega_i\omega_j-\tfrac12\operatorname{Ric}^\gamma_{ij}.
$$
These formulas use normalized symmetrization. For instance $\Gamma^u_{ij}=-B_{ij}$, $\Gamma^u_{ui}=\omega_i$, $\Gamma^u_{uu}=\alpha$, $\Gamma^r_{ri}=-\omega_i$, $\Gamma^r_{ru}=-\alpha$, $\Gamma^k_{ur}=-\omega^k$ and $\Gamma^k_{ri}=B_i{}^k$ there. The transverse derivatives of $\Gamma^r_{ui}$ and $\Gamma^r_{ij}$ there are $-D_i\alpha+2\alpha\omega_i$ and $-2D_{(i}\omega_{j)}-2\alpha B_{ij}$ respectively.

Let $\Pi$ be normalized averaging over the compact torus closure of the $S$-flow. Solve $\Delta f=-\operatorname{div}\omega$ on the section. Then $Sf-\alpha$ is harmonic, hence zero by zero mean and connectedness. Put
$$
 p=e^{-f}/\Pi(e^{-f}),\qquad W=\omega-d\log p .
$$
We have $Sp=-\alpha p$, $\Pi p=1$ and $\mathcal L_S W=0$. The second horizon equation gives
$$
 \mathcal L_S(pB)=D^2p+W\otimes dp+dp\otimes W+p\,C,\qquad
 C_{ij}=D_{(i}W_{j)}+W_iW_j-\tfrac12\operatorname{Ric}^\gamma_{ij}.
$$
Average to obtain $C=0$. Taking the trace then gives $S(p\operatorname{tr} B)=L p$ with $L=\Delta+2W^\sharp$. This drift Laplacian commutes with $S$. It is Fredholm of index zero between Hölder spaces two derivatives apart, by compact perturbation of the Laplacian. The maximum principle gives kernel the constants and excludes nonzero constants from the range. Therefore one can solve $Lv=p\operatorname{tr}B+c_0$ for some constant $c_0$, with smooth $v$ by elliptic regularity. Applying $S$ and averaging shows $Sv=p-1$.

Extend $p,v$ by $T$-invariance on the horizon. Use the new coordinate $\tilde u=u-v$ and generator $\tilde n=p^{-1}n$. Indeed $n\tilde u=1+Sv=p>0$ and $np=\alpha p$ there. The bounded change of cut parameter preserves the global slicing, and $\nabla_{\tilde n}\tilde n=0$. The new section is again spacelike, as it is transverse to the radical in the null hypersurface. Repeat the Gaussian null construction and drop tildes. The rotation still acts nontrivially on the space of generators.

## Why the variation is flat

Here $\alpha|_0=0$. The first horizon equation gives $\partial_u\omega|_0=0$. The second equation gives $\mathcal L_S^2 B=0$, so $\mathcal L_S B=0$ by boundedness of pullback by the compact isometry group. Hence $v_{ab}=\partial_u g_{ab}$ is $O(r^2)$ and $v_{ra}=0$ identically. For the induction write $v=r^m V+O(r^{m+1})$, $m\ge2$. In the variation $E^a{}_{bc}=\partial_u\Gamma^a{}_{bc}$ the leading term is given by the usual Christoffel formula with a derivative of $v$. Variations of the inverse metric times first derivatives of the metric are $O(r^m)$.

In the $rb$ equation for $b=u,i$ the only possible order $m-2$ term is $\partial_r E^r{}_{rb}$ with coefficient $m(m-1)V_{ub}/2$. Thus $V_{ub}=0$. In the $ij$ equation the order $m-1$ contribution is $-m\partial_u V_{ij}$, half each from $\partial_u E^u{}_{ij}$ and $\partial_r E^r{}_{ij}$. Indeed $E^r{}_{ij}=-r^m\partial_u V_{ij}/2+O(r^{m+1})$ because $g^{rr}=O(r^2)$, $g^{ri}=O(r)$ and the order $m$ variation of $g^{ra}$ is zero. The only possible order $m-1$ entries of $E$ are $E^u{}_{ij}$ and $E^k{}_{ri}$ and their lower-index interchanges. Their trace terms and products in the tangential Ricci variation vanish at this order by the horizon Christoffel symbols above. Thus $\partial_u V_{ij}=0$. Since $V_{ij}$ is itself $-\mathcal L_S$ of the coefficient of $r^m$ in $\gamma$, bounded pullback again implies $V_{ij}=0$. This proves flatness of $\partial_u g$ to every order. All expansions use smooth divisibility on open sets of the section.

## The intrinsic field and the transverse scale

Write $X_i=-2\omega_i|_0$ and $F=-2\partial_r\alpha|_0$. This $X$ is a one-form on the cut. By the horizon equations and the $ur$ vacuum component,
$$
 \operatorname{Ric}^\gamma_{ij}=\tfrac12 X_iX_j-D_{(i}X_{j)},\qquad
 F=\tfrac12 |X|^2-\tfrac12\operatorname{div}X .
$$
For the second identity one can take the near-horizon limit by $r\mapsto\epsilon r$, $u\mapsto u/\epsilon$, using the stationary pullback relation for uniform bounds and the flat jets for convergence of all derivatives. The limiting metric is
$2\,du\,dr+2rX_i\,du\,dx^i+r^2 F\,du^2+\gamma$.
For this metric at zero $\partial_r\Gamma^r_{ur}=F-|X|^2/2$ and the remaining divergence and product terms contribute $\operatorname{div}X/2$.

Take the positive solution $\Gamma$, unique up to scale, of
$$
 \operatorname{div} K=0,\qquad K^\flat=d\Gamma+\Gamma X .
$$
This exists by the principal eigenfunction result above, and $S\Gamma=0$ by invariance and normalization. We work in the nontrivial case $X$ not a gradient. Then $K$ is a nonzero Killing field of the section, $K\Gamma=0$, $[S,K]=0$, and
$$
 A=\Gamma F-|K|^2/\Gamma
   =\tfrac12\Delta\Gamma-\tfrac1{2\Gamma}|K|^2
   =-c
$$
is a negative constant by the intrinsic symmetry theorem and integration. See also [Kamiński, Theorem 1 and §2.1](https://arxiv.org/abs/2608.30759). The compact orientable case suffices. The local continuation calculation below only needs these identities, irrespective of how they are obtained.

Set $r=\Gamma(x)\rho$. Then the full metric has the form
$$
 g=2\Gamma\,du\,d\rho+\rho^2 f\,du^2
     +2\rho b_i\,du\,dx^i+\gamma_{ij}(\rho,u,x)\,dx^i dx^j,\qquad
 b|_0=K^\flat,\qquad f|_0=|K|^2-c\Gamma .
$$
All coefficient fields are smooth, stationary under $\partial_u+S$ and have Taylor-flat $u$ derivative. The scale $\Gamma$ is independent of $u$ and $\rho$. No global angular coordinate has been chosen.

## Excluding trivial data

The gradient case is standard, see the proof of Dunajski–Lucietti Theorem 1.3. For completeness, write $X=-2\,d\log h$ with $h>0$. The horizon equation gives $\operatorname{Ric}=2h^{-1}D^2h$. Taking its divergence and using contracted Bianchi gives
$$
 d(h\Delta h+|dh|^2)=0 .
$$
Indeed $\operatorname{div}(D^2h)=d\Delta h+\operatorname{Ric}(Dh,\cdot)$. Thus $\Delta(h^2)$ is constant, hence zero by integration, and $h$ is constant. Consequently $X=0$ and $\gamma$ is Ricci-flat, hence flat in section dimension three.

Moreover, the stationary Komar integral of this component vanishes in the gradient case. On the affine cut put $N=\partial_r$, so $g(n,N)=1$. For $V$ tangent to the cut we have $\nabla_V n=\omega(V)n$ by nonexpansion, zero shear and the Christoffel symbols above. Since $[T,n]=0$ and $T=n+S$,
$$
 dT^\flat(n,N)=2g(\nabla_n T,N)=2g(\nabla_T n,N)=2\omega(S).
$$
This is zero when $X=-2\omega=0$. The pullback of $\star dT^\flat$ to the cut is therefore zero. In particular a single horizon homologous to an end with nonzero stationary Komar integral cannot have gradient data, by $d\star dT^\flat=0$ in vacuum. The flux at an end alone would not give the same conclusion separately for each component of a disconnected horizon.

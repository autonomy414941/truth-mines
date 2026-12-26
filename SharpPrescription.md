# A sharp section through every vacuum datum for two prescribed null expansions

**Companion proof to PrescribedExpansions.md.** Openness alone does not imply a section through a specified preimage. Smooth dependence through every preimage would fail even for the Euclidean ball. We prove continuous selection with the sharp loss confined to a finite-dimensional space of moments. The result is local in function space and allows variation of the end charges.

## 1. The statement and the lower bound

Use the data space, fixed connected closed marked surface $S$, compact region $\overline\Omega$ and signs of PrescribedExpansions.md. Write $p_j^\lambda$ for the weighted seminorms of GenericVacuum.md. Take **any** datum $d$, and let $\pi$ be the smooth moment map of PrescribedExpansions.md §5 for this datum. Thus $\pi$ annihilates the range of the linearized marked expansions along all compact smooth seeds after the linear constraint correction and along all spacetime graph variations. It consists of finitely many linearly independent pairings against smooth densities and can have rank zero. Choose smooth columns $U$ with $\pi U=I$, and put $\Pi=I-U\pi$. Use a fixed smooth metric for the $H^m(S)^2$ norms.

**Theorem.** There is an integer $s\ge4$ and on a neighborhood of zero in the smooth functions cut out by $\|y\|_{H^s}<\epsilon$ there is a section $a$ with
$$
        \Theta(a(y))=\Theta(d)+y,\qquad a(0)=d .
$$
Its values at every $y\ne0$ are regular in the sense of that note. It is continuous in the smooth topology and smooth on smooth finite-dimensional families avoiding zero. For every $j\ge0$, on a possibly smaller neighborhood of zero cut out by $\|y\|_{H^{m}}<\epsilon_j$, $m=\max(s,j+2)$,
$$
 p_j^1(a(y)-a(z))\le C_j\left(
       \|\Pi(y-z)\|_{H^{m}}+|\pi(y-z)|^{1/2}\right).                 \tag{1}
$$
In particular the section is Lipschitz with these orders along each affine space of fixed moments. If the moment space is zero it is smooth through zero as well.

Conversely **every** smooth vacuum realization $d'$ close to $d$ in $C^2\times C^1$ on $\overline\Omega$ satisfies, with $y=\Theta(d')-\Theta(d)$,
$$
 \|\Pi y\|_{C^1}+|\pi y|^{1/2}
    \ \le\ C\|d'-d\|_{C^2\times C^1(\overline\Omega)} .              \tag{2}
$$
Thus on any fixed finite-dimensional space of smooth targets, the minimum cost up to constants at the base point is $\|\Pi y\|+|\pi y|^{1/2}$, for every $p_j^\lambda$ with $j\ge2$. Here cost means the infimum over all smooth vacuum realizations and any fixed norm on the finite-dimensional projected space can be used. The half power is necessary in every direction of nonzero moment.

For (2), put $b=d'-d$. The constraint derivative $P$ satisfies $Pb=O(\|b\|^2)$ on the compact region by Taylor's formula and the two exact constraints. For each moment $\mu$ the representation by a smooth interior Killing datum $(N,Z)$ up to the boundary gives
$$
     \langle\mu,Bb\rangle
               =\int_\Omega (N,-2Z)\cdot Pb\,dV_g .
$$
Indeed multiply $b$ by a cutoff equal to one near the whole closed region, then use the annihilation of $B(I-\mathcal R P)$ and the identity (2) of PrescribedExpansions.md, which does not require a sign assumption. The Taylor remainder for the surface map is quadratic in the same norm, proving the moment estimate. The other term follows by local first-derivative dependence of the expansions. For the finite-dimensional cost claim, realizations outside the chosen local ball already cost a fixed positive amount. For the upper bound use (1) with $z=0$ and equivalence of norms in finite dimension.

The obstruction occurs already at flat Euclidean data with $k=0$ and $S$ a round sphere centered at zero. The three densities $(-x_i,x_i)$ of PrescribedExpansions.md §5 are moments. For example changing just $\theta_+$ by $\epsilon x_1$ forces a change of data at least $c|\epsilon|^{1/2}$ even measured only on the compact side. No neighborhood of flat data has a right inverse through that datum with a better Hölder exponent along this line.

## 2. Lifting targets with two different scalings

Use the finite seed and graph family $\mathcal H$ of PrescribedExpansions.md §§5–7 with its complement $x\in\mathcal X$ for the range, and write $d(t)$ for the linear combination there of the additional kernel directions, $t\in\mathbb R^l$. This $d(t)$ is a vector in the parameter space, independent of the notation $d$ for the initial datum. The only quadratic input needed here is that
$$
               Q(t)=\tfrac12\pi D^2\mathcal H[d(t),d(t)]
$$
has a zero $t_*$ where its differential is onto. This is for a **fixed finite frequency** by §6 there. If there is no cokernel use the ordinary implicit theorem in $x$ and omit the remaining finite steps.

Take target space $H^s$, graph space $H^{s+2}$, with $s\ge4$. The family is smooth by Sobolev multiplication and composition with the smooth finite-parameter ambient fields. The fixed splitting, kernel directions and isomorphism onto the projected block are unchanged by elliptic regularity on the closed surface. In particular one can use the same frequency and the same quadratic form. Solve
$$
     \Pi\mathcal H(x+d(t))=u,\qquad u\in\ker\pi
$$
for $x=X(t,u)$, smoothly near zero. Put
$$
      G(t,u)=\pi\mathcal H(X(t,u)+d(t)).
$$
Then $X(0,0)=0$, $D_tX(0,0)=0$, $G(0,0)=0$, $DG(0,0)=0$ and $\tfrac12D^2_{tt}G(0,0)[t,t]=Q(t)$. The map
$$
            (\rho,t,u)\longmapsto \rho^{-2}G(\rho t,\rho u)
$$
extends smoothly to $\rho=0$ by integrating the second derivative with weight $1-\tau$ at $(\tau\rho t,\tau\rho u)$ for $0\le\tau\le1$. At $(0,t_*,0)$ its value is zero and the $t$ derivative is onto. Fix the complementary $t$ coordinates and invert a nonsingular minor to solve
$$
       G(\rho\,T(\rho,u,v),\rho u)=\rho^2 v.                         \tag{3}
$$
The implicit solution $T$ and its first derivatives are uniformly bounded on a small product ball about $(0,0,0)$ by continuity there. The selected minor for the scaled equation remains nonsingular throughout.

For $y\ne0$ put $u_y=\Pi y$, $v_y=\pi y$ and
$$
  \rho_y=A(\|u_y\|_{H^s}^4+|v_y|^2)^{1/4},\qquad
  t_y=\rho_y T(\rho_y,u_y/\rho_y,v_y/\rho_y^2).                     \tag{4}
$$
First take $A$ large depending on the product ball, then restrict $\|y\|_{H^s}$ so that $\rho_y$ is small. Both rescaled arguments are in the ball. Set $t_0=0$. Realize the data by
$$
                 X(t_y,u_y)+d(t_y)
$$
in the original seed and spacetime graph family. The projected equation and (3) give the asserted target. At every nonzero $y$ the unscaled reduced derivative in the selected coordinates is $\rho_y$ times the invertible scaled minor. The projected block is still invertible. Thus the complete differential is onto. The transfer in PrescribedExpansions.md §7, using smooth tangent solutions and the decay of their end variations, gives regularity of the resulting smooth datum.

## 3. Two-target estimates and regularity

For brevity write $r=\rho_y$, $r'=\rho_z$, taking $r\ge r'$. The reverse triangle inequality in the two-dimensional $\ell^4$ norm, applied to $(\|u\|_{H^s},|v|^{1/2})$, gives
$$
    |r-r'|\le A\left(\|u_y-u_z\|_{H^s}+|v_y-v_z|^{1/2}\right).      \tag{5}
$$
If $r'>0$, the arguments of $T$ satisfy
$$
\begin{aligned}
 r'\|u_y/r-u_z/r'\|_{H^s}
    &\le \|u_y-u_z\|_{H^s}+A^{-1}|r-r'|,\\
 r'|v_y/r^2-v_z/(r')^2|
    &\le |v_y-v_z|/r +2 A^{-2}|r-r'| .
\end{aligned}
$$
For the second inequality subtract $v_z/r^2$ and use $|v_z|\le (r'/A)^2$. Since $|v_y-v_z|^{1/2}\le \sqrt2 r/A$, the first term there is bounded by $\sqrt2 A^{-1}|v_y-v_z|^{1/2}$. The uniform first derivative of $T$, (4) and (5) now give
$$
             |t_y-t_z|\le C(\|u_y-u_z\|_{H^s}+|v_y-v_z|^{1/2}).
$$
When $r'=0$ this follows directly from $|t_y|\le C r$. The projected block is solved at $(t_y,u_y)$, **without rescaling its high norms**. Its $H^m\to H^{m+2}$ version is smooth near zero by the same implicit theorem and agrees there by low-order uniqueness. On a small ball its first derivative is bounded, so the last inequality gives (1) for the parameter and graph differences. Passing to the actual data costs up to $j+2$ derivatives of the graphs in the supremum norm, controlled by $H^{m+2}$ on the two-dimensional $S$ since $m\ge j+2$. The graph change is compact and the finite seed family has smooth end variation in weights $1,2$.

For any smooth target in the **one** stated low-order ball, elliptic regularity applied to the projected equation gives a smooth graph. The right side after adjoining the finite complement is smooth and the principal matrix remains invertible. At that solution the projected differential in $x$ is invertible at low order, hence at every higher order by linear elliptic regularity. Local higher-order inverses agree with the low-order solution. Thus there is smooth dependence there on $(t,u)$ in each order. Formula (4) is smooth away from zero because the Hilbert norm to the fourth power is polynomial, and (1) gives continuity at zero in every order. This finishes the proof.

The terms of (1) and (2) have different surface derivative orders. No optimization of that difference is claimed. The sharp statement concerns the amplitude exponent, in particular on arbitrary finite-dimensional target spaces, and the location of its loss in the moment directions. No conclusion about global prescription or the fate of singular geodesics follows from this local inverse.

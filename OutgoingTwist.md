# Generation of outgoing twist by a regular incoming vacuum quadrupole

**Paper argument for independent checking.** We study Question 1 of [Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum Equations*, §1.3, p. 9 of the arXiv version](https://arxiv.org/abs/2205.11715) (SR). We use the homothety of the given self-similar solution, throughout. The question is whether small incoming Fefferman–Graham (FG) solutions always have FG geometry on the other cone. We obtain a negative answer. The key analytic step is an up-to-the-cone estimate for **actual vacuum solutions** with zero limiting shift. Two exact algebraic and estimate inputs are credited to [the archived Truth Mines PR #787](https://github.com/tomato414941/truth-mines/pull/787). That PR, closed unmerged, did not establish the passage to the actual solutions. The new argument for that passage is on paper. The full theorem has not been formally verified.

The question concerns the model problem for self-similar exteriors in four-dimensional vacuum. The conclusion is a statement about the homothety on a null boundary away from its vertex. No assertion about a generic smooth asymptotically flat Cauchy development, global visibility, a singular vertex produced from such data, or a particular Hölder exponent is implicit.

## 1. Data and result

Use SR (4)–(7), with the round unit sphere $(S^2,\sigma)$ parametrized by its position $a=(a_1,a_2,a_3)$. Set
$$
   z=a_3,\quad R=(-a_2,a_1,0),\quad
   H=dz\otimes R^\flat+R^\flat\otimes dz ,
$$
where the flat sign uses $\sigma$. This is a globally smooth symmetric trace-free tensor since $Rz=0$. Use the incoming normalization of [Rodnianski–Shlapentokh-Rothman, *The Asymptotically Self-Similar Regime for the Einstein Vacuum Equations*, (3) and Theorem 1.3](https://arxiv.org/abs/1705.09674) (RSR). The metric in this gauge is
$$
 g=-2\Omega^2(du\otimes dv+dv\otimes du)
       +\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),\qquad
 K=u\partial_u+v\partial_v .                                      \tag{1}
$$
Here and below the last expression in differentials denotes the associated symmetric metric. The data are
$$
 \Omega|_{v=0}=1,\quad b|_{v=0}=0,\quad
 \gamma|_{(-1,0)}=\sigma,\qquad
 (\partial_v\gamma)^{\rm tf}|_{(-1,0)}=6eH .                      \tag{2}
$$
Thus SR Corollary 6.1 uses $\widehat\chi|_{(-1,0)}=3eH$. The real amplitude $e$ can have either sign.

**Theorem 1.** For every sufficiently small $0<|e|$, the self-similar four-dimensional vacuum solution of (2) has $K$ spacelike on a nonempty open part of its outgoing cone $\{u=0,\ v>0\}$. In particular that cone is not FG for $K$. The conclusion is stable under sufficiently small perturbations of both smooth incoming data in a fixed sufficiently high Sobolev norm, with trace-freeness relative to the perturbed metric. The neighborhood may depend on $e$.

The twist detected here means a nonzero limiting tangential shift in the sense of SR. Indeed at $v=1$ in the outgoing gauge (1) with shift in $dv$, $g(K,K)$ limits to $\gamma(b,b)$, with positive definite limiting $\gamma$. The extra term $-4uv\Omega^2$ tends to zero by SR (81) with the variables exchanged. These limits also give the intrinsic cone value by the change to the homothetic gauge in SR Proposition 4.3. A null homothety on the cone would give zero everywhere. Homogeneity transports the sign to all scales. A change of angular chart cannot remove this conclusion. We do not assert that nonzero shift alone implies loss of differentiability of the metric in every chart.

## 2. Published inputs and choice of gauges

Here is exactly the exterior existence theory used. We use RSR Theorem 1.3 in angular dimension two and SR Corollary 6.1 with Theorem 6.3, including SR Definition 4.4. These are results about the actual metric. We make no use of SR Theorem 6.2 on existence from arbitrary twisted seeds, or of an inference of smoothness of a solution from smoothness of a finite formal expansion in Appendix A.

* Small smooth data give the exact FG metric near $v=0$, in the gauge (1) and normalization (2). By SR Corollary 6.1 we can work in a common fixed aperture, with a dilation-invariant spacelike collar at $v/(-u)=\lambda>0$ in its interior. Use a fixed smaller aperture if necessary (the $\delta$ there is bounded below). On this collar the double-null smallness is SR (97). By that corollary and Theorem 6.3 we have regularity (81)–(83) all the way to each cone, with shift in $du$ towards $v=0$ and in $dv$ towards $u=0$.
* All orders used below are finite. First prescribe a large output order, then take sufficiently high input order. The regularity losses in SR Lemmas 4.2–4.3 and Theorem 6.3 allow this. We only need the usual sufficiently-small-data assertion in Corollary 6.1 and its proof via (97). For fixed desired orders and fixed sufficiently small regularity parameter $\delta_1$, take the input sufficiently small to have the bounds with that parameter. In particular no estimate *linear in the Neumann amplitude* is needed. The proof below will use even a fixed small upper bound, chosen before the data.
* To make the compatibility of the charts explicit, use the middle hypersurface $\Sigma_\lambda=\{v=-\lambda u\}$. The two optical functions can be taken the same on the overlap. Indeed the construction of Lemma 4.2 prescribes the values $t_H,-t_H\rho_0$ in homothetic coordinates on the starting hypersurface and propagates by the two null normals to its spherical cuts. In the given middle collar take $t_H=u$, take $\rho=\lambda$ on $\Sigma_\lambda$, and solve $\partial_v\rho=-\Omega^2/u$ with the angles fixed. This is a regular change on the collar. It gives $K\rho=0$, $g_{t_H\rho}=2t_H$, $g_{\rho A}=g_{\rho\rho}=0$. At flat data $\rho=-v/u$. Thus the initialization gives precisely the old optical values. The hypersurface is spacelike (the induced form is $4\lambda\Omega^2du^2$ plus the angular square), so smooth eikonal uniqueness with the indicated null branches gives the old $u,v$ there and nearby. We use the smallness formulation (97) explicitly used in the proof of Corollary 6.1. The flat angular coefficient in these homothetic variables is $t_H^2(1+\rho)^2\sigma$, as is clear also from (84) and (97). The minus sign inside the angular square printed in (95) of the arXiv version would not give the flat background.
* In the past half keep the original angles constant along $\partial_v$. By construction the past chart in Theorem 6.3 agrees there with the FG chart. More explicitly along each optical hypersurface the initialized null generators in the common band have unique continuations. Following them to their intersections recovers the same optical levels and then the transported angles. Both systems are regular on every closed subband down to positive ratio, and the given FG collar covers the entire smaller-ratio half. The other choice of angle transport in Lemma 4.2 starts with the same angular labels on $\Sigma_\lambda$ and gives the future chart. It is constant along the other null normal, $\partial_u+b$ in (1). Its difference from the first angular system in the middle band is small by ordinary smooth transport from the cut. The subsequent extension of the charts to the two full ratio ranges is exactly the one in Theorem 6.3. Only this choice of the characteristic initializations on the common band is needed. In particular we do not assume there is a smooth change to the opposite shift at a *twisted* endpoint.

We spell out the next, local, step. It works at either endpoint with a uniform smallness parameter, without differentiating in the data.

## 3. A boundary regularity lemma for genuine vacuum metrics

**Lemma 2.** Consider the $du$-shift gauge (1) for $u<0$ and $0<v/(-u)\le c$ for fixed $c>0$. Suppose the self-similar vacuum metric satisfies SR (81)–(83) with sufficiently large $N$, small parameter $\delta_1$, and small exponent $0<d<1/10$. If $b|_{v=0}=0$, its coefficients restricted to $u=-1$ extend up to $v=0$ with
$$
 \|\gamma-(1+v)^2\sigma,\ b,\ \log\Omega\|_{C^m([0,c]\times S^2)}
          \le C_{c,m}\delta_1 .                                    \tag{3}
$$
Here $m$ may be prescribed by taking $N$ large. The same assertion holds at the other end in the reversed gauge by $(u',v')=(-v,-u)$, which also reverses the sign of the shift coefficient. All estimates will use just finitely many of the bounds in Definition 4.4. It suffices to have the equations in the open wedge, the weighted bounds below and the indicated coefficient traces.

### Exact equations

Work at $u=-1$ unless specified. Prime means $\partial_v$. Write $D$ for the angular connection of $\gamma$, $\mathrm d$ for angular differential, and use $\gamma$ to move indices. Let
$$
 \begin{aligned}
 &l=\partial_v,\quad n=\partial_u+b,\quad f=\log\Omega,\quad q=e^{2f},\\
 &A=\tfrac12\gamma^{-1}\gamma',\quad
 E=\tfrac12\gamma^{-1}\mathcal L_b\gamma,\quad C=-I+vA+E,\quad
 \theta=\operatorname{tr}A,\quad\Theta=\operatorname{tr}C,\\
 &\eta=\mathrm df-\tfrac1{4q}\gamma(b',\cdot),\qquad
 \bar\eta=2\mathrm df-\eta,\qquad \psi=nf=v f'+b(f).
 \end{aligned}                                                       \tag{4}
$$
These are $\eta,\underline\eta,-2\Omega\underline\omega$ respectively in SR (16)–(17). The endomorphisms $A,C$ are the shapes for $l,n$, so $\gamma A=\Omega\chi$ and $\gamma C=\Omega\underline\chi$. The formula for $C$ follows from $K\gamma=2\gamma$ on angular components. The lapse has degree zero and the shift in (1) degree $-1$, directly by scaling the one-forms in (1), as in SR (7).

Denote the ambient curvature of the angular tangent plane by
$$
   \mathcal K=K_\gamma+\frac{\theta\Theta-\operatorname{tr}(AC)}{2q},   \tag{5}
$$
where $K_\gamma$ is intrinsic Gauss curvature. Let $\mathcal S(\omega)$ denote the endomorphism obtained by raising the first index of $\operatorname{sym}D\omega+\omega\otimes\omega$, with symmetrization by averaging. We have
$$
 \begin{aligned}
   \gamma'&=2\gamma A,\qquad b'=4q(\mathrm df-\eta)^\sharp,\\
   \eta'&=\operatorname{div}A-\mathrm d\theta+\theta\bar\eta,\\
   \psi'&=q\mathcal K+q\bar\eta\cdot\eta+\tfrac12\eta(b').
 \end{aligned} \tag{6}
$$
and
$$
 \begin{aligned}
   \Theta+v\Theta'+b(\Theta)&=2\psi\Theta-\operatorname{tr}C^2,\\
   v\eta'+\mathcal L_b\eta&=2\mathrm d\psi-\operatorname{div}C
                           +\mathrm d\Theta-\Theta\eta .
 \end{aligned} \tag{7}
$$

For $J=q^{-1}A$ the two equations of particular importance are
$$
 \begin{aligned}
    (\operatorname{tr} J)'&=-q\operatorname{tr}(J^2),\\
    v(J^{\rm tf})'&=\big[-vq J^2+\tfrac12 JE-\tfrac32 EJ
            -\mathcal L_b J-2\psi J+2\mathcal S(\eta)\big]^{\rm tf}.
 \end{aligned}                                                       \tag{8}
$$
Trace-free part here is for mixed endomorphisms, hence commutes with ordinary differentiation. In particular the differentiated torsion on the right is $\eta$, which will vanish at the endpoint, even when $\mathrm df$ does not.

Here is a derivation to fix all signs. Use $\mathrm{R}(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. For angular $X$, Koszul gives
$$
 \begin{aligned}
   &\nabla_l l=2 f'l,\quad \nabla_n n=2\psi n,\quad [l,n]=b',\\
   &\nabla_X l=AX+\bar\eta(X)l,\qquad
     \nabla_X n=CX+\eta(X)n,\\
   &\nabla_l n=2q\bar\eta^\sharp,\qquad \nabla_n l=2q\eta^\sharp .
 \end{aligned}
$$
The angular Gauss equation gives (5). In vacuum
$$
 \operatorname{sym}_{X,Y}g(\mathrm{R}(l,X)n,Y)=-q\mathcal K\gamma(X,Y),
 \qquad g(\mathrm{R}(l,n)n,l)=-4q^2\mathcal K .
$$
Indeed contract first $\operatorname{Ric}(X,Y)$ and then $\operatorname{Ric}(l,n)$, using $g(l,n)=-2q$. Directly the second contraction on the left is
$-4q\psi'+4q^2\bar\eta\cdot\eta+2q\eta(b')$. The angular trace in $\operatorname{Ric}(l,X)=\operatorname{Ric}(X,l)$ gives
$(\operatorname{div} A-\mathrm d\theta+\theta\bar\eta)(X)-\bar\eta(AX)$.
The remaining term is $\bar\eta(AX)+\bar\eta'(X)-2\mathrm df'(X)$, for $[l,X]=0$. Thus (6) follows. Exchange $l,n$ with angular fields Lie-transported along $n$ for the one-form equation in (7). Its trace companion is Raychaudhuri for $n$. Here the angular one-form $\eta$ has degree zero, while $\Theta$ has degree $-1$, giving the extra $\Theta$ on the left in (7). Raychaudhuri for $l$ gives the trace in (8).

For clarity the mixed angular curvature contraction above gives
$$
           C'=-\tfrac32 AC+\tfrac12 CA+2q\mathcal S(\bar\eta)
                         -q\mathcal K I .                            \tag{9}
$$
Indeed before symmetrizing in $X,Y$ its angular endomorphism is $C'+AC$ minus $2q$ times the endomorphism for $D\bar\eta+\bar\eta\otimes\bar\eta$ with input $X$ in the derivative. The adjoint of $C'$ is $C'+2AC-2CA$ by differentiating $\gamma C$. On the other hand
$$
 E'=(\operatorname{sym}D(b'{}^\flat))^\sharp
                +2EA+\mathcal L_b A-2AE ,
 \qquad
 (\operatorname{sym}D(b'{}^\flat))^\sharp
              =2q(\mathcal S(\bar\eta)-\mathcal S(\eta)).
$$
The second formula uses $b'{}^\flat=2q(\bar\eta-\eta)$ and $\mathrm dq=q(\bar\eta+\eta)$. Substitute $C=-I+vA+E$ in (9). The unweighted $A$ terms cancel. The scalar terms from differentiating $q$ in $vA'+\mathcal L_b A$ give $2q\psi J$. Dividing by $q$ and taking the trace-free part proves (8).

### Estimates at the regular singular point

Use fixed angular norms in a finite round atlas. Denote the flat values by a subscript $*$, so $\gamma_*=(1+v)^2\sigma$, $A_*=J_*=(1+v)^{-1}I$ and $C_*=-(1+v)^{-1}I$. For small $v>0$ write $O_k(h)$ for a $C^k$ angular bound by $C h$. The constant may depend on $c,k$ and on the chosen orders. We may always restrict the estimates near zero to $v\le1$. In the following let $k$ run up to $N-6$ unless we indicate a loss. The input gives
$$
 \begin{aligned}
 &\gamma-\gamma_*,\ b,\ v^d f=O_k(\delta_1),\qquad
           |\Omega-1|\le C\delta_1 v^{-d},\\
 &\eta,\ \psi=O_k(\delta_1),\qquad
     \eta',\ \psi'=O_k(\delta_1 v^{-d}),\\
 &A-A_*,\ v(A-A_*)'=O_k(\delta_1 v^{-d}).
 \end{aligned} \tag{10}
$$
For the last estimate differentiate $\gamma^{-1}(\Omega\chi)$ and use (83) with zero and one $v$ derivative. The extra term costs at most $C\delta_1(v^{1-d}+\delta_1v^{1-2d})$ after flat subtraction. The angular norms of tensors in (81)–(83) are equivalent to the indicated ones at these orders by the bounds on $\gamma$. No bound on $\Omega^{-1}$ at $v=0$ has been used.

First $b'=O_0(\delta_1v^{-3d})$ and $b'=O_1(\delta_1v^{-4d})$ by (6). Thus $b$ tends to zero in $C^1$ with bound $O_1(\delta_1v^{1-4d})$ because its trace is zero. For higher angular traces needed at this step use interpolation with the uniform high angular bounds. Now $C\to-I$ in angular $C^1$, and $v C'\to0$ uniformly by $C=-I+vA+E$, (10) and the bound on $b'$ through first angular order. The traces of $\psi,\eta$ exist in the indicated angular orders by (10). In (7) the first equation gives $-2=-4\psi(0)-2$, and the second then gives $0=2\eta(0)$. Hence
$$
                   \eta,\ \psi=O_k(\delta_1 v^{1-d}).               \tag{11}
$$
Use $f'=(\psi-b(f))/v$. The preceding $C^0$ estimate for $b'$ and (10) give $f'=O_0(\delta_1v^{-4d})$. Integration from a fixed positive section gives a continuous, uniformly small $f$. To raise angular order suppose $f=O_{k-1}(\delta_1)$ already. Then $q$ is bounded in $C^{k-1}$, with order $k$ derivatives $O_0(\delta_1v^{-d})$ by the original estimates on $f$. This gives $b'=O_k(\delta_1v^{-2d})$ and thus $b=O_k(\delta_1v^{1-2d})$, followed by $f'=O_k(\delta_1v^{-3d})$ using one spare angular derivative of $f$. Integration proves the induction. Consequently, allowing two angular orders of slack,
$$
 q^{\pm1}-1,\ f,\ b'=O_k(\delta_1),\quad
 b,\ E=O_k(\delta_1 v),\qquad J-J_*=O_k(\delta_1v^{-d}).            \tag{12}
$$
All integrations from a fixed section use just (10) away from zero. In applying (10) with a spare derivative one takes it only up to $N-6$, reducing the upper order accordingly.

Use (8), subtracting the flat equation. After division by $v$ in its second line, (11)–(12) give
$$
        (J-J_*)'=O_k(\delta_1 v^{-2d}) \qquad (k\le N-10).
$$
For example the differentiated angular term in $\mathcal S(\eta)/v$ costs $O_k(\delta_1v^{-d})$ and $\psi J/v$ costs at most $O_k(\delta_1v^{-2d})$. This is integrable, so $J$ extends continuously in these angular norms with $J-J_*=O_k(\delta_1)$. The metric has the same trace regularity by its first equation. This proves the base of a much simpler induction for ordinary derivatives.

In detail take $\gamma,b,\eta,\psi,f,J$ continuous with angular derivatives through $k$ and all deviations from flat bounded by $C\delta_1$. Given these estimates through $j$ ordinary transverse derivatives, use (6) first with $A=qJ$ and (4)–(5) to obtain the estimates through $j+1$ for $\gamma,b,\eta,\psi$, losing at most two angular derivatives. All operations in those equations are regular, including $\mathcal K$ which requires two angular derivatives of $\gamma$. For each of $F=b,\eta,\psi$ we may now write
$$
                       F(v)/v=\int_0^1 F'(\tau v)\,d\tau .
$$
The ratio therefore has the estimates through $j$ derivatives. This also controls $E/v$ by angular differentiation and multiplication. Use $f'=\psi/v-(b/v)(f)$ and (8), putting the factor $1/v$ on $E,b,\eta,\psi$ in each term without an explicit $v$. They give order $j+1$ for $f,J$ with at most two further angular orders lost. This proves the induction, for example with $N\ge 5m+20$ for the estimates used here. The derivatives of the traces are ordinary one-sided derivatives by integration. Homogeneity reinstates mixed $u,v$ derivatives on every fixed compact annulus. This proves Lemma 2.

## 4. One global chart if the outgoing shift vanishes

Suppose, contrary to the asserted conclusion, that the shift trace at the outgoing cone is identically zero. Lemma 2 then applies at both ends. We first put the incoming half of the solution into the gauge with shift in $dv$. Introduce homogeneous angular labels $\vartheta$ constant along $\partial_u+b$, equal to the old labels at $v=0$. This is an equation for sphere diffeomorphisms on the ratio interval. On $u=-1$ it is
$$
       \partial_v\vartheta+(b/v)(\vartheta)=0,\qquad
                         \vartheta(0,a)=a.                           \tag{13}
$$
The coefficient is regular by Lemma 2. Moreover $\eta(0)=0$ and $f(0)=0$ by (11) and RSR (3), so $b'(0)=0$ by (6). In particular $\partial_v\vartheta(0)=0$. Ordinary transport on a compact sphere over a fixed interval gives a diffeomorphism small in $C^{m-1}$ relative to the identity, also for the inverse. One may use the flow and its inverse rather than angle functions through a pole. This transformation leaves the lapse unchanged, takes $(\partial_u+b)$ to the new $\partial_u$, and puts the shift entirely in $dv$. The trace and first transverse derivative of the angular metric are unchanged at $v=0$ since the relabeling and its first jet there agree with the identity.

The new angles and those of the future chart are both constant along the same incoming generators. Relabel the future chart by the small angular diffeomorphism relating them on $\Sigma_\lambda$, extended independently of both optical functions. This works because the relabeling is independent of scale on that hypersurface by homogeneity. Transport uniqueness makes the charts agree throughout a band. Hence the chart covers the full wedge, retaining both the normalization at the entrance and the bounds at the exit.

Identify it with Cartesian coordinates by
$$
 t=u+v,\qquad x=(v-u)a,\qquad r=|x|=v-u,\qquad
 \mathcal W=\{r>0,\ -r\le t\le r\},\quad
 \mathcal W_1=\mathcal W\cap\{r=1\}.
$$
Now $a$ refers to the transported angular label. Write $m_0=-dt^2+|dx|^2$ for the Minkowski metric. Since $K=t\partial_t+x\cdot\partial_x$, the Cartesian coefficients are homogeneous of degree zero. By the preceding estimates for arbitrarily prescribed finite $k$ we have
$$
                       \|g-m_0\|_{C^k(\mathcal W_1)}\le C_k\delta_1 . \tag{14}
$$
The norm throughout is the maximum of absolute values of the ambient Cartesian component partial derivatives through the indicated order, evaluated on the unit slice. To see (14), use (3) on the two halves of $1/2\le r\le2$, where respectively $-u$ and $v$ are bounded below on their own halves. Restore those variables by scaling, differentiate the finite-order angular changes and the metric pullbacks, and use a finite atlas. Choosing $m\ge k+4$ leaves spare derivatives. Near both boundaries ordinary extensions in the transverse variable exist at each such order. E.g. extend a function on $s\ge0$ to negative $s$ by a linear combination of values at $-js$ for $1\le j\le k+1$, with coefficients reproducing powers of degrees zero through $k$. This justifies the use of ordinary jets on the closed wedge. The identities $\operatorname{Ric}=0$ and $\mathcal L_Kg=2g$ hold there by continuity.

One can check directly that (2) is nonflat even locally. In the original gauge at $u=-1,v=0$ we have $q=1$, $\eta=\bar\eta=0$, $b=b'=0$, $C=-I$, $C'=A$. Equation (9) gives $\mathcal K=0$ and then (5) gives $\theta=2$. Thus $\gamma A=\sigma+3eH$. The angular Codazzi equation for $l$ has zero torsion here. In flat space it would give $\operatorname{div}(\gamma A)=\mathrm d\theta=0$. But $\operatorname{div}H=-4zR^\flat$: use $D^2z=-z\sigma$, vanishing divergence of the rotation, and $D_{\operatorname{grad} z}R=-zR$. This is nonzero on an open set. This calculation uses only the incoming part of the argument, independently of the contradiction hypothesis at the other end.

## 5. Exact input from the archived calculation

For reproducibility use the immutable [source tree at 413afa7b1c00d5370b3dd0f4befcf77daa537d10](https://github.com/tomato414941/truth-mines/tree/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist) of PR #787. Only the following two statements of Question1Disproof.lean are used. We give the mathematical translation and check it against (1)–(2). In particular we do not use the former interpretation of any of its witness theorems.

Let $L_-=(1,-a)$, $L_+=(1,a)$ and $P_i=(0,e_i-a_i a)$ where $e_i$ is a Cartesian spatial basis vector. Write
$$
 \begin{aligned}
  R_x&=(0,-x_2,x_1,0),\\
  w&=\frac{3x_3}{2r^5}
         \big[t(t^2+r^2)\,dt-(3t^2-r^2)\,x\cdot dx\big],\\
  \Phi&=\frac{(t+r)(5r^2-2tr-t^2)x_3}{2r^4},\\
  h&=w\otimes R_x^\flat+R_x^\flat\otimes w+
                      \mathcal L_{\Phi R_x}m_0 .
 \end{aligned}                                                      \tag{15}
$$
Here $R_x^\flat=m_0(R_x,\cdot)$. The symbols used in the archive are fgWaveFactor1, azimuthalKillingVec, fgVShiftCartesianAngle and fgVDNLinearWave. For a tensor $G$ set $D^+ G$ equal to the derivative of its **Cartesian components** in direction $L_+$.

The hypotheses for the two input statements are as follows.

1. $g$ is $C^7$ on $\mathcal W$ with symmetric components, negative determinant, $g_{00}<0$, positive spatial block, $\mathcal L_Kg=2g$ and $\operatorname{Ric}(g)=0$. Moreover $g(L_-,L_-)=g(L_-,P_i)=0$, $g^{-1}(du,du)=0$ and $g(L_-,L_+)<0$ everywhere. This translates IsVShiftDoubleNullVacuumMetric using SpacetimeRicci.lean and DoubleNullGaugeAndData.lean.
2. At $t=-r$, $g(L_-,L_+)=-2$, $g(P_i,P_j)=m_0(P_i,P_j)$ and
$$
        \big[(D^+g)(P_i,P_j)\big]^{\rm tf}
                            =e (D^+h)(P_i,P_j).                    \tag{16}
$$
Here take the three-by-three trace of the projected matrix and subtract half of it times $\delta_{ij}-a_i a_j$. This is HasIncomingFGQuadrupoleData.
3. Let $B$ bound $\|g-m_0\|_{C^7(\mathcal W_1)}$ as in (14). This is BoundedCkWithinOnUnitSlice at order seven, by IncomingConeVanishing.lean. The use of derivatives within the wedge gives precisely these jets. Interior jets converge, and at the boundary the differential of any extension is unique from the one-sided full-dimensional tangent cone. Values of a total function outside the wedge can be arbitrary.

**Input A** (exists_remainder_w1L2Sq_quartic_bound). Whenever these conditions hold with $0\le B\le1/16$, one has for $F=g-m_0-e h$ and a universal constant $C$
$$
              \|F_{\mu\nu}\|_{L^2(\mathcal W_1)}\le C B^2 .         \tag{17}
$$
The squared norm w1L2Sq in SphereSO3Calculus.lean uses the time coordinate on $[-1,1]$ times round area in height and longitude, divided by $2\pi$. This constant factor is harmless.

**Input B** (no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole). For each $C_0>0$ there is $e_0(C_0)>0$ such that the conditions cannot hold with $B=C_0|e|$ for $0<|e|<e_0(C_0)$.

For orientation, the archive establishes A by the linearized double-null equations for $F$ with quadratic sources and vanishing initial first jet. Its $L^2$ estimates control separately the curl and divergence of the shift, then the lapse, angular trace and trace-free part. B uses A and an independent cubic obstruction. After undoing the azimuthal coordinate change to first order, the latter tests the Ricci expansion against an axial linearized adjoint identity and a polar correction canceling the bilinear term in the unknown remainder. The surviving coefficient is $16/33$. The reference for these facts is the proof in the cited code. Our argument uses A and B as lemmas, including their exact quantifiers. Neither asserts existence for the FG initial value problem.

**Verification of the data.** The chart of §4 has $L_-=\partial_u$, $L_+=\partial_v$, where the latter is a coordinate field, not necessarily a null normal in the gauge with shift in $dv$. The first condition follows from that gauge, vacuum and (14) for small $\delta_1$. On $v=0$ the lapse is one, and on angular displacements at fixed $r$ the metric equals $r^2\sigma$. To check (16), $P_i$ is a constant Cartesian vector along each $L_+$ line, corresponding on the angular sphere to $r^{-1}(e_i-a_i a)$. Thus the derivative on the left comes from $\partial_v(r^{-2}\gamma)$. The derivative of $r^{-2}$ gives a pure trace at the entrance. By (2), (13) and homogeneity the trace-free part is
$$
                  \frac{6e}{r} H(e_i-a_i a,e_j-a_j a).
$$
For the right side the factor $w$ in (15) annihilates all angular displacements, including along the $L_+$ line. The Lie derivative there is $\mathrm d\Phi\otimes R_x^\flat+R_x^\flat\otimes\mathrm d\Phi$ with the full differential, since $R_x$ is Killing. Its angular part divided by $r^2$ is the angular differential of $\Phi$ symmetrically paired with $R^\flat$. Now $\Phi|_{v=0}=0$ and $\partial_v\Phi|_{v=0}=6z/r$. Thus the derivative gives exactly $6H/r$ on the indicated projected unit vectors. This verifies (16), including the vanishing trace of the right side, at every point of the incoming cone.

## 6. Removing amplitude-linear smallness

Take $k=21$ in (14). We first prove that, for all sufficiently small nonzero amplitudes, no metric satisfying conditions 1–2 of §5 can have
$$
                           \|g-m_0\|_{C^{20}(\mathcal W_1)}\le b_0  \tag{18}
$$
with a suitable fixed positive absolute constant $b_0$. More precisely there exist $b_0,e_*>0$ such that this exclusion holds for **every** amplitude in that punctured interval.

Let $B=\|g-m_0\|_{C^7(\mathcal W_1)}\le b_0\le 1/16$ and $|e|\le1$. The $C^{20}$ norm of $F=g-m_0-eh$ is bounded by a fixed constant. For $0<\rho\le \rho_0$ and sufficiently small fixed $\rho_0$,
$$
 \|F\|_{C^7(\mathcal W_1)}
   \le C\left(\rho^{-7-3/2}\max_{\mu,\nu}\|F_{\mu\nu}\|_{L^2(\mathcal W_1)}
                        +\rho^{20-7}\|F\|_{C^{20}(\mathcal W_1)}\right).   \tag{19}
$$
To see this, use a finite atlas of the compact three-dimensional slice and at each point a coordinate box of size $\rho$ starting there and staying inside the slice. At either end take the one-sided time interval pointing into the slice. Rescale and use the Taylor polynomial of degree 19. Each coefficient is bounded by a constant times its polynomial $L^2$ norm on the rescaled box, by finite-dimensional norm equivalence. Taylor's remainder is at most $C\rho^{20}\|F\|_{C^{20}}$, and passing back to the unscaled derivative costs at most $\rho^{-7}$. This first proves the estimate for slice derivatives. Homogeneity expresses $F(t,x)$ componentwise as $F(t/r,x/r)$ on $\mathcal W$. Chain rule at $r=1$ expresses all ambient derivatives in terms of the same slice derivatives with bounded coefficients, giving (19).

By (17) choose $\rho=B^{2/(20+3/2)}$ for positive $B$, decreasing $b_0$ so that $\rho\le\rho_0$. This gives
$$
   B\le C_h |e|+ C B^{52/43},\qquad C_h=1+\|h\|_{C^7(\mathcal W_1)} .
$$
The same inequality is immediate for $B=0$. Decrease $b_0$ once more so that $C b_0^{9/43}\le1/2$. Then $B\le 2 C_h|e|$. Apply Input B of §5 with $C_0=2 C_h$ to obtain the claimed exclusion. There was no assumption about a rate of convergence of the nonlinear solutions in the data.

Choose the fixed small parameter in §2 so that (14) at order 21 is bounded by $b_0/2$. This is done before choosing the amplitude. Sections 3–5 and (18) now exclude identically zero outgoing shift for every sufficiently small nonzero $e$.

## 7. Stability of the counterexamples

Fix such an amplitude, decreasing the input threshold so that the bounds above are available on a whole data neighborhood. In fact $\sup_{v=1}|b(0,1,\cdot)|$ in the output chart, with any one fixed smooth sphere norm, stays bounded **below** by a positive constant on a possibly smaller neighborhood. Here the chart uses the initialization of §2. This is a fixed-amplitude assertion.

Otherwise take data tending to (2) with the indicated norm of the limiting outgoing shift tending to zero. Use (3) in the incoming gauge, uniformly for this sequence. It applies because the incoming normalization does not depend on the choice of the data. On the reversed, outgoing half we do not yet have (3). Instead we use compactness on closed positive subintervals of the reversed ratio, by the bounds (81)–(83). In more detail, on such subintervals the equations for $\gamma',b',f'$ and (8) bound the next transverse derivatives from the fields and their angular bounds, and (6) bounds those of $\psi,\eta$. Iterate with the same finite losses as in §3, with constants now depending on the subinterval. The lapse there is bounded below by the bound on $f$. Choose ample spare orders initially, and take a diagonal subsequence converging with all the required finite jets on closed subintervals. The limits are still vacuum and homogeneous. The overlap maps at $\Sigma_\lambda$ converge by smooth transport.

The endpoint is controlled even before taking the limit. In the notation of §3, $b'=O_0(\delta_1 v^{-3d})$ does not require $b(0)=0$. This gives a uniform modulus at zero. The limits of $\gamma,\eta,\psi$ at zero similarly follow from (10) and $\gamma'=2\gamma A$. Thus the limiting outgoing half has the estimates (10) with spare angular orders and zero shift trace. Lemma 2 applies to this **limit**. Its constants are those for the same fixed small parameter. The incoming limit has (2) by convergence up to the incoming boundary (take the input Sobolev order sufficiently large for this). We can now apply §§4–6 to the limit, contradicting (18) at the fixed nonzero $e$. This also proves stability without a differentiability or continuity theorem for a nonlinear scattering operator. This finishes Theorem 1.

## 8. Scope and failure checks

* At $e=0$ the flat solution has zero shift on both cones. The factor of $|e|$ and the puncture in the conclusion of B cannot be discarded.
* Vanishing of the incoming shift alone gives no regularity improvement at the other end via Lemma 2. In particular the proof by contradiction does not assume uniform smoothness up to the outgoing boundary for the solutions it constructs.
* The approximation to first order is a genuine smooth linearized wave. A nonzero Ricci residual of order $e^2$ for an approximate completion would be too large for the cubic test. The exact vacuum input is RSR and SR, and the Codazzi computation gives a nonflat witness on the incoming collar. We have not produced an exact smooth solution on the closed wedge satisfying (18). Its nonexistence is the point of the proof.
* A proof using only metric closeness to Minkowski on a fixed middle section would miss the boundary issue. A proof using only a finite formal series at the boundary would miss the transverse remainder. Equations (6)–(12) address the latter directly. The estimate (19) absorbs the possible loss of a rate at high order using (17).
* The analysis uses the published small-data evolution theorem SR 6.3, whose proof in that paper is brief and refers back to earlier energy estimates, and SR Corollary 6.1. The only norm input from them beyond regularity on the middle band is (10) and the coefficient traces on the two halves. We make this dependence explicit to separate the proof from questions about more general twisted initial value problems.
* A complete machine proof would have to include the genuine exterior existence and gauge arguments. Recycling the stand-alone wedge obstruction under another name would omit the essential new part. No premise about a smooth outgoing metric, or about amplitude-linear smallness there, is imposed on the initial data in Theorem 1.

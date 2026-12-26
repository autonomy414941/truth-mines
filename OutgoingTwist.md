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

The twist detected here means a nonzero limiting tangential shift in the sense of SR. Indeed at $v=1$ in the outgoing gauge (1) with shift in $dv$, $g(K,K)$ limits to $\gamma(b,b)$, with positive definite limiting $\gamma$. The extra term $-4uv\Omega^2$ tends to zero by (10). This also gives the intrinsic cone value without a regular double-null lapse. In the reversed coordinates $(u',v')=(-v,-u)$ put $r'=\int_0^{v'}q(u',w,\theta)\,dw$ for $q=\Omega^2$. Homogeneity gives $K=u'\partial_{u'}+r'\partial_{r'}$. At $u'=-1$, $\partial_{u'}r'=-r'+v'q$ and the fixed-$v'$ angular differential of $r'$ tends to zero by (10) and $q=e^{2f}$, with $q\le C(v')^{-2d}$. Substitution gives mixed component $g_{u'r'}=-2$ and $g_{r'r'}=g_{r'A}=0$. The limiting tangential metric at $r'=0$ is the angular square in the reversed gauge. It is continuous by the integrable estimates for $\gamma',b'$ below, and positive definite on the angular screen. The full limiting metric is nondegenerate. Thus $K$ has the indicated norm on the face itself. A null homothety on the cone would give zero everywhere. Homogeneity transports the sign to all scales. A change of angular chart cannot remove this conclusion. We do not assert that nonzero shift alone implies loss of differentiability of the metric in every chart.

## 2. Uniform exterior input and common gauge

The exterior statements to compare are RSR Theorem 1.3, SR Definition 4.4, Theorem 6.3 and Corollary 6.1. For precision on uniform constants and transverse derivatives, in this revision we use the **direct** proofs in HomogeneousEntrance.md and HomogeneousEnergy.md. They do not invoke the conclusion or endpoint regularity lemma of this note. They can use the elementary interior identities of §3, which are proved by computation. Thus the following construction does not need an interpretation of the unbound angular index in SR (83) or any estimate uniform in a varying exponent.

1. Fix the middle section $\Sigma_\lambda=\{v=-\lambda u\}$, for example $\lambda=1$. For (14) take $k=21$, $m=26$, $N\ge5m+20$ and at least $N+20$ angular orders in (10) before taking sequences in §7. The same reasoning works for any fixed higher $k$ with $m\ge k+4$. Fix a sufficiently small $0<d<1/10$ **before** selecting any input size. In HomogeneousEnergy.md take a loss smaller than $d/4$ and enough output orders for these estimates. Its (3) gives exactly (10) with slack, since its $J=q^{-1}A$, and $\Omega-1=(q-1)/(\Omega+1)$. The unweighted estimates on $\partial_v\eta,\partial_v\psi$ also occur there. Products of the two weighted errors are allowed because the preliminary loss was smaller. The region bounded away from the tip ratio zero only changes constants.
2. For the required order on the middle section and on the incoming part use HomogeneousEntrance.md §1, with sufficiently high finite input Sobolev order in the two data coordinates there. It constructs the exact vacuum solution on a common collar $0\le v/(-u)\le x_0$ with uniform finite-order bounds tending to zero for the deviations from flat. Take a smaller $x_0$ if necessary. The solution is the smooth homogeneous FG germ by the prescribed data and uniqueness. Continue to a band about $\Sigma_\lambda$ by the regular positive-ratio argument of HomogeneousEnergy.md §1. Only a compact interval of ratios with positive lower endpoint is used here. Take sufficient extra orders for the eikonal and angular changes before choosing the input degree. These compact-band operations preserve uniform smallness at the needed orders by spacelike Cauchy stability, transport and compactness of the fixed band.
3. Keep the optical functions on the band and the original angles on $\Sigma_\lambda$. Transport those labels along $\partial_u+b$ in (1) to obtain the future gauge with shift in $dv$. This is an ordinary smooth change on the band, small relative to the identity in any prescribed finite order for sufficiently small inputs. It preserves homogeneity since the field is homogeneous and the section invariant. Reverse $(u,v)$ to $(-v,-u)$ and apply HomogeneousEnergy.md in that gauge from the ratio $1/\lambda$. This gives the future half with the **same** reference round metric and the same optical normalization on the overlap. Spacelike uniqueness on positive ratios and uniqueness of the two optical functions with the chosen null branches identify the solution with the given band. In particular there is no need to match independently chosen angular metrics at opposite ends.
4. The constants in (3) and (14) can now be fixed at the indicated orders, exponent and section. Choose $\delta_1$ small enough for the absorption in §6. Then shrink the initial Sobolev ball so that the fixed constants multiplying the input errors in (10) on both halves give bounds with this $\delta_1$ throughout. This also works for a neighborhood of each sufficiently small nonzero amplitude. The required high order and the uniform size are fixed on that neighborhood. No amplitude-linear estimate on the other face is needed for the proof by contradiction.

For comparison with SR's homothetic initialization take $t_H=u$ and solve $\partial_v\rho=-\Omega^2/u$ with $\rho=\lambda$ on the section, holding the original angles fixed. Then $K\rho=0$, $g_{t_H\rho}=2t_H$, $g_{\rho A}=g_{\rho\rho}=0$ and $g_{t_H A}=-\gamma_{AB} b^B-2u\partial_A\rho$, the last derivative taken at fixed original optical variables. This latter term need not vanish off the section. At flat data $\rho=-v/u$ and the angular coefficient is $t_H^2(1+\rho)^2\sigma$, consistent with SR (84), (97). The induced form on the section is $4\lambda\Omega^2du^2$ plus the angular square, so it is spacelike. The direct construction above works in the optical gauges throughout.

We spell out the next, local, step. It works at either endpoint with a uniform smallness parameter, without differentiating in the data.

## 3. A boundary regularity lemma for genuine vacuum metrics

**Lemma 2.** Consider the $du$-shift gauge (1) for $u<0$ and $0<v/(-u)\le c$ for fixed $c>0$. Suppose the self-similar vacuum metric satisfies the explicit estimates (10) below with sufficiently large $N$, small parameter $\delta_1$, and small exponent $0<d<1/10$. If $b|_{v=0}=0$, its coefficients restricted to $u=-1$ extend up to $v=0$ with
$$
 \|\gamma-(1+v)^2\sigma,\ b,\ \log\Omega\|_{C^m([0,c]\times S^2)}
          \le C_{c,m}\delta_1 .                                    \tag{3}
$$
Here $m$ may be prescribed by taking $N$ large. The same assertion holds at the other end in the reversed gauge by $(u',v')=(-v,-u)$, which also reverses the sign of the shift coefficient. Only the equations in the open wedge, these weighted bounds and the indicated coefficient traces will be used.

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
The uniform input of §2 supplies these bounds on either half after reversal when necessary. The factor $v(A-A_*)'$ is included for comparison, but the argument at zero below can even omit it. No bound on $\Omega^{-1}$ at $v=0$ has been used.

First $b'=O_0(\delta_1v^{-3d})$ and $b'=O_1(\delta_1v^{-4d})$ by (6). Thus $b$ tends to zero in $C^1$ with bound $O_1(\delta_1v^{1-4d})$ because its trace is zero. For higher angular traces needed at this step use interpolation with the uniform high angular bounds. Now $C\to-I$ in angular $C^1$ by $C=-I+vA+E$, (10) and the vanishing angular traces of $b$. The traces of $\psi,\eta$ exist in the indicated angular orders by (10). The first relation in (7) gives a limit at each angle for $v\Theta'$. It must be zero since a nonzero limit would force logarithmic divergence of the convergent $\Theta$. Thus the first equation gives $-2=-4\psi(0)-2$, and the second then gives $0=2\eta(0)$. Hence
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
The coefficient is regular by Lemma 2. Moreover $\eta(0)=0$ and $f(0)=0$ by (11) and RSR (3), so $b'(0)=0$ by (6). In particular $\partial_v\vartheta(0)=0$. Ordinary transport on a compact sphere over a fixed interval gives a diffeomorphism small in $C^{m-1}$ relative to the identity, also for the inverse. The pulled-back metric takes one further derivative of this change and is controlled in $C^{m-2}$. One may use the flow and its inverse rather than angle functions through a pole. This transformation leaves the lapse unchanged, takes $(\partial_u+b)$ to the new $\partial_u$, and puts the shift entirely in $dv$. The trace and first transverse derivative of the angular metric are unchanged at $v=0$ since the relabeling and its first jet there agree with the identity.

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
The norm throughout is the maximum of absolute values of the ambient Cartesian component partial derivatives through the indicated order, evaluated on the unit slice. To see (14), use (3) on $1/2\le r\le2$ split at $\Sigma_\lambda$, with $c=\lambda$ and $c=1/\lambda$ in the two gauges. Constants may depend on this fixed split. On the two pieces respectively $-u$ and $v$ are bounded below. Restore those variables by scaling, differentiate the finite-order angular changes and the metric pullbacks, and use a finite atlas. Choosing $m\ge k+4$ leaves spare derivatives. Near both boundaries ordinary extensions in the transverse variable exist at each such order. E.g. extend a function on $s\ge0$ to negative $s$ by a linear combination of values at $-js$ for $1\le j\le k+1$, with coefficients reproducing powers of degrees zero through $k$. This justifies the use of ordinary jets on the closed wedge. The identities $\operatorname{Ric}=0$ and $\mathcal L_Kg=2g$ hold there by continuity.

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
3. Let $B$ bound $\|g-m_0\|_{C^7(\mathcal W_1)}$ as in (14). This is BoundedCkWithinOnUnitSlice at order seven. Its definition in IncomingConeVanishing.lean quantifies over each pair of component indices and each list of coordinate indices of length at most seven, using the absolute value of iteratedPDWithin. There is no operator-norm conversion factor in the bound $1/16$. The use of derivatives within the wedge gives precisely these jets. Interior jets converge, and at the boundary the differential of any extension is unique from the one-sided full-dimensional tangent cone. Values of a total function outside the wedge can be arbitrary.

**Input A** (exists_remainder_w1L2Sq_quartic_bound). Whenever these conditions hold with $0\le B\le1/16$, one has for $F=g-m_0-e h$ and a universal constant $C$
$$
              \|F_{\mu\nu}\|_{L^2(\mathcal W_1)}\le C B^2 .         \tag{17}
$$
The squared norm w1L2Sq in SphereSO3Calculus.lean uses the time coordinate on $[-1,1]$ times round area in height and longitude, divided by $2\pi$. This constant factor is harmless.

**Input B** (no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole). For each $C_0>0$ there is $e_0(C_0)>0$ such that the conditions cannot hold with $B=C_0|e|$ for $0<|e|<e_0(C_0)$.

For source checks, in the stated immutable revision the two theorem signatures are at [lines 3037–3046](https://github.com/tomato414941/truth-mines/blob/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist/Question1Disproof.lean#L3037-L3046) and [3709–3718](https://github.com/tomato414941/truth-mines/blob/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist/Question1Disproof.lean#L3709-L3718). The latter has no additional hypothesis $B\le1/16$. The two gauge and data definitions are in [DoubleNullGaugeAndData.lean, lines 454–481](https://github.com/tomato414941/truth-mines/blob/413afa7b1c00d5370b3dd0f4befcf77daa537d10/TruthMines/SelfSimilarVacuumTwist/DoubleNullGaugeAndData.lean#L454-L481), with $du=(dt-a\cdot dx)/2$ in its line 77 definition.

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

Otherwise take data tending to (2) with the indicated norm of the limiting outgoing shift tending to zero. Use (3) in the incoming gauge, uniformly for this sequence. It applies because the incoming normalization does not depend on the choice of the data. On the reversed, outgoing half we do not yet have (3). Instead we use compactness on closed positive subintervals of the reversed ratio, by the uniform bounds of §2. In more detail, on such subintervals the equations for $\gamma',b',f'$ and (8) bound the next transverse derivatives from the fields and their angular bounds, and (6) bounds those of $\psi,\eta$. Iterate with the same finite losses as in §3, with constants now depending on the subinterval. The lapse there is bounded below by the bound on $f$. For example the initial allowance of $N+20$ angular orders gives uniform $C^2_{v'}C^{N+1}_\theta$ bounds on each closed positive subinterval of the reversed ratio, by this argument with fixed interval margins. Take a diagonal subsequence converging with the first transverse and required angular derivatives there. The second and higher transverse derivatives needed for the equations also converge on these subintervals by the differentiated equations with the spare orders. The limits are still vacuum and homogeneous. The overlap maps at $\Sigma_\lambda$ converge by smooth transport.

The endpoint is controlled even before taking the limit. In the notation of §3, $b'=O_0(\delta_1 v^{-3d})$ does not require $b(0)=0$. In the reversed ratio this gives $|b^{(j)}(v',\theta)|\le|b^{(j)}(0,\theta)|+C\delta_1(v')^{1-3d}/(1-3d)$ on every member $j$ of the sequence. Pass to the limit at fixed $v'>0$ and then send $v'$ to zero. The limits of $\gamma,\eta,\psi$ at zero similarly follow from (10) and $\gamma'=2\gamma A$. Thus the limiting outgoing half has the estimates (10) with spare angular orders and zero shift trace. Lemma 2 applies to this **limit**. Its constants are those for the same fixed small parameter. The incoming limit has (2) by convergence up to the incoming boundary (take the input Sobolev order sufficiently large for this). We can now apply §§4–6 to the limit, contradicting (18) at the fixed nonzero $e$. This also proves stability without a differentiability or continuity theorem for a nonlinear scattering operator. This finishes Theorem 1.

## 8. Scope and failure checks

* At $e=0$ the flat solution has zero shift on both cones. The factor of $|e|$ and the puncture in the conclusion of B cannot be discarded.
* Vanishing of the incoming shift alone gives no regularity improvement at the other end via Lemma 2. In particular the proof by contradiction does not assume uniform smoothness up to the outgoing boundary for the solutions it constructs.
* The approximation to first order is a genuine smooth linearized wave. A nonzero Ricci residual of order $e^2$ for an approximate completion would be too large for the cubic test. The exact vacuum construction is given in the two companion proofs of §2, and the Codazzi computation gives a nonflat witness on the incoming collar. We have not produced an exact smooth solution on the closed wedge satisfying (18). Its nonexistence is the point of the proof.
* A proof using only metric closeness to Minkowski on a fixed middle section would miss the boundary issue. A proof using only a finite formal series at the boundary would miss the transverse remainder. Equations (6)–(12) address the latter directly. The estimate (19) absorbs the possible loss of a rate at high order using (17).
* SR's formulation of the small-data continuation and the direct analytic proof in §2 concern the same type of incoming FG solution. The direct proof avoids dependence on the exact angular indices in Definition 4.4 or the brief justification of SR Corollary 6.1. We do not need SR Theorem 6.2 on more general twisted seeds or a smoothness inference from a formal expansion.
* A complete machine proof would have to include the genuine exterior existence and gauge arguments. Recycling the stand-alone wedge obstruction under another name would omit the essential new part. No premise about a smooth outgoing metric, or about amplitude-linear smallness there, is imposed on the initial data in Theorem 1.

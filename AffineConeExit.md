# A curvature and extendibility dichotomy at a twisted homothetic cone

**Paper theorem for audit.** We study the regularity of a small self-similar vacuum exterior as a whole null face is approached, away from the vertex. We use the weak weighted bounds of [Shlapentokh-Rothman, arXiv:2205.11715v2, Definition 4.4](https://arxiv.org/abs/2205.11715v2), abbreviated SR. The result gives a test for regularity in **affine** coordinates and an obstruction in every extension chart. A shift, even a nonzero one on the face, does not by itself give such an obstruction. GenericConeSingularity.md applies the result to actual incoming Fefferman–Graham solutions and proves that the singular alternative is generic in that small angular data space.

## 1. Local setting and conclusions

Write the face under study as $v=0$ using SR's $du$-shift convention. For the outgoing face of an exterior one first reverses the coordinates by $(u',v')=(-v,-u)$, suppressing the primes. It suffices to work in $u<0$ and $0<v/(-u)\le a$ for fixed $a>0$. Write
$$
 g=-4q\,du\,dv+\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),
 \qquad q=\Omega^2>0,\qquad K=u\partial_u+v\partial_v .                 \tag{1}
$$
Products of differentials in line elements are symmetric, so $g_{uv}=-2q$. Assume $\mathcal L_K g=2g$, $\operatorname{Ric}(g)=0$ and the bounds SR (81)–(83) on the open side with sufficiently high finite order and smallness. We use their $u=-1$ version (10) of OutgoingTwist.md §3. In fact the proof works with those bounds alone, including as many angular derivatives as needed. The orders and smallness may be chosen after fixing the conclusions below. There is no hypothesis that $K$ is orthogonal to the null face.

Define
$$
       r(u,v,\theta)=\int_0^v q(u,w,\theta)\,dw,\qquad
       l=\partial_r=q^{-1}\partial_v .                              \tag{2}
$$
This is an affine parameter measured from the face. The different generators here are transverse to the face, parameterized by $(u,\theta)$. The proofs below give the finiteness of the integral, positive lower bound on the available $r$ at any fixed ratio and the regularity used to make the change. In these coordinates $g(l,\cdot)=-2du$. At $u=-1$ use the angular sphere, its varying positive metric $\gamma$, and the mixed angular tensor
$$
              A=\tfrac12\gamma^{-1}\partial_r\gamma .
$$
This is the shape of $l$ on the Euclidean quotient $l^\perp/\mathbb R l$. Use the tidal endomorphism $\mathcal R$ induced by $X\mapsto\mathrm R(l,X)l$ on this quotient, for $\mathrm R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. Sign does not matter in the norms. All $L^2$ angular norms below are in a fixed round marking. Changing them to the induced norms costs uniform factors.

**Theorem.** Given a finite $k\ge3$ and any $0<\zeta<1/10$, take the initial regularity high enough and the size sufficiently small. Exactly one of the following occurs.

* The metric extends in $(u,r,\theta)$ to the face with $C^k$ control, as close as prescribed to flat in these norms on fixed annular collars. This means one-sided smoothness to the stated finite order. No field equation on an added side is claimed.
* There are $c>0$, $0<\lambda<1$ and $r_*>0$, possibly depending on the solution, such that for **every** $0<r<r_*$ at $u=-1$
$$
       \|\mathcal R(r)\|_2\ge c r^{-1+\zeta},\qquad
       \|A(r)-A(\lambda r)\|_2\ge c r^\zeta .                         \tag{3}
$$
In the latter case there is also a lower bound $c r^{-1+\zeta}$ in angular $L^1$ for the tidal norm. The statements extend by homogeneity throughout every compact interval of $u<0$, with adjusted constants.

Two consequences concern extension in arbitrary charts. Fix any $1<p<\infty$ and $0<\alpha\le1$, taking $\zeta$ sufficiently small depending on them. In the second alternative:

1. On every nontrivial compact interval of scales $u<0$ the $p$th power of the tidal norm has infinite integral in spacetime volume near the face. There is no $C^1$ Lorentzian extension with curvature locally $L^p$ that gives endpoints to **all** these transverse generators.
2. Even on the single $u=-1$ null hypersurface it is impossible for **all** its transverse generators to have endpoints in a $C^{1,\alpha}$ Lorentzian extension.

Here an extension means a smooth isometric embedding of the open side as an open subset in a smooth manifold with metric of the stated regularity. For the curvature condition it suffices to bound in extension charts the $L^p$ integrals on the given side within compact subsets. No extension or regularity of the chosen angular parametrization is assumed. We do not conclude that each separate generator encounters an obstruction.

## 2. Affine coordinates and preliminary bounds

Use temporarily a subscript $o$ for the old $v$ coordinate fields of OutgoingTwist.md (4)–(10). In particular
$$
 f_o=\log\Omega,\quad
 A_o=\tfrac12\gamma^{-1}\partial_v\gamma,\quad
 \eta_o=d_\theta f_o-\tfrac1{4q}\gamma(\partial_v b,\cdot),\quad
 \psi_o=v\partial_v f_o+b(f_o)
$$
at $u=-1$. Here angular differentials are at fixed $v$. By (10) there, for all required angular orders the errors from flat of $\gamma,b,\eta_o,\psi_o$ are $O(\epsilon)$, those of $A_o,f_o$ are $O(\epsilon v^{-d})$ with $d$ small, and the derivatives $\partial_v\eta_o,\partial_v\psi_o$ are $O(\epsilon v^{-d})$. The same estimates give $v\partial_v A_o$ after subtracting the flat expression, with the stated weight. We may restrict to $v\le1$ for estimates at the end.

Here and below, any prescribed finite collection of estimates can be made with arbitrarily small **positive** power losses by taking the smallness parameter sufficiently small. We justify the point about exponents so as not to assume an extra rate in SR. For $f_o$ the scalar equation $(v\partial_v+b)f_o=\psi_o$ gives $|f_o|\le C\epsilon(1+|\log v|)$ by transport from a fixed positive section. For angular derivatives through a fixed order $j$ the transport inequality is
$$
    \|f_o(v)\|_{C^j}\le
       C_j\epsilon(1+|\log v|)\exp(C_j\epsilon|\log v|).
$$
Indeed commute angular derivatives and use the $O(\epsilon)$ bounds on $b,\psi_o$, estimating along characteristics on the sphere. Thus $q^{\pm1}$ are bounded by $C v^{-\sigma}$ and $q^{\pm1}-1$ in any stated angular norm by $C_\sigma\epsilon v^{-\sigma}$ for any fixed small $\sigma>0$.

For $J_o=q^{-1}A_o$, the trace equation of OutgoingTwist.md (8) gives a finite limit differing from 2 by $O(\epsilon)$, with difference from the flat trace function $O(\epsilon)$ in angular norms. Indeed the difference of the derivatives from flat costs at most $C\epsilon v^{-2d-\sigma}$ using $qJ_o^2=q^{-1}A_o^2$. Here $2d+\sigma<1$. The trace-free equation there has the form
$$
 (v\partial_v+\mathcal L_b)J_o^{\rm tf}
     =\big[\tfrac12 J_o E_o-\tfrac32 E_o J_o
                 -2\psi_o J_o+2\mathcal S(\eta_o)\big]^{\rm tf}
                       -v q\,(\operatorname{tr}J_o)J_o^{\rm tf},     \tag{4}
$$
where $E_o=\tfrac12\gamma^{-1}\mathcal L_b\gamma$ and $\mathcal S$ is defined in §3 below. We used the identity $(J^2)^{\rm tf}=(\operatorname{tr}J)J^{\rm tf}$ in two dimensions. The coefficients in the angular transport apart from the last term are $O(\epsilon)$, including the source with one angular derivative of $\eta_o$. The last coefficient is $O(v^{1-\sigma})$ in fixed angular norms and is integrable in $dv/v$. Applying the same transport estimate gives $\|J_o^{\rm tf}\|_{C^j}\le C_{j,\sigma}\epsilon v^{-\sigma}$ with any prescribed small $\sigma$. This gives the improved exponent for $A_o$ as well.

These bounds are available also after any required finite number of $v\partial_v$ derivatives, at a finite angular cost. To see it use the equations (6) and (8) of OutgoingTwist.md, together with $v f_o'=\psi_o-b(f_o)$. Each conormal derivative is thereby a finite sum of products of the fields, angular derivatives, powers of $q^{\pm1}$, the inverse of $\gamma$, and nonnegative powers of $v$. Iteration and flat subtraction give the assertion by taking the initial loss small enough. In particular
$$
 c_\sigma v^{1+\sigma}\le r
                   \le C_\sigma v^{1-\sigma},\qquad
 d_\theta r=O(\epsilon v^{1-\sigma})                                 \tag{5}
$$
at $u=-1$ with arbitrary small positive $\sigma$. The last estimate holds also with the indicated finite derivatives. In fact $r-v$ has the same bound. Derivatives at fixed $r$ are obtained from
$$
     \partial_{\theta}|_r=\partial_\theta|_v-
                  \frac{\partial_\theta r}{vq}v\partial_v,\qquad
     r\partial_r=\frac{r}{vq}v\partial_v .
$$
Repeated use preserves bounds with arbitrarily small losses by (5), taking smaller exponents first. This proves the coordinate assertions of §1.

In the new coordinates write the metric as
$$
 g=-4\,du\,dr+4 c\,du^2+
             \gamma_{AB}(d\theta^A-B^A du)(d\theta^B-B^Bdu).          \tag{6}
$$
In the rest of the proof $c$ denotes this scalar coefficient, except for constants in inequalities. The generator paired with $l$ is $n=\partial_u+B+c\partial_r$. Denote by $\eta$ the normal coefficient for $n$, so $\nabla_Xn=C X+\eta(X)n$ on angular vectors, with $C$ its shape. Use primes for $\partial_r$. At $u=-1$ the coordinate change gives, with $d_o r=d_\theta r|_v$ and all old quantities evaluated at the corresponding $v$,
$$
 \begin{aligned}
   A&=J_o,\qquad B=b-2(d_o r)^\sharp,\qquad
   c=-r+v q+b(r)-|d_o r|^2,\\
   \eta&=\eta_o-\gamma(A(d_o r)^\sharp,\cdot),\\
   c'&=2\psi_o-4\langle\eta_o,d_o r\rangle+2\gamma(A(d_o r)^\sharp,
                                                      (d_o r)^\sharp).
 \end{aligned}                                                       \tag{7}
$$
Indeed $r_u=-r+vq$ by degree one at $u=-1$, giving the first line by substitution. Differentiate $B,c$ using $q^{-1}\partial_v d_o r=2d_o f_o$ and $\partial_v b=4q(d_o f_o-\eta_o)^\sharp$. Koszul gives $\eta=-\gamma(B',\cdot)/4$, proving the formulas.

Consequently $\gamma,B,c',\eta$ have small deviations from flat and continuous limits in all required angular norms with $c(0)=0$, and
$$
                 A-(1+r)^{-1}I=O(\epsilon r^{-\sigma})               \tag{8}
$$
in these norms with arbitrary small positive $\sigma$. For the limits in the changed angular derivatives, one may use the equations of §3 directly once (7) gives the finite-loss bounds. Indeed those equations give integrable bounds for the differences of the ordinary radial derivatives from flat, in the changed angular norms. This avoids assuming that differentiating a continuous trace commutes with the singular change.

## 3. Exact affine vacuum equations

All angular operations in this section are at fixed $r$, using $\gamma$ and its Levi-Civita connection $D$. Set
$$
 \begin{aligned}
 E&=\tfrac12\gamma^{-1}\mathcal L_B\gamma,\quad
 C=-I+(r+c)A+E,\quad \theta=\operatorname{tr}A,\quad
 \Theta=\operatorname{tr}C,\\
 \mathcal S(\eta)&=\gamma^{-1}(\operatorname{sym}D\eta+\eta\otimes\eta),\qquad
 \mathcal K=K_\gamma+\tfrac12(\theta\Theta-\operatorname{tr}(AC)).
 \end{aligned}
$$
Here $\theta$ in a trace formula denotes the expansion and $K_\gamma$ the intrinsic Gauss curvature. The formula for $C$ follows from $\mathcal L_K g=2g$ with $K=u\partial_u+r\partial_r$ at $u=-1$. The Gauss equation identifies $\mathcal K$ with the ambient sectional curvature on the tangent plane. The equations used are
$$
 \begin{aligned}
  \gamma'&=2\gamma A,\qquad B'=-4\eta^\sharp,\qquad
  \eta'=\operatorname{div}A-d\theta-\theta\eta,\\
  c''&=2\mathcal K-6|\eta|^2,\qquad
  \theta'=-\operatorname{tr}(A^2),\\
  (r+c)(A^{\rm tf})'&=
   \left[-(r+c)A^2+\tfrac12 A E-\tfrac32 E A
                  -\mathcal L_B A-c' A+2\mathcal S(\eta)\right]^{\rm tf}.
 \end{aligned}                                                       \tag{9}
$$
The trace-free operation is on endomorphisms, independent of the changing metric.

Here is a derivation with signs. For angular coordinate fields $X$, the connection of (6) satisfies
$$
 \begin{aligned}
  [l,n]&=B'+c'l,\qquad
  \nabla_X l= A X-\eta(X)l,\quad \nabla_X n=C X+\eta(X)n,\\
  \nabla_l l&=0,\quad \nabla_l n=-2\eta^\sharp,\quad
  \nabla_n l=2\eta^\sharp-c'l,\quad
  \nabla_n n=c'n-2(d c)^\sharp .
 \end{aligned}
$$
These follow from the inner products and Koszul, including $[n,X]$ with $l$ coefficient $-X(c)$. The Ricci equation with $l,X$ gives the equation for $\eta$. More explicitly the screen trace of $\mathrm R(\cdot,X)l$ is $(\operatorname{div}A-d\theta)(X)-\theta\eta(X)+\eta(AX)$. The remaining contribution is $-\eta(AX)-\eta'(X)$ by commuting $l,X$ on $n$. Raychaudhuri gives $\theta'$. The curvature component $g(\mathrm R(l,n)n,l)$ equals $-2c''-12|\eta|^2$ by the displayed connection, and $-4\mathcal K$ by the two vacuum traces. The symmetric angular projection of $\mathrm R(l,X)n$ has endomorphism $-\mathcal K I$ by vacuum. Substituting the connection and using $(C')^*=C'+2AC-2CA$ gives
$$
 C'=-\tfrac32 AC+\tfrac12 CA+2\mathcal S(-\eta)-\mathcal K I .
$$
On the other hand
$$
  E'=2(\mathcal S(-\eta)-\mathcal S(\eta))
                   +2EA+\mathcal L_B A-2AE
$$
by differentiation and the formula for $B'$. Substitute $C=-I+(r+c)A+E$ in the preceding equation and take the trace-free part to obtain (9). In particular the coefficient $r+c$ vanishes linearly at the face, even with twist.

By (7)–(9) the fields $\gamma,B,c',\eta,\theta$ extend in angular norms, with small differences from their flat values. For example the derivatives of the errors in these fields are bounded by $C\epsilon r^{-1/8}$ after using (8) with sufficiently small exponent and leaving spare angular orders. Such estimates may first be obtained with the preliminary arbitrarily small power losses for all fields from (7). Their flat values are $(1+r)^2\sigma,0,0,0,2/(1+r)$. Thus $c/r=\int_0^1 c'(sr)\,ds$ is close to zero with the same control. Fix a small common $r_0>0$ within the coordinate collar. All constants below can depend on it. On this collar the limit errors and these derivative estimates hold for every finite order needed below, by starting sufficiently high.

## 4. The coefficient which obstructs a regular face

Let $Z=A^{\rm tf}$. With the trace known, the last equation of (9) reads
$$
          r Z'=\mathcal L(r) Z+H(r).                                \tag{10}
$$
Here $\mathcal L(r)$ is a first-order real transport operator on angular trace-free endomorphisms. Its principal part is $-(1+c/r)^{-1}B^a\partial_a$ times the identity. The remaining linear terms are obtained by setting $A=Z$ in the terms involving $E,\mathcal L_B,c'$ in (9), dividing by $1+c/r$, and including $-r\theta Z$. The inhomogeneity is
$$
      H=(1+c/r)^{-1}\left(-\tfrac12\theta E
                                     +2\mathcal S(\eta)\right)^{\rm tf}.
$$
In particular $\mathcal L_0=\mathcal L(0)$ has small coefficients of size $C_j\epsilon$ in fixed finite angular norms, and $H_0=H(0)$ has the same smallness. In these norms
$$
 r Z'=\mathcal L_0 Z+H_0+\mathcal F(r),\qquad
 \|\mathcal F(r)\|_{C^j}\le C_j\epsilon r^{3/4}.                    \tag{11}
$$
Indeed $\mathcal L(r)-\mathcal L_0$ has coefficients $O(r^{7/8})$, allowing also the flat term $-r\theta$, $H-H_0=O(\epsilon r^{7/8})$ and $Z=O(\epsilon r^{-1/8})$ with one spare derivative.

Use $t=\log(r_0/r)$ and $Y=\mathcal L_0 Z+H_0$. Write $P(t)=\exp(t\mathcal L_0)$ for the transport group on the compact sphere. For positive or negative $t$ it has $C^j$ norm at most $C_j\exp(C_j\epsilon |t|)$. This follows by characteristics and commuting angular derivatives in a fixed connection. The same estimate holds in $L^1$ and $L^2$ using the Jacobian of the transport. We have
$$
         \partial_t(P(t)Y(t))=-P(t)\mathcal L_0\mathcal F(r).
$$
Consequently there exists an angular section $Y_\infty$ such that
$$
     Y(t)=P(-t)Y_\infty+O_{C^j}(\epsilon e^{-3t/4}).                  \tag{12}
$$
Indeed integrate to infinity in the differentiated expression and use $P(s-t)$ on the tail $s\ge t$. The estimate needs $C_j\epsilon<3/4$. We choose smallness for all used orders.

If $Y_\infty\ne0$, then $rZ'$ differs from $P(-t)Y_\infty$ by the same size of error in (12). The tidal endomorphism in the transported angular basis is
$$
                        \mathcal R=A'+A^2 .                         \tag{13}
$$
For the screen projection the angular fields commute with $l$ and their covariant derivative is $A$ on the quotient, giving this identity by differentiation. The connection commutator on the endomorphism itself is $[A,A]=0$. Vacuum makes (13) trace free. Hence $r\mathcal R$ differs from $P(-t)Y_\infty$ by an error tending to zero at least as $O(\epsilon r^{3/4})$, by (8), (11). The inverse group estimate bounds $\|P(-t)Y_\infty\|_p$ below by $C^{-1}e^{-C\epsilon t}\|Y_\infty\|_p$ for $p=1,2$. Taking $C\epsilon<\zeta$ proves the first lower bounds.

For the second bound in (3) choose $a_*>0$ sufficiently small that
$$
                   V=\int_0^{a_*} P(-s)Y_\infty\,ds\ne0 .
$$
This is possible by continuity at zero of the transported smooth section. Integrating $-Z_t$ from $t$ to $t+a_*$ gives $P(-t)V+O(\epsilon e^{-3t/4})$. Use the same lower bound and set $\lambda=e^{-a_*}$. Taking trace-free parts is a bounded operation in the fixed marking, so this proves (3) for $A$.

If $Y_\infty=0$ we have $r Z'=O_{C^j}(\epsilon r^{3/4})$ and $Z$ has an angularly regular small trace, since it is small at $r_0$. This proves more than a qualitative consequence of integrability. It gives a small trace **independently of the size of any hypothetical finite curvature norm**.

## 5. Bootstrapping at a zero coefficient

Start with the last conclusion of §4. Suppose the fields $Z,\theta,\gamma,B,\eta,c'$ with their flat errors have the required continuous bounds through $j-1$ ordinary derivatives, where $j\ge1$. In particular $c$ is known one order higher. The first five equations of (9) give $\theta,\gamma,B,\eta,c'$ through order $j$ with the same type of bounds, allowing finitely many angular derivatives at each step. The integral formula for $c/r$ gives this order as well. Thus the coefficients in (10) and the source are known through order $j$. Differentiating that equation, for $w=\partial_r^j Z$,
$$
                r w'=(\mathcal L(r)-j)w+H_j .                       \tag{14}
$$
All terms in $H_j$ are bounded by $C\epsilon$ and extend continuously in the remaining angular norms, since at most $j-1$ derivatives act on $Z$ there. The first-order part of $\mathcal L$ is small. Its zeroth-order part is $O(\epsilon+r)$ in those norms.

The angular evolution from $s$ to $r$ with $0<s\le r$ for the homogeneous part therefore has bound $C(s/r)^{j-C\epsilon}$ by the same transport inequality in $d r/r$, integrating the regular coefficient $O(r)$ separately. The term from the initial value at $s$ goes to zero. For $j=1$ use $Z'=O(\epsilon s^{-1/4})$. For $j\ge2$ the equation differentiated $j-1$ times gives $w=O(\epsilon/s)$ by induction. Hence integrating the source from zero gives $w=O(\epsilon)$. It has a continuous limit. Indeed set $s=\lambda r$ in the source integral. On each fixed $0<\lambda\le1$ the evolution converges to that for the limiting coefficients on a finite logarithmic interval by ordinary continuous dependence of the angular flow and its finite derivatives. Dominated convergence uses $\lambda^{j-C\epsilon-1}$, with a spare angular order if necessary. Continuity at the face and the fundamental theorem of calculus supply the ordinary derivative there. This closes the induction. All losses are finite for prescribed $k$, and homogeneity restores the mixed $u$ derivatives.

This proves the first alternative including arbitrarily small control by reducing the initial size. Conversely that alternative precludes (3). The proof uses actual metrics and the weak estimates in the open region, not an assumption of ordinary differentiability of a formal expansion at the twisted face.

## 6. Obstructions in extension charts

We prove the assertions of §1 when $Y_\infty\ne0$. The volume in (6) is $2\sqrt{\det\gamma}\,dr\,du\,d^2\theta$, with uniformly comparable angular measures on compact scale intervals. By the $L^1$ lower bound, Hölder and the scaling of the endomorphisms, the tidal $p$-power integral diverges if $p(1-\zeta)\ge1$. We next show that a change of extension chart cannot hide this divergence when the transverse endpoints are included.

Suppose first that the transverse geodesics in question have endpoints in a $C^1$ Lorentzian extension. Near each endpoint choose a relatively compact coordinate patch with a temporal coordinate and uniformly bounded connection. On the corresponding ray, $l$ is bounded in coordinate norm near the end. Indeed use the energy of the unit normal of the temporal coordinate. The absolute derivative of the logarithm of the energy in that time is bounded, by the geodesic equation and bounded first derivatives of the metric with a uniform spacelike margin. The temporal coordinate remains bounded. The norm of $l$ is comparable to its energy in the patch. The bound and containment in a smaller compact patch hold also for nearby generators up to the face. To see this choose a point of the ray sufficiently close to its endpoint in an interior subpatch. The affine length remaining can be made arbitrarily small with a fixed velocity bound. Use smooth dependence **in the given open side** at this positive value of $r$, then integrate $|l'|\le C|l|^2$ in coordinates to keep the velocity bounded and displacement inside the patch. This works over nearby parameters, including nearby scales if needed. For a compact family of labels use finitely many patches and a common smaller positive length.

All angular coordinate vectors $Y_i$ on those generators are bounded in the extension charts, as is $n$ in (6). Indeed
$$
          \nabla_l Y_i=A^j_i Y_j-\eta_i l,\qquad
                       \nabla_l n=-2\eta^\sharp .
$$
The right sides involve only the angular basis, $l$, and coefficients bounded by $C r^{-\sigma}$ by (7)–(9), with any required small $\sigma$. Gronwall in $r$ proves the uniform bounds on angular subpatches. This also bounds the extension components of $Y_i(r)-Y_i(\lambda r)$ by $C r^{1-\sigma}$. The components of $l(r)-l(\lambda r)$ are $O(r)$ by the geodesic equation. These estimates compare components at two points in the same fixed chart. No uniqueness theorem for extending the geodesic past the face is needed.

Since $\mathcal R$ is obtained by inserting $l,Y_i$ into curvature and raising with $\gamma^{-1}$, its norm is bounded by a constant times the extension coordinate curvature norm. The finite collection of compact subpatches and injectivity of the embedding therefore contradict local $L^p$ curvature for a nontrivial interval of scales. This also rules out, for example, a $C^2$ metric extension containing those endpoints.

For the stronger Hölder obstruction use only the compact set of angular labels on $u=-1$. Write $\ell,Y_i$ for the coordinate components in an extension chart, $\Gamma$ for its Christoffel symbols and $F(r,\theta)$ for the embedding there on this null hypersurface. We have
$$
  (\gamma A)_{ij}
      =g(F)\big(\partial_i\ell+\Gamma(F)(Y_i,\ell),\,Y_j\big).
                                                                         \tag{15}
$$
Angular first derivatives of $\ell,Y_i$ in the chart have size at most $C r^{-\sigma}$. For the former use the first formula above and commutation. For the latter the tangential part of $\nabla_{Y_i}Y_j$ is the intrinsic angular connection, bounded by (8) and the angular estimates on $\gamma$. The remaining components in $l,n$ are constant multiples of the two null second forms, of size $C r^{-\sigma}$ by (8), (9) and the formula for $C$. Subtract the bounded chart connection.

Suppose $\Gamma$ is $C^{0,\alpha}$. Subtract (15) at $r$ and $\lambda r$. Against a compactly supported angular test tensor $P$ in this patch, the absolute value of the paired difference is at most
$$
              C\big(r^\alpha+r^{1-2\sigma}\big)\|P\|_{W^{1,1}} .      \tag{16}
$$
Indeed $\Gamma(F)$ changes by $O(r^\alpha)$ and $g(F)$ by $O(r)$. A change of $Y_j$ multiplying $\partial_i\ell$ costs $O(r^{1-2\sigma})$. For $\partial_i(\ell(r)-\ell(\lambda r))$ integrate by parts once, using the $O(r)$ change of $\ell$ and the just established bounds on the angular derivatives of $Y_j,g(F)$. This proves (16) with ordinary angular measure in a fixed patch. The same bound applies to $A(r)-A(\lambda r)$ with one index raised. The inverse angular metrics are uniformly $C^1$ with change $O(r^{1-\sigma})$ in supremum norm by (8), (9), so the extra product is also $O(r^{1-2\sigma})$.

Take a finite angular partition of unity and test with the difference of the endomorphisms itself, contracting in the round metric. These test tensors have $W^{1,1}$ norms at most $C r^{-\sigma}$ by (8). We obtain
$$
      \|A(r)-A(\lambda r)\|_2^2\le C(r^{\alpha-\sigma}+r^{1-3\sigma}).
$$
Choosing $0<\sigma<\alpha/4$ and $0<\zeta<\alpha/8$ contradicts (3). This proves the second assertion without postulating a bound on second derivatives in the extension or identifying its face coordinates.

## 7. Checks and limitations

* Even flat space allows nonzero angular shift. In (1) take $q=1$, $\gamma=(v-u)^2\sigma$ and $b$ a fixed round rotational Killing field divided by $u$. Rotating the ordinary angular labels by an angle proportional to $\log(-u)$ with the appropriate sign produces exactly this metric. The homothety includes rotation in the inertial coordinates. Here $Z=0$, $H_0=0$ and the face is regular, in agreement with the test. This is why one cannot infer curvature blow-up from a nonzero shift alone.
* For an untwisted face the regularity lemma of OutgoingTwist.md already implies the regular alternative. The present result also treats a twisted face without assuming a smooth double-null lapse there. The formal expansion theorem SR 6.1 alone is not being used to imply differentiability of a remainder.
* The exponent in (3) can be taken as small as specified **before** choosing the size of the data. Neither a uniform $r^{-1}$ lower estimate for a fixed nonzero datum nor divergence of the first power in spacetime follows from (3). There is no claim here about extension in continuous metrics or in all $C^1$ metrics, or about a singular vertex in an asymptotically flat Cauchy development.

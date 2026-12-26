# A linearized vacuum estimate between two regular homothetic cones

This paper proves a finite-loss estimate at **variable backgrounds**. Its application in FiniteTwist.md concerns exceptional finite data, even along sequences with very uneven separations. The main issues are propagation from a characteristic face with no assumed invertibility of the scattering map, and the sign and size of the growth at the opposite face. We use a parallel-frame variation and the null spinor Bianchi system. No bound on the unknown upper derivatives is included on the right of the estimate except for specified traces on the entrance face.

## 1. Statement

Let $u<0<v$ with $r=v-u$, $t=u+v$, $s=t/r$, $y=v/r=(1+s)/2$ and unit angular label $a\in S^2$. Include the faces $y=0,1$, omitting the vertex. Use Cartesian coordinates $(t,ra)$. The dilation is $K=u\partial_u+v\partial_v$. All metric components in Cartesian coordinates have degree zero. Norms on the closed wedge mean the $C^j$ norms at $r=1$ as in CurvatureObstruction.md, equivalently in $(y,a)$ on the slice. For covectors and tensors of other degrees the Cartesian component degrees are fixed. Sphere norms may be computed in fixed regular charts. Denote the flat metric by $m$.

The background is a smooth homogeneous vacuum metric in the gauge
$$
 g=-2q(du\otimes dv+dv\otimes du)
       +\gamma_{AB}(d\theta^A-b^A dv)(d\theta^B-b^B dv),
 \qquad l=q^{-1}\partial_u,\qquad n=\partial_v+b .                   \tag{1}
$$
The background coefficients are close in sufficiently many finite orders to $q=1,\ \gamma=r^2\sigma,\ b=0$. Here $\sigma$ is the unit round metric, and $q$ is the square of the lapse. Assume the following face conditions:
$$
 \begin{array}{ll}
 y=0:& q=1,\quad \partial_v q=0,\quad b=0,\\
 y=1:& b=0,\quad \nabla_n l=0,\quad\nabla_n n=0,\quad
                     \nabla_E n=E/v\quad(E\text{ angular}).
 \end{array}                                                        \tag{2}
$$
These are satisfied by the hypothetical doubly untwisted FG solutions, as checked in FiniteTwist.md. We need not assume closeness of any scattering operator to the identity.

Consider any invariant metric variation $h$, i.e. with degree-zero Cartesian components, satisfying
$$
   h_{uu}=h_{uA}=0,\qquad
   h_{uv}=\partial_v h_{uv}=h_{vA}=h_{vv}=0\quad\text{at }v=0,       \tag{3}
$$
where the first two identities hold everywhere. Define
$$
    S=D\operatorname{Ric}_g h,\qquad \Xi=h(n,n),\qquad
    I_N(h)=\sum_{j=0}^N \|\partial_y^j h|_{y=0}\|_{C^{N-j}(S^2)} .
$$
In $I_N$ take Cartesian components on the unit slice. The scalar $\Xi$ measures the departure from the linearized remaining eikonal equation. No linearized field equation is presumed.

**Theorem.** Given an integer $k\ge2$ there exist an integer $N>k$, a radius $\delta_k>0$ and a constant $C_k$ with the following property. If the background obeys (1)–(2) and $\|g-m\|_{C^N}\le\delta_k$, then
$$
     \|h\|_{C^k}\le C_k
        \big(I_N(h)+\|S\|_{C^N}+\|\Xi\|_{C^N}\big) .                 \tag{4}
$$
It suffices that $g,h$ be $C^{N+6}$. Although we will increase orders several times, there is no circular choice of $N$. The energy exponent determining the number of entrance jets will depend only on an earlier fixed angular order.

We first remove a coordinate mode which would otherwise cause derivative loss in the evolution of the connection. We then prove a closed estimate for the coframe, connection and Weyl variations. Finally we recover the coordinate mode with a single compatibility at the outgoing face.

## 2. Fixing an affine generator

Set $\dot q=-h_{uv}/2$ and choose $X=f\partial_u$ with
$$
                 q f(u,v,a)=\int_{-\infty}^{u}\dot q(w,v,a)\,dw .
$$
This is homogeneous of degree one. At fixed $v$ use $z=v/(v-w)$ to rewrite the integral as $v\int_0^y\dot q(z,a)z^{-2}\,dz$, with the unit-slice notation for degree-zero coefficients. By (3), $\dot q(0)=\partial_y\dot q(0)=0$. Thus $f/r$ is smooth with two zero entrance jets in orders 0 and 1. The formula uses at most two extra derivatives at finite orders. Every finite jet at $y=0$ is controlled by finitely many entrance jets, without any contribution from the interior.

Put $h'=h-\mathcal L_X g$. Directly $(\mathcal L_Xg)_{uv}=-2\partial_u(qf)$ and $(\mathcal L_Xg)_{uu}=(\mathcal L_Xg)_{uA}=0$. Hence
$$
                   h'_{u\mu}=0,\qquad D\operatorname{Ric}_g h'=S.    \tag{5}
$$
The second assertion uses naturality in vacuum, including at the boundary by continuity from the interior. On the entrance face only the angular slots of $h'$ can be nonzero.

Use the auxiliary metrics $g_\epsilon=g+\epsilon h'$ solely for differentiation at zero. For each such metric $g_\epsilon(l,\cdot)=-2dv$, hence $l$ is the same affine null geodesic field. There is no need to keep a second optical coordinate for this variation. Indicate differentiation at zero by a dot.

### Frames with fixed connection along $l$

Work locally on the angular sphere. Use the null frame $(l,n,e_1,e_2)$ for $g$, with $g(l,n)=-2$, the two screen vectors orthonormal and tangent to the spheres, all frame vectors degree zero in Cartesian components. For example take the symmetric positive orthonormalization from a fixed round frame, including the factor $1/r$. Let $\vartheta$ be its coframe and $A^i{}_j$ the matrix of connection one-forms. Frame indices use the fixed null inner product. For $g_\epsilon$ take frames with the same first vector $l$, satisfying
$$
                         A_\epsilon(l)=A(l).                        \tag{6}
$$
This prescription is a linear ODE along $l$ for the frame vectors, starting with the analogous orthonormalized frame for $g_\epsilon$ at the entrance. In particular there $n=\partial_v$ is unchanged. We justify the initialization since $l$ is tangent at the entrance.

In Cartesian coordinates the background and auxiliary connection matrices evaluated on $l$ vanish at $v=0$ in the **coordinate basis**. To see this, in $(u,v,\theta)$ coordinates the first-kind coefficients along $\partial_u$ for both metrics are computed using $g_{\epsilon,u\mu}=-2q(dv)_\mu$. At $v=0$ the only nonzero Christoffel symbols with a lower $u$ are
$$
                 \Gamma^B_{uA}= -\delta^B_A/r .
$$
Indeed the angular block is $r^2$ times a fixed metric, the $vA,vv$ slots vanish identically along the entrance, and $\partial_u q=\mathrm d_a q=0$ there. These are precisely the flat symbols with that lower slot. The frames have degree zero and $l$ is radial at the entrance, so $A(l)=0$ there as well.

On a degree-zero component $\partial_u=(y/r)\partial_y$. The frame ODE in Cartesian components is
$$
   \partial_l e^\epsilon_i
       = A^j{}_i(l)e^\epsilon_j-\Gamma_\epsilon(l)e^\epsilon_i ,
$$
where $\Gamma_\epsilon(l)$ denotes the coordinate connection matrix. Both coefficients on the right vanish at $y=0$, so after multiplication by $qr/y$ this is a regular ODE down to zero. The frames are homogeneous, preserve all inner products by (6), and have $e^\epsilon_l=l$ by affine propagation. Their entrance jets after variation are bounded by finitely many entrance jets of $h$. One derivative loss from division by $y$ suffices, since $F/y=\int_0^1 F'(\tau y)\,d\tau$ for a vanishing component. On overlaps the frames transform by the same rotations as the original round frames, independently of $\epsilon$ and $y$, by uniqueness of the ODE. Indeed $l$ differentiates at fixed angular label, so $l(R(a))=0$ for the transition rotation $R(a)$. The transformed frame solves the same ODE and initial condition on the common patch. In particular $\dot A$ is tensorial with respect to these changes. One may count two derivatives for $f/r$, one for the Lie derivative, two for connection and division by $y$ in the frame equation, and one for the varied connection. The variation of Weyl itself requires just two derivatives of the changed metric and the varied frame. Thus the stated $N+6$ orders suffice for $N$ ordinary orders of these auxiliary unknowns.

### The transport rows

Let $D=(\dot\vartheta,\dot A)$ in Cartesian coordinate slots, of degrees $0,-1$ respectively. Use $W$ for the variation of the **frame components** of Weyl curvature, of degree $-2$. Cartan's equations give
$$
 \begin{aligned}
      \mathcal L_l\vartheta_\epsilon
          &=-A_\epsilon(l)\vartheta_\epsilon+A_\epsilon\,\vartheta_\epsilon(l),\\
      \mathcal L_l A_\epsilon
          &=i_l\mathcal F_\epsilon+d(A_\epsilon(l))
                                        -[A_\epsilon(l),A_\epsilon],
 \end{aligned}
$$
where $\mathcal F_\epsilon$ is the curvature two-form and $\vartheta_\epsilon(l)$ is constant. Varying (6) kills the differentiated connection term on the right. Algebraic curvature decomposition shows that $i_l\dot{\mathcal F}$ is linear in $W,D,S$ with smooth background coefficients. The Cartesian Lie derivatives have only zeroth-order terms in addition to the directional derivatives, since $l$ is fixed. Thus the equations at $r=1$ take the form
$$
                       y \partial_y D=C_1 D+C_2 W+C_3 S.            \tag{7}
$$
Here and in subsequent displays the $C_i$ stand for smooth matrix coefficients bounded in each used finite order by finitely many background bounds. The homogeneity terms from differentiating powers of $r$ are included in them. No derivative of $D$ occurs on the right. The entrance Taylor coefficients of $(D,W)$ up to any prescribed finite order are bounded by the corresponding higher finite jets of $h$ by the preceding regular ODE and the differentiation formulas for connection and curvature.

## 3. Weyl rows and their leading coefficient

We record the principal and zeroth-order information needed for the estimates, including the exceptional coefficient at $y=1$. Use the usual local two-spinor representation of the complex self-dual Weyl tensor. Only its pointwise algebra and the contracted Bianchi identity enter. One can use a dyad on each of the regular patches above, so this argument does not need a chosen global spin frame.

In more detail, identify complexified tangent vectors locally with products of an unprimed and a primed spinor via a dyad $(o,\iota)$ and its conjugate, taking
$$
   (00',11',01',10')=(l,n,m_1,\bar m_1),\qquad m_1=e_1+i e_2 .
$$
The spinor alternating forms give the null inner product up to the common normalization $g(l,n)=-2,\ g(m_1,\bar m_1)=2$. In this identification the self-dual Weyl components have the form $\Psi_{ABCD}\epsilon_{A'B'}\epsilon_{C'D'}$ up to constant normalization, with $\Psi$ totally symmetric. This follows from the alternating-pair symmetries and removal of the traces on self-dual two-forms. The divergence acts on the first unprimed slot as $\nabla^{AA'}\Psi_{ABCD}$, since the alternating forms are parallel. By the contracted Bianchi identity it is a fixed linear contraction of the derivative of Ricci, including the scalar-curvature trace. At the vacuum background its variation on the source side uses only $\nabla S$. Variations of the frame and connection acting on the background Weyl field are linear in $D$ with no differentiated variation. These observations also follow from differentiating $\operatorname{div}\operatorname{Weyl}$ and projecting the second curvature pair onto its self-dual part.

Write $\omega_j$ for the component of $\dot\Psi$ with $j$ occurrences of $\iota$, $0\le j\le4$. This is an invertible fixed real-linear description of $W$. For $j=0,\ldots,3$, raising the two spinor indices by the alternating forms gives the pairs of principal parts
$$
     n\omega_j-m_1\omega_{j+1},\qquad
     l\omega_{j+1}-\bar m_1\omega_j.                                 \tag{8}
$$
For example the first row with three free indices $000$ uses $\nabla_{11'}\Psi_{0000}-\nabla_{01'}\Psi_{1000}$. We have used the same dyad conventions in the varying frames. All remaining terms are linear combinations of $\omega,D$ and $\nabla S$ with background coefficients.

For precision the unvaried first covariant row with free slots $000$ has left side
$$
    n\Psi_0-m_1\Psi_1+(-4a_n+c_{m_1})\Psi_0
                  +(-4b_n+2a_{m_1})\Psi_1+3b_{m_1}\Psi_2 ,
$$
where $a,b,c$ are the spin connection coefficients specified below. In the subtracted derivative the $\iota$ slot contributes $-c_{m_1}\Psi_0+a_{m_1}\Psi_1$ and the remaining three slots contribute $-3a_{m_1}\Psi_1-3b_{m_1}\Psi_2$. Varying gives this displayed operator on $\omega$, plus $\dot n\Psi_0-\dot m_1\Psi_1$ and the variations of the three algebraic coefficients times the original Weyl slots. Since $\dot e_i=-(\dot\vartheta^j(e_i))e_j$ and $\delta(A(V))=\dot A(V)+A(\dot V)$, those five additional terms are zeroth order in $D$. The right side is the same constant frame projection of the covariant derivative of the linearized Schouten tensor $\tfrac12(S-\operatorname{tr}_g(S)g/6)$ as for the full Cotton source, with the background Schouten tensor zero. This computation uses the covariant Bianchi identity also off vacuum for the auxiliary variation.

Take the first equation for $j=0$, the sum of the two equations with a common differentiated component for each intermediate row, and the second for $j=3$. At $r=1$, on homogeneous components of degree $-2$ the time coefficients of $n,l$ are $1-y,y/q$ respectively, and the remaining time-independent homogeneity terms are zeroth order. Hence the time matrix of the five rows is
$$
            \operatorname{diag}(1-y,\ c,c,c,\ y/q),
                      \qquad c=1-y+y/q .                            \tag{9}
$$
The angular matrices are Hermitian, since the off-diagonal coefficients in (8) are conjugate and the diagonal angular transports are real. The transport rows (7) can be adjoined as a diagonal block. Only the chosen equations will be used. No converse to this symmetric system is needed.

For the outgoing part, work at $v=1$ with $x=-u/v=(1-y)/y$, using the corresponding components at $v=1$. The change from $r=1$ is regular for $1/2\le y\le1$. The frame is parallel in the direction $n$ at $x=0$. For the screen vectors, there $[n,e_A]=-e_A/v$ by homogeneity and $b=0$ as a field on that face, so the assertion follows from (2). The other vectors are covered directly by (2).

There is a specific zeroth-order correction in the first row of (8). In the spin connection write
$$
       \nabla_V o=a_V o+b_V\iota,\qquad
       \nabla_V\iota=c_V o-a_V\iota .
$$
In the covariant first row the coefficient on $\omega_0$ in addition to its ordinary derivative is $-4a_n+c_{m_1}$. Indeed the first derivative has four $o$ slots, and the subtracted derivative of the component with one $\iota$ has a contribution from the change of that slot to $o$. At $x=0$, $a_n=0$ by parallelism and $c_{m_1}=1/v$ since it is the $m_1$ coefficient of $\nabla_{m_1} n$ in (2). Finally, at $v=1$ the vector $n$ acts on degree $-2$ components as $-x\partial_x-2+b^A\partial_A$, and $l=-q^{-1}\partial_x$ on this representative. Thus after reversing the signs of the evolution rows, the first equation has the form
$$
      x\partial_x\alpha+\alpha=
          xB^A\partial_A\alpha+x C\alpha
              +P^A\partial_A U+Q U+F_0,                             \tag{10}
$$
where $\alpha=\omega_0$, $U=(\omega_1,\ldots,\omega_4,D)$, and $F_0$ is controlled by $S,\nabla S$. The coefficients $B^A$ are real because $b^A=O(x)$, and $C$ can be complex. The time matrix on $U$ is smooth and uniformly positive (for (7) use its equivalent $l$ transport at $v=1$), with **no** $\partial_x\alpha$ in those rows. The combined angular matrices remain Hermitian. The coefficient $+1$ in (10) comes from $-2+1$ before reversing signs. A general singular Gronwall bound without this coefficient would not give the estimate below.

## 4. Transport and energy from the entrance

All estimates below use a fixed angular measure and Sobolev orders in a finite atlas. Equivalently use the sum of local energies with squared cutoffs summing to one on the sphere. Covariant Sobolev norms and these sums are uniformly comparable, since the frame changes are fixed rotations and their derivatives up to the indicated order are bounded. Integration by parts is on the closed sphere, with cutoff and measure derivatives of lower order in the energy calculation. Write $\|\cdot\|_j$ for angular $H^j$.

Choose a large but fixed angular order $m_*$ as a function of the final $k$, for example $m_*=4k+40$. Work first in $0<y\le1/2$. Write $Z=(\omega,D)$ and write the system as
$$
           A^0 Z_y + A^A\partial_A Z = C Z + F .                   \tag{11}
$$
Here $F$ uses at most one derivative of $S$, after expressing derivatives homogeneously. The time matrix is (9) together with $yI$ in the transport rows. For any field solving this linear system with any right side $F$, let $E(y)$ be the sum of angular $L^2$ pairings of derivatives through order $m_*$ with $A^0$ times themselves. Then
$$
 c_0 y\|Z\|_{m_*}^2\le E\le C_0\|Z\|_{m_*}^2,\qquad
                   E'\le C_* E/y+C_*\|F\|_{m_*}^2 .                \tag{12}
$$
Indeed integrate the principal angular terms by parts using Hermitian symmetry and take real parts. Angular commutation with a time coefficient costs derivatives of $Z_y$ up to order $m_*-1$. In a row with a vanishing time coefficient the coefficient and its angular derivatives have a factor $y$. Thus in every row (11) bounds the resulting commutators by $C(\|Z\|_{m_*}+\|F\|_{m_*-1})$. All other commutators, spatial coefficient derivatives, cutoff terms and $(A^0)_y$ cost at most the same orders. Cauchy–Schwarz and the lower bound on $E$ prove (12). The constant $C_*$ needs only $m_*+O(1)$ background derivatives. Fix a uniform upper bound for it now on a small ball at these orders.

Choose an integer $L>C_*+m_*+10$. Subtract the degree $L$ Taylor polynomial in $y$ of $Z$ at zero, on each regular patch. Frame transitions for the varied coframe, connection and curvature are independent of $y$, so these are components of a global polynomial section in the fixed bundles. Denote the remainders by $\widetilde Z$ and the new right side by $\widetilde F$. For some fixed sufficiently large $N$ let
$$
                        \mathcal B=I_N(h)+\|S\|_{C^N}
                                               +\|\Xi\|_{C^N}.
$$
The Taylor coefficients and their required angular derivatives are bounded by $C\mathcal B$ by §2. The source $\widetilde F$ is $O_{H^{m_*}}(\mathcal B y^L)$, since its jets below $L$ vanish by the equation and its derivatives through $L$ are bounded using only the original source and the subtracted polynomial with the background coefficients. This uses no estimate on derivatives of the unknown in the interior. For example one can take $N$ larger than $2L+2m_*+50$, after fixing $L$.

The energy of $\widetilde Z$ multiplied by $y^{-C_*}$ tends to zero by its vanishing Taylor jet and finite regularity. Integrate (12) with this factor from zero to obtain
$$
             \widetilde E(y)\le C\mathcal B^2 y^{2L+1},\qquad
                    \|\widetilde Z(y)\|_{m_*}\le C\mathcal B y^L .  \tag{13}
$$
The system yields the same bound with $y^{L-j}$ in $H^{m_*-j}$ for $j$ time derivatives through $k+6$. Indeed inversion of $A^0$ costs at most $C/y$, its $i$-th derivative costs at most $C_i y^{-1-i}$ and the source has the corresponding Taylor bounds. This proves uniform control of $Z$ up to the middle band, including an angular bound through $m_*$ at $y=1/2$.

## 5. Control at the other end

Use the system of §3 in $0<x\le1$, $v=1$. Its angular energy at the same order has the form
$$
                 E(x)=x\|\alpha\|_{m_*}^2+E_U,\qquad
                           E_U\asymp\|U\|_{m_*}^2 ,
$$
using for $\|\alpha\|_{m_*}$ the fixed sum of patch norms above. We have the lower differential bound
$$
           E'\ge -E/x-Cx^{-1/2}(E+\mathcal B^2).                    \tag{14}
$$
To see the sharp first term, differentiating the coefficient $x$ gives $+\|\alpha\|_{m_*}^2$, while (10) contributes $-2\|\alpha\|_{m_*}^2$. The other pure $\alpha$ terms cost $O(x)\|\alpha\|_{m_*}^2$. This follows from the factors $x$ in (10), including on all purely angular commutators. The time coefficient $x$ itself has no angular commutator. After the Hermitian integration by parts the off-diagonal terms and the other rows cost at most
$$
        C\left(\|\alpha\|_{m_*}\|U\|_{m_*}+\|U\|_{m_*}^2+
                      \mathcal B(\|\alpha\|_{m_*}+\|U\|_{m_*})\right).
$$
For commutators of the nondegenerate time block use
$\|U_x\|_{m_*-1}\le C(\|\alpha\|_{m_*}+\|U\|_{m_*}+\mathcal B)$.
They pair only with $U$. The same grouping holds for cutoff terms because the only angular principal coefficient from $\alpha$ to itself has the factor $x$. This proves (14).

Multiplying by $x$ and applying backward Gronwall with the integrable coefficient $Cx^{-1/2}$ gives $E(x)\le C\mathcal B^2/x$. Consequently
$$
        \|\alpha\|_{m_*}\le C\mathcal B/x,\qquad
        \|U\|_{m_*}\le C\mathcal B x^{-1/2}.                        \tag{15}
$$
It is important that the nondegenerate components have an integrable bound.

Set $a_*=x\alpha$. By the assumed regularity of the individual variation, $a_*(0)=0$ without any prior uniform estimate. Equation (10) is now a regular transport equation
$$
   (\partial_x-B^A\partial_A)a_*
                 =C a_*+ P^A\partial_A U+Q U+F_0 .
$$
For this transport equation and all its differentiated versions use the same sum of local cutoff energies as above. On overlaps the spin-two component changes by a unit scalar $r(a)$ independent of $x$, so neither multiplication by $x$ nor $\partial_x$ changes this bundle identification. Derivatives of $r$ in $B^A\partial_A$ contribute only smooth bounded zeroth-order coefficients. Equivalently fix a connection on this bundle, absorbing its local coefficients in $C$. Commuting $j'$ angular derivatives past the transport field costs sums of $\partial^\ell B$ times derivatives of the unknown through $j'-\ell+1$ for $1\le\ell\le j'$, together with lower-order fixed-frame terms. A derivative on a cutoff gives just its derivative times $B$ times a differentiated unknown of order at most $j'$. Integration by parts thus bounds the derivative of the norm by a constant times that norm plus the source norm. No derivative in $x$ of the transition functions appears.

Integrate from zero with (15). The ordinary angular $H^{m_*-1}$ transport estimate gives $\|a_*\|_{m_*-1}\le C\mathcal B\sqrt{x}$. Thus $\alpha$ too is integrable at this order. Integrate the equation for $U_x$ from $1$ to $x$ at order $m_*-2$. The preceding integrable estimates give $\|U\|_{m_*-2}\le C\mathcal B$ uniformly. Apply the transport estimate for $a_*$ again at order $m_*-3$. This gives $\|a_*\|_{m_*-3}\le C\mathcal B x$ and hence
$$
                     \|\alpha,U\|_{m_*-3}\le C\mathcal B .          \tag{16}
$$

For higher regularity first use the nondegenerate equations to estimate $\partial_x^j U$ from the bounds through $j-1$, losing one angular order. Then differentiate (10) $j$ times. For $w=\partial_x^j\alpha$ the equation is
$$
       x(\partial_x-B^A\partial_A)w+(j+1)w=x Cw+R_j .
$$
Here $R_j$ uses $\partial_x^j U$ through one angular derivative, lower time derivatives of the two fields through one angular derivative, and differentiated sources. Multiplying the unknown by $x^{j+1}$ yields an equation with zero initial value and source $x^j R_j$. An ordinary transport estimate therefore bounds $w$ uniformly, with one more angular derivative loss. Explicitly, from $m_0=m_*-3$ use $m_j=m_*-3-2j$ on all $\partial_x^j$ unknowns. The nondegenerate step gives $U$ at order $m_{j-1}-1$, leaving $m_j$ for the differentiated $P^A\partial_A U$. The other commutators in $R_j$ use no more. Thus $m_{k+6}=2k+25$, enough for the stated orders including the Sobolev embedding on the sphere. Equations (13)–(16) thus control $D$ and the curvature variation. In particular $h'$ is bounded by $C\mathcal B$ through $C^{k+4}$, by expressing the metric in the varied coframes with constant frame inner products.

## 6. Restoring the optical coordinate

It remains to recover $f$ without using the unknown $\dot q$ in the interior. We have
$$
          (\mathcal L_{f\partial_u}g)(n,n)=-4q\, n f .
$$
Indeed $(\mathcal L_{\partial_u} g)(n,n)=0$ since $[\partial_u,n]$ is angular. Hence
$$
                        n f=(h'(n,n)-\Xi)/(4q)=:R .                \tag{17}
$$
On the incoming half use $u=-1$, where $n$ is $\partial_v+b^A\partial_A$. The initial value of $f$ is zero, so ordinary smooth transport controls it on that half. On the outgoing half at $v=1$, put $F=f|_{v=1}$ using $x=-u/v$. By degree one, (17) reads
$$
                  F-x(\partial_x-(b^A/x)\partial_A)F=R .
$$
The angular velocity is regular since $b=0$ at $x=0$. Straighten the transport by the smooth sphere flow from $x=1$. In the transported coordinates $F-xF'=R$, dropping tildes. Thus $F'(1)$ is bounded by the known value $F(1)$ and $R(1)$. Since $F$ is individually smooth, $R'(0)=0$ and
$$
                    F''(x)=-R'(x)/x
                           =-\int_0^1 R''(\tau x)\,d\tau .
$$
In detail $h'$ through $C^{k+4}$ gives $R$ at that order, including the change by the fixed background flow. For $F$ and its first derivative integrate from $1$ after at most $k+2$ angular derivatives. For two or more $x$ derivatives differentiate the integral directly. This gives $C^{k+2}$ on $F$ and $C^{k+1}$ on $\mathcal L_Xg$, with room for the required $C^k$ estimate. In particular the resonant $x\log x$ term cannot occur. Homogeneity gives all the remaining mixed derivatives, and adding $\mathcal L_Xg$ to $h'$ proves (4).

The estimate is for actually regular variations on a closed wedge. Smoothness is used at the upper end to impose the zero constants for the transport of $x\alpha$ and its differentiated versions, and the compatibility for (17). It would be invalid to conclude these just from a formal expansion or a possibly twisted outgoing cone.

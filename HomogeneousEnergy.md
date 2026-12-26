# Small homogeneous spacelike data up to a vacuum similarity cone

**Paper estimate and continuation proof.** We prove directly the part of [Shlapentokh-Rothman, arXiv:2205.11715v2, Theorem 6.3](https://arxiv.org/abs/2205.11715v2) used in the singularity argument of GenericConeSingularity.md. The solution is estimated on its open side. The cone need not be smooth in the optical gauge, and the homothety need not be null there. Unlike the incoming construction in HomogeneousEntrance.md there is no expansion prescribed at this end.

The point of the energy is the distinction between the extreme tidal component and all the other components. A change of the extreme unknown by a square root of the lapse factor avoids a singular commutator with angularly varying lapse. Three of the four Bianchi pairs receive an additional weight. At the highest angular order the trace of one shape needs a separate estimate, using Codazzi for its trace-free part. In particular the proof does not assume uniform upper and lower bounds for the optical lapse at the cone.

## 1. The problem and norms

Use coordinates $u<0$, $v>0$, $x=v/(-u)$, angular labels on $S^2$ with fixed round metric $\sigma$. Use the homogeneous metric
$$
       g=-4q\,du\,dv+\gamma_{AB}(d\theta^A-b^Adu)(d\theta^B-b^Bdu),
            \quad q=e^{2f}>0,\qquad g_{uv}=-2q .                     \tag{1}
$$
Under $(u,v)\mapsto(\lambda u,\lambda v)$ it pulls back to $\lambda^2 g$. The degrees of $q,b,\gamma$ are $0,-1,2$. We consider smooth vacuum solutions given in a collar of a fixed section $x=x_0>0$, with the indicated gauge. The flat coefficients on $u=-1$ are $q=1$, $b=0$, $\gamma=(1+x)^2\sigma$. All norms below are at $u=-1$, using $x$ and angular labels there. The initial smallness $\epsilon$ can be taken as a fixed sufficiently high finite $C^k$ norm of the errors with respect to flat on the section, including the derivatives in $x$ through order two, with the remaining derivatives angular. Equivalently take a small collar norm. The constants can depend on $x_0$ and the orders.

**Theorem.** For each finite $k_0$ and every sufficiently small $d>0$, after taking $k$ sufficiently large and $\epsilon$ sufficiently small, the solution continues as a smooth homogeneous vacuum metric (1) throughout $0<x\le x_0$. Put
$$
 \begin{split}
 \ell&=q^{-1}\partial_v,\quad n=\partial_u+b,\quad
 J=\tfrac1{2q}\gamma^{-1}\partial_v\gamma,\quad
 C=-I+xqJ+\tfrac12\gamma^{-1}\mathcal L_b\gamma,\\
 \eta&=d_\theta f-\tfrac1{4q}\gamma(\partial_v b,\cdot),\qquad
 \bar\eta=2d_\theta f-\eta,\qquad \psi=n f .
 \end{split}                                                        \tag{2}
$$
Here $C$ is written at $u=-1$. With $*$ for flat values and norms $C^{k_0}$ angular,
$$
 \begin{aligned}
 |\gamma-\gamma_*|+|b|+|\eta|+|\psi|+|C-C_*|&\le C_0\epsilon,\\
 |q^{\pm1}-1|+|f|+|\bar\eta|+|J-J_*|&\le C_0\epsilon x^{-d},\\
 |\partial_v\eta|+|\partial_v\psi|+
             |x\partial_v(qJ-J_*)|&\le C_0\epsilon x^{-d}.             \tag{3}
 \end{aligned}
$$
The bounds also hold with any prescribed finite number of further conormal derivatives $x\partial_x$ allowing the same arbitrarily small positive loss on error terms, by increasing the input order and taking the initial loss smaller. In particular this implies exactly the estimates (10) needed in OutgoingTwist.md and §2 of AffineConeExit.md. We prove the incoming-direction version. Replacing $(u,v)$ by $(-v,-u)$ and using the other direction for transporting angles gives the outgoing one.

We can assume $x_0\le1/4$ in the estimates. On any fixed compact interval of positive $x$ the assertion for small perturbations is regular spacelike Cauchy stability about the flat metric. The sections have induced metric $4x q\,du^2$ plus the angular square. For clarity, solve in wave coordinates on a slightly larger compact annulus of $-u$ and then solve for the optical coordinates and transported angles from the initial section with the original values and null branches. Continuity of solutions and the inverse function theorem preserve the regular chart on a smaller annulus and a fixed short interval. Cover a compact range of ratios by finitely many such steps with a uniform flat margin. Homogeneity and spacelike Cauchy uniqueness identify overlapping rescaled solutions. Equivalently use the coordinate expressions on a compact quotient in the logarithm of $-u$ for the scale-independent equations. The local continuation argument at a potential positive endpoint is given in §7.

Use a screen orthonormal frame $e_1,e_2$, homogeneous of vector degree $-1$ under push-forward comparison, in the sense $[u\partial_u+v\partial_v,e_A]=-e_A$. Its angular components have degree $-1$. Initialize it on $x=x_0$ by the positive square-root isometry from the round frames, and transport it by vanishing screen rotation along $\ell$. Local frames on a fixed finite round cover suffice. Their rotations on overlaps are the initial round rotations independent of $x$. Norms of components below are angular $H^N$ for a fixed sufficiently large $N$, denoted by $\|\cdot\|_N$. Use a partition on charts with fixed smaller domains, or the induced fixed reference sphere connection on the corresponding rotation bundles. In particular angular product estimates apply with fixed constants. All bounds are for errors from the flat solution in these same frames.

## 2. Connection system

With $J_{AB},C_{AB}$ now orthonormal components, the full connection is
$$
 \begin{array}{lll}
 \nabla_\ell\ell=0,&\nabla_\ell n=2\bar\eta^\sharp,&
                         \nabla_\ell e_A=\bar\eta_A\ell,\\
 \nabla_n n=2\psi n,&\nabla_n\ell=2\eta^\sharp-2\psi\ell,&
                         \nabla_n e_A=\tau_A{}^B e_B+\eta_A n,\\
 \nabla_A\ell=J_A{}^B e_B-\eta_A\ell,&
 \nabla_A n=C_A{}^B e_B+\eta_A n,&
 \nabla_A e_B=G_{AB}{}^D e_D+\tfrac12 C_{AB}\ell+\tfrac12 J_{AB}n .
 \end{array}                                                       \tag{4}
$$
The screen rotations $\tau,G_A$ are skew. These formulas follow from Koszul, $\langle\ell,n\rangle=-2$ and the chosen transport, as also follows from OutgoingTwist.md §3 by dividing its unscaled $l$ by $q$. Thus
$$
 \begin{split}
 [\ell,n]&=2(\bar\eta-\eta)^\sharp+2\psi\ell,\qquad
 [\ell,e_A]=-J_A{}^B e_B+(\bar\eta_A+\eta_A)\ell,\\
 [n,e_A]&=(\tau_A{}^B-C_A{}^B)e_B .
 \end{split}                                                        \tag{5}
$$
All the connection components in (4) have degree $-1$. For a scalar component of degree $-j$, $n$ acts at $u=-1$ as $x\partial_x+b+j$ while $\ell=q^{-1}\partial_x$. The angular vector in $b$ acts by differentiation when written on the left of a function.

We record the precise evolution structure used for estimates. Let $W_0,\ldots,W_4$ be the five complex Weyl components in order from the twice-$\ell$ tidal part to the twice-$n$ one, defined in §3. Their degrees are $-2$.

* Write $e_A=E_A^i\partial_{\theta^i}$. By (5),
$$
   \partial_x E_A^i=-qJ_A{}^B E_B^i,\qquad
   \partial_x b=2q(\bar\eta-\eta)^\sharp,\qquad
   (x\partial_x+b)f=\psi .                                         \tag{6}
$$
The metric and inverse are recovered from the screen vectors. Also $e_A f=(\eta_A+\bar\eta_A)/2$. This identity will save a derivative in an angular commutator.
* The $\ell$ Riccati equation is $\ell J=-J^2+\mathbf R_\ell$, with $\mathbf R_\ell$ the signed $W_0$ matrix. For each of $\eta,\psi,\tau,G$, the $\ell$ derivative is a sum of terms **linear in $W_1,W_2$ and their conjugates**, and fixed quadratic polynomials in the connection entries of (4). In particular it contains no $W_0$ and no differentiated connection coefficient. To verify this, the $\ell$ component of $R(\ell,e_A)\ell$ is $-\ell\eta_A+J_A{}^B(\bar\eta_B-\eta_B)$ by (4)–(5). The $n$ component of $R(\ell,n)n$ gives $2\ell\psi$ plus quadratic terms, since $\nabla_\ell n$ is purely angular. For the rotations use the screen components of $R(\ell,n)e_B$ and $R(\ell,e_A)e_B$. In the term differentiating $\nabla_\ell e_B=\bar\eta_B\ell$ the derivative of $\bar\eta_B$ disappears on projection. The brackets introduce only (5). The indicated curvature components have the stated types by the number of each null index. This proves the assertion including the absence of derivative loss.
* With $\Theta=\operatorname{tr}C$, the exact equations for $\Theta$ and $\bar\eta$ are
$$
 \begin{split}
       n\Theta&=2\psi\Theta-\operatorname{tr}(C^2),\\
    \mathcal L_n\bar\eta&=\operatorname{div} C-d_\theta\Theta+\Theta\eta .
 \end{split}                                                        \tag{7}
$$
The Lie derivative is on the horizontal one-form, using angular vectors and their brackets. The first is Raychaudhuri. For the second use the $n$ equation for $\eta$ in (7) of OutgoingTwist.md and $\bar\eta=2d_\theta f-\eta$. It also follows by interchanging the two null directions in the unscaled torsion equation. The angular Codazzi identity gives
$$
       \operatorname{div} C-d_\theta\Theta
             =\text{a fixed linear contraction of } W_3,\overline W_3
                           +C\eta-\Theta\eta                         \tag{8}
$$
where the sign of the curvature contraction depends on the chosen index order. Indeed the traced tangential projection of $R(e_B,e_A)n$ is $(\operatorname{div}C-d_\theta\Theta)_A+\Theta\eta_A-(C\eta)_A$. Thus the right hand side of the second equation of (7) has no derivative loss. On components the left hand side is
$(x\partial_x+b+1)\bar\eta_A-(\tau_A{}^B-C_A{}^B)\bar\eta_B$.
The order-one contribution from $I+C$ is $O(x)$ at flat space.


## 3. Four pairs of angular equations

Here is a specification by the standard two-spinor identity for vacuum Bianchi, including the coefficients relevant to singular orders. All complex components can be used locally. Put $m=e_1+i e_2$, and write $\ell=o\bar o,\ n=\iota\bar\iota,\ m=o\bar\iota$ in a normalized spin dyad, with metric pairing $-2\varepsilon_{AB}\bar\varepsilon_{A'B'}$. Let $\Psi$ be its symmetric vacuum Weyl spinor and $W_j$ its value with $j$ copies of $\iota$ and $4-j$ copies of $o$. These are the components in the algebraic decomposition
$$
 R_{AA'BB'CC'DD'}=
     \Psi_{ABCD}\bar\varepsilon_{A'B'}\bar\varepsilon_{C'D'}
       +\bar\Psi_{A'B'C'D'}\varepsilon_{AB}\varepsilon_{CD}
$$
up to an overall constant or curvature sign. This follows by splitting both two-form pairs into the symmetric and conjugate symmetric summands. Ricci zero removes the mixed part and the traces, leaving symmetric four-index spinors. Divergence zero gives $\nabla^{AA'}\Psi_{ABCD}=0$ by taking the self-dual projection on the other pair. Only the algebraic local spin frame and this contracted identity are used.

For a vector $X$ write
$$
 \nabla_X o=a_X o+c_X\iota,\qquad
 \nabla_X\iota=b_X o-a_X\iota ,
$$
using subscripts to distinguish $b_X$ from the shift. For real $X$ this gives
$$
 \nabla_X\ell=2\operatorname{Re}a_X\,\ell+c_X\bar m+\overline{c_X}m,
 \qquad
 \nabla_X n=-2\operatorname{Re}a_X\,n+b_X m+\overline{b_X}\bar m .
$$
Extend the coefficients complex linearly. In particular
$$
 a_\ell=c_\ell=b_n=0,\quad b_m=\Theta/2,\quad c_{\bar m}=\operatorname{tr}J/2 .
$$
The terms $b_{\bar m},c_m$ are components of the trace-free parts of $C,J$, respectively, and $a_n$ is made of $\psi,\tau$. Also $b_\ell,c_n$ are components of $\bar\eta,\eta$ and $a_A$ uses $G_A,\eta_A$. Write
$$
 (\nabla_X\Psi)_j=XW_j-(4-2j)a_X W_j-(4-j)c_X W_{j+1}-j b_X W_{j-1}.
$$
The two contractions for $0\le j\le3$ are
$(\nabla_n\Psi)_j=(\nabla_m\Psi)_{j+1}$ and
$(\nabla_\ell\Psi)_{j+1}=(\nabla_{\bar m}\Psi)_j$.
Thus
$$
 \begin{split}
 (x\partial_x+b+\lambda_j)W_j
 &=m W_{j+1}+A_j W_j+
             [(4-j)c_n-(2-2j)a_m] W_{j+1}-(3-j)c_m W_{j+2},\\
 \partial_x W_{j+1}
 &=q\left[\bar m W_j+
       ((j+1)b_\ell-(4-2j)a_{\bar m})W_j
            -(4-j)c_{\bar m}W_{j+1}-j b_{\bar m}W_{j-1}\right],\\
 \lambda_j&=2-\frac{j+1}{1+x},\qquad
 A_j=(4-2j)a_n-(j+1)(\Theta-\Theta_*)/2 .
 \end{split}                                                        \tag{9}
$$
An out-of-range component has zero multiplier. In particular $A_j$ need not be estimated using the full transverse shape $J$. The two principal angular differentiations cancel after real pairing and angular integration by parts, with errors from differentiating their coefficients.

## 4. Bootstrap and the curvature estimate

Fix $0<a<1/200$ sufficiently small for the requested power losses. In estimates $a$ without subscript denotes this exponent. Let
$$
 \mathcal B(x)=\|(E-E_*,b,\eta,\psi,\tau,G-G_*)(x)\|_N ,
$$
where $\tau_*=0$ in the flat transport. Use a small bootstrap number $\mu$ independent of the initial size $\epsilon$, and assume
$$
 \begin{aligned}
 \mathcal B+\|C-C_*\|_N&\le\mu,\qquad
 \|J-J_*\|_N\le\mu x^{-4a},\qquad
 \|\bar\eta\|_N\le\mu x^{-12a},\\
 \|f\|_N&\le\mu x^{-a/4},\qquad
 \|f\|_\infty\le\mu(1+|\log x|).
 \end{aligned}                                                       \tag{10}
$$
Here $C_*=-I/(1+x)$ and $J_*=I/(1+x)$. The hypotheses start strictly by choosing the data small. With $\mu$ sufficiently small depending on $N,a$, angular composition gives
$$
 \|q^{\pm1}\|_N+\|q^{\pm1/2}\|_N\le C x^{-a},\qquad
             \|q-1\|_N\le C x^{-a/2}\|f\|_N .                       \tag{11}
$$
For example differentiate the exponential using the supremum bound for its undifferentiated factor, and product interpolation between $L^\infty$ and $H^N$ for all differentiated factors. This costs at most a fixed polynomial in $1+\|f\|_\infty$ times $\|f\|_N$. The factor $x^{-2\mu}$ and these logarithms fit inside the indicated loss.

Change the first unknown to $U=\sqrt q\,W_0$. In the $j=0$ first equation of (9) the principal right side becomes $\sqrt q\,m W_1$ and $A_0$ is replaced by $A_0+\psi$ since $n f=\psi$. In the paired equation the principal right side is $\sqrt q\,\bar m U$ with the extra zeroth-order coefficient $-\sqrt q\,(\bar m f)U$. Its highest derivatives are controlled by the identity at (6). Thus one does not have to commute $N$ angular derivatives through a weight $q$ on the most singular component or to bound $x\partial_x f$ uniformly.

Take $\lambda=1-20a$ and define the square energy
$$
 \begin{split}
 \mathcal E(x)=x\|U\|_N^2+\|W_1\|_N^2
 +\sum_{j=1}^3 x^{-\lambda}
  \sum_{i=0}^N\int_{S^2}
    \big(xq |D^i W_j|^2+|D^i W_{j+1}|^2\big)\,dA_\sigma .             \tag{12}
 \end{split}
$$
Here $D$ is the fixed reference connection on angular and rotation bundles. Taking it from the round frames changes (9) in angular slots by bounded fixed connection multiples of $E$ times the same field without an angular derivative. In the $b$ slots it adds coefficients controlled by $b$. Equivalently localize with a finite partition whose squares sum to one, differentiating in the fixed charts with all lower orders included. Derivatives of localization weights on an angular pairing cost terms of the same type as derivatives of the principal angular coefficients, and on a $b$ transport cost $O(\mu)$. The rotations on overlaps are independent of $x$.

Set $Q=\mathcal E^{1/2}$. In particular
$$
    \|U\|_N\le x^{-1/2}Q,\qquad \|W_1\|_N\le Q,\qquad
         \|W_j\|_N\le x^{\lambda/2}Q\quad (2\le j\le4).
$$
We claim
$$
       -x\mathcal E'\le (1+C_N\mu+C_{N,a}x^{a})\mathcal E.           \tag{13}
$$
Commute $0$ through $N$ angular derivatives. For the first pair use the changed variables just given. For the last three pairs commute the first equation in (9) **before** multiplying by $q$, and multiply its pairing by $q$ to cancel the principal derivatives in the second. On its time coefficient $xq$ the differentiated energy and angular drift combine to give $x\partial_x q+b(q)=2\psi q$. This is the only combination involving a time derivative of the lapse. The leading coefficient in $-x\mathcal E'$ on the first $x\|U\|^2$ term is $2\lambda_0-1\le1+2x$. The $A_0+\psi$ term and the $b$ term, including their commutators, cost $C_N\mu\mathcal E$ by (10). There is no remaining $q$ in either of these terms. On the three other first-row squares the diagonal coefficient is $2\lambda_j+\lambda-1$ up to the small drift and lapse terms, and on each second-row square the weight contributes $\lambda$. Since $\lambda_j\le 2x$ for $j\ge1$, these diagonal terms are bounded above by $1+C x+C_N\mu$. There is no extra weight on the first $W_1$ square.

For clarity the remaining pairings can be estimated even with the following coarse powers. Use the angular $H^N$ product estimate and the first-order commutator bound
$\|[D^i,A]D Z\|_2\le C\|A\|_N\|Z\|_N$ for $i\le N$, including fixed curvature terms. The latter follows by distributing $i$ derivatives, with at least one on the coefficient, and the $H^{N-1}$ algebra estimate.

* In the first pair the principal angular cancellation leaves at most $C x^{1/2-a}\mathcal E$ in (13) including coefficients and commutators. The remaining terms on the first right side involving $W_1,W_2$ have norm at most $C x^{-5a}Q$. Those on the second involving $U,W_1$ have norm at most $C x^{-1/2-13a}Q$ by (10)–(11). The pairings cost at most $C x^{1/2-13a}\mathcal E$.
* In the remaining pairs, drift commutators and lower terms on the first right sides, multiplied by $q$, have norm at most $C x^{-5a}Q$. Their pairing coefficient in (13) is $x^{1-\lambda}=x^{20a}$. The same coefficient absorbs the $C x^{-a}$ loss in the principal angular cancellation and commutators. The second right sides after the principal cancellation cost $C x^{-13a} Q$ except possibly the $j=1$ multiple of $q b_{\bar m} W_0$. That term is bounded by $C x^{-1/2-a}Q$ using $\sqrt q U$. Its pairing with $W_2$ contributes at most $C x^{20a+\lambda/2-1/2-a}\mathcal E=C x^{9a}\mathcal E$. No drift commutator is estimated by a ratio of the maximum and minimum of $q$ on $W_0$.

This proves (13). The extra weights of (12) give a mild bound on the upper components while retaining the cancellation with the first pair. Integrate in $-d x/x$ and take $C_N\mu<a$. Since $\mathcal E(x_0)\le C\epsilon^2$, we obtain
$$
 \|U\|_N\le C_a\epsilon x^{-1-a},\qquad
 \|W_1\|_N\le C_a\epsilon x^{-1/2-a},\qquad
       \sum_{j=2}^4\|W_j\|_N\le C_a\epsilon x^{-11a}.                 \tag{14}
$$
No curvature bootstrap is required.


## 5. The top-order trace and transport bounds

First improve three curvature bounds at one fewer angular derivative. For $W_1$ use the second equation of the first pair of (9). The substitution of $U$ and (14) give
$$
            \|\partial_x W_1\|_{N-1}\le C_a\epsilon x^{-1-14a}.       \tag{15}
$$
Indeed $\sqrt q\,\bar m U$ costs $C_a\epsilon x^{-1-2a}$, and the terms with $\bar\eta$ or $\bar m f$ lose at most $12a$ more. Integrate in $dx$. In the $W_2$ equation the exceptional $q b_{\bar m}W_0$ costs $C_a\mu\epsilon x^{-1-2a}$, which is **not** integrable by that estimate alone. We keep the bound of (14) on this component. In total we use
$$
 \|W_1\|_{N-1}\le C_a\epsilon x^{-16a},\qquad
 \|W_2\|_N\le C_a\epsilon x^{-11a},\qquad
 \|W_3\|_{N-1}+\|W_4\|_{N-1}\le C_a\epsilon .                         \tag{16}
$$
The last two follow directly by integrating the second equations at $j=2,3$. Even with (14) alone the exceptional terms there involve at worst $W_1$, with integrable $x^{-1/2-a}$ before multiplication by the controlled coefficients. We do not need a uniform $W_2$ estimate.

Set
$$
       A(x)=\epsilon+\sup_{x\le z\le x_0}\mathcal B(z).
$$
This letter is local to this estimate. We show
$$
                       \|C-C_*\|_N(x)\le C_a A(x).                  \tag{17}
$$
Controlling the whole shape just by its definition in (2) could lose one angular derivative of the shift. Instead set $t=\Theta-\Theta_*$ and $\widehat C=C-\Theta I/2$ in screen components. On the closed round sphere the operator on symmetric trace-free two-tensors given by divergence is elliptic, since in an orthonormal basis its principal symbol for the first covector gives the two independent entries. The kernel is zero. For instance integration by parts on the unit sphere gives $2\|\operatorname{div}S\|_2^2=\|D S\|_2^2+2\|S\|_2^2$ for trace-free $S$ (here the three norms denote ordinary $L^2$), by commuting the two covariant derivatives. The same invertible estimate on the domain follows for the flat scaled sphere with $x\le1/4$. The actual operator in the orthonormal bundle has first coefficients $E$ and zeroth order coefficients given by $G$. The difference from the flat operator is bounded from $H^N$ to $H^{N-1}$ by $C\mu$. Absorbing, (8) gives
$$
                    \|\widehat C\|_N\le C\|t\|_N+C_a A(x) .          \tag{18}
$$
Indeed the right side of (8) uses just (16) and the $H^{N-1}$ products with $\eta$. The derivative of the flat trace vanishes on each sphere.

Subtract flat in the first equation of (7) to get
$$
 (x\partial_x+b)t
       =\left(\frac{2}{1+x}-1\right)t
          +2\psi\Theta-\tfrac12 t^2-|\widehat C|^2 .
$$
The linear coefficient is at least $3/5$ for $x\le1/4$ and so gives decay toward zero $x$. Commute in $H^N$, apply (18) in the quadratic error using the small bootstrap, and absorb $C\mu\|t\|_N$ including the angular transport commutators. In time $-\log(x/x_0)$ this gives a damping coefficient at least $1/2$ and an inhomogeneous bound $C_a A(x)$. Integration and (18) prove (17).

Now (6) and (7) give
$$
 \begin{split}
     \|f\|_\infty&\le C(1+|\log x|) A(x),\qquad
            \|f\|_N\le C_a x^{-a/8} A(x),\\
     \|\bar\eta\|_N&\le C_a x^{-11a} A(x).
 \end{split}                                                        \tag{19}
$$
For the supremum use scalar characteristics. For the first Sobolev bound the transport growth rate is $C_N\mu$ per logarithmic time, which can be chosen below $a/16$, and absorb the logarithm in the remaining exponent. For the last use the component version of (7) following (8). The growth coefficient is $C x+C_N\mu$ by (10). The source is bounded by $C_a(\epsilon x^{-11a}+\mathcal B)$ by (8), (14). The integrable $Cx$ costs a constant and one may take $C_N\mu<a/16$ throughout. The nonuniform upper estimate in the last line of (19) is allowed at the top order.

Subtracting flat in the Riccati equation for $J$ gives
$$
                       \|J-J_*\|_N\le C_a x^{-2a} A(x) .            \tag{20}
$$
Indeed $qW_0=\sqrt q\,U$ costs $C_a\epsilon x^{-1-2a}$. The term $(q-1)J_*^2$ is bounded by (11), (19), and the linearized product in $J-J_*$ has norm coefficient at most $C x^{-5a}$ by (10). Integrate backwards in $dx$ with this integrable Gronwall coefficient to obtain (20).

Finally the $\ell$ equations of §2, (6) and (14) imply
$$
     \mathcal B(x)\le C_a\epsilon+
               C_a\int_x^{x_0} z^{-28a} A(z)\,dz .                  \tag{21}
$$
For the connection equations the linear curvature terms times $q$ are bounded by $C_a\epsilon(z^{-1/2-2a}+z^{-12a})$ in $H^N$, integrable. For each quadratic product multiplied by $q$, subtract its flat product. The lapse difference multiplying a flat term is controlled by (11), (19). The other differences are bounded by (17), (19), (20) or $\mathcal B$. Even two factors of the largest allowed size $O(z^{-12a})$ and $q=O(z^{-a})$ fit in (21), using $A$ on one difference. The same reasoning applies to the frame and shift, including recovery of index raising from $E$. Thus all coefficients here are integrable. Take the running supremum and apply Gronwall to (21). It gives $A(x)\le C_a'\epsilon$, hence all the estimates strictly improve (10) for sufficiently small input. This closes the a priori argument. In particular no smallness of an unweighted transverse shear was assumed at the unknown face.


## 6. Ordinary and conormal output

The preceding estimates, Sobolev embedding and (6) give the first two lines of (3) once $N$ is sufficiently high and $a$ sufficiently small. For $\partial_v\eta,\partial_v\psi$ use the $\ell$ equations with the improved (16). Even products $q\bar\eta^2$ after flat subtraction have only a $25a$ loss. Reconstructing coordinate components involves $E$, its inverse and their $x$ derivatives from (6), at the same kind of cost. For $x\partial_v(qJ-J_*)$ use (20), the $\ell$ Riccati equation with (14), and $x\partial_x f=\psi-b(f)$. This last scalar identity is needed since the optical derivative of $q$ by itself may be singular.

Here is a direct way to iterate conormal derivatives without a large new power. In addition to the connection and frame equations use the unknowns
$$
                 xW_0,\ W_1,\ W_2,\ W_3,\ W_4 .
$$
By (14), (16) each has an arbitrarily small loss through $N-1$ angular derivatives. Use the first row of (9) at $j=0$ for $x\partial_x(xW_0)$ and the second rows multiplied by $x$ for the four others. Every $W_0$ on these right sides occurs with a factor $x$, including after angular differentiation. The same is true in the conormal $J$ equation. The other conormal derivatives are given by §2, using also $n C=2\psi C-C^2+\mathbf R_n$ in screen covariant derivative, where $\mathbf R_n$ is the signed tidal component of $W_4$. In components this last equation adds only the rotation commutator and the degree term. Alternatively use (2) for $C$. There is no negative power of $x$ in this enlarged system. Higher conormal derivatives are finite products of these quantities, inverse frame coefficients, $q^{\pm1}$, their angular derivatives and smooth bounded coefficients. Likewise first expand the ordinary derivatives in the last line of (3) as above and apply this argument to those expressions. For any prescribed finite number of iterations, take $N$ higher to pay all angular costs and $a$ smaller to pay every finite sum of losses. Flat subtraction at each step supplies the factor $\epsilon$.

## 7. Continuation in the optical gauge

If the lower end of the maximal interval of smooth continuation were $x_*>0$, all quantities in (10), (11), (14) and their necessary derivatives would be bounded with no weights on that interval. Differentiating as in §6 gives fixed sufficiently many ordinary bounds by taking $N$ large. In particular the intrinsic spacelike data on each $x=x'$ near $x_*$ have uniform bounds through, for instance, $C^8$ for the metric and $C^7$ for the second form on compact annuli of $-u$. Their metric and inverse as well as the spacelike margin are uniformly controlled, since $x_*>0$, $q^{\pm1}$ are bounded and the frame is nondegenerate. None of these assertions require control of derivatives of every order uniformly.

To see explicitly the use of the Cauchy theorem here, use a compact annulus slightly larger than $1/2\le -u\le2$ and solve the ordinary reduced wave Cauchy problem with the given vacuum data in local charts with uniformly regular gauge data. The uniform local existence interval on smaller annuli follows from the bounded finite Sobolev norms and strict spacelike margin, by classical quasilinear wave theory. Constraints propagate and geometric uniqueness identifies the developments on overlaps. Smooth data give smooth solutions on the same interval by propagation of higher regularity. On the initial annulus prescribe the two optical values $u$ and $v=x'(-u)$. Their spatial gradients have uniformly positive lower bounds (the two functions are constant multiples with opposite signs there). Choose the two original null branches and transport angles on $\ell$. Smooth characteristic dependence, or the geodesic equations and their differentiated flow with the bounded metric derivatives, gives a smaller uniform interval with these optical and angular coordinates regular. At the initial annulus the full coordinate differential and its inverse have uniform bounds by (1) and the lapse and section comparisons. The angular coordinates used locally are a fixed finite atlas. A common interval of ratios about $x'$ follows by transversality.

Dilation of the construction and local Cauchy uniqueness give agreement on the smaller overlapping annuli. The optical and angular choices agree by the same first-order uniqueness. Thus one can continue the coefficients on $u=-1$ and restore them by homogeneity for all negative $u$ on this ratio interval. Equivalently the rescaled local solution already has the homogeneity on a neighborhood of that section by uniqueness comparing sufficiently close dilations, so its homogeneous restoration solves the local equations. This construction is on the abstract wedge with the original coordinates. The levels of $x$ are Cauchy in every open ratio strip with the initial section inside. Indeed on each compact subrange the conformally rescaled metric in $(\log(-u),x,\theta)$ has bounded lapse, shift and spatial comparison, so no causal trajectory can escape at an interior ratio. This also gives the identification in the Cauchy development of the whole homogeneous spacelike section. Taking $x'$ close enough to the alleged endpoint yields a contradiction. This proves the theorem.

## 8. Application to incoming Fefferman–Graham data

Use HomogeneousEntrance.md with a fixed small aperture and all the finite orders needed here. Take a spacelike section in the interior of that collar. Keep $u,v$ and initialize the opposite angle transport there with the angles on this section. On a middle band this is a smooth near-identity change by ordinary transport, with any prescribed finite orders and small bounds. It is homogeneous. The shift in the new angles is in $dv$, and the change $(u',v')=(-v,-u)$ gives (1) with the new shift equal to the negative of that coefficient. Its ratio is the reciprocal of the old ratio. The preceding theorem supplies the whole remaining range and the weak estimates with any required orders. This is exactly the chart matching and smallness needed for the outgoing end in GenericConeSingularity.md and AffineConeExit.md. It uses neither characteristic existence from arbitrary twisted seeds nor smoothness deduced from a merely formal expansion.

All results here concern solutions in the open exterior of a similarity vertex, with the incoming smoothness in its own gauge. In particular a continuation statement in ratio does not supply a smooth side through a singular null endpoint, or a spacelike interior filling of the incoming data.

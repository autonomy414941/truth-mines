# A direct smooth characteristic construction at a four-dimensional vacuum similarity cone

**Purpose.** This supplies the incoming existence and smallness input of GenericConeSingularity.md, with smooth dependence through any fixed number of orders at a finite cost in angular derivatives. The existence of Fefferman–Graham solutions is due to [Rodnianski–Shlapentokh-Rothman, Theorem 1.3](https://arxiv.org/abs/1705.09674). We give a separate construction here, using the homogeneity of the desired solution already in the wave equation. The companion HomogeneousEnergy.md treats evolution from a spacelike section to the opposite face. Together these arguments avoid relying on the short continuation and smallness arguments of [Shlapentokh-Rothman, Theorem 6.3 and Corollary 6.1](https://arxiv.org/abs/2205.11715v2) for those inputs.

## 1. The germ and its normalization

Use the unit round two-sphere $(S^2,\sigma)$. Prescribe a smooth positive metric $h$ on it and a smooth $h$-trace-free symmetric two-tensor $p$. Below we need just a small neighborhood of $(\sigma,0)$. There is a smooth four-dimensional vacuum metric, homogeneous under simultaneous dilation of $u<0$ and $v\ge0$, in a collar
$$
                     0\le x=v/(-u)\le x_0 ,
$$
with
$$
 \begin{split}
 g&=-4q\,du\,dv+\gamma_{AB}(d\theta^A-b^A du)(d\theta^B-b^Bdu),\\
 q|_{v=0}&=1,\qquad b|_{v=0}=0,\qquad
 \gamma(-1,0)=h,\qquad (\partial_v\gamma(-1,0))^{\rm tf}=p .         \tag{1}
 \end{split}
$$
Here $g_{uv}=-2q$, and homogeneity means pullback multiplies the metric by the square of the dilation factor. The solution germ is unique in this gauge among smooth homogeneous vacuum metrics with (1). The data coordinates of GenericConeSingularity.md are obtained by taking $h=\sigma+a$ and $p=c-(\operatorname{tr}_h c/\operatorname{tr}_h\sigma)\sigma$.

For any finite output order $k$ and any finite number $j$ of data derivatives one can take a fixed $x_0>0$, a finite $N$ and a ball in $H^N$ of the data coordinates so that the metric coefficients on $u=-1$ are $C^k$ small perturbations of flat, bounded in those difference norms by
$$
                            C\|(a,c)\|_{H^N} .
$$
The map has continuous derivatives through order $j$ in these norms with uniformly bounded operator norms after increasing $N$ and shrinking the ball. Statements about smooth data with finite bounds may equivalently be restricted to smooth finite-dimensional parameter families, with directions measured in $H^N$. The constructions below use only classical regular Cauchy theory away from $x=0$, ordinary first-order characteristic theory on noncharacteristic hypersurfaces and the explicit singular energy estimate in §4. Only one-sided smoothness is needed.

## 2. The full formal vacuum jet

Use first the affine chart of AffineConeExit.md (6),
$$
 g=-4\,du\,dr+4c\,du^2+
          \gamma_{AB}(d\theta^A-B^Adu)(d\theta^B-B^Bdu).             \tag{2}
$$
Here $c$ denotes a metric coefficient and is unrelated to the letter for an input tensor. Until the last section put $x=r/(-u)$ and calculate at $u=-1$. Prime means $\partial_r$ there. The coefficients $\gamma,B,c$ have degrees $2,-1,0$ respectively, and $l=\partial_r$, $n=\partial_u+B+c\partial_r$ form the normalized null pair. Use those definitions of $A,C,E,\theta,\Theta,\eta,\mathcal S,\mathcal K$ from AffineConeExit.md §3, in particular
$$
 \begin{split}
 A&=\tfrac12\gamma^{-1}\gamma',\quad \theta=\operatorname{tr}A,\quad
 E=\tfrac12\gamma^{-1}\mathcal L_B\gamma,\qquad C=-I+(r+c)A+E,\\
 \mathcal K&=K_\gamma+\tfrac12(\theta\operatorname{tr} C-\operatorname{tr}(AC)),
 \qquad\mathcal S(\eta)=\gamma^{-1}(\operatorname{sym}D\eta+\eta\otimes\eta).
 \end{split}
$$
Here $\theta$ without an angular index is the expansion, $D$ is the angular connection, and the letter $C$ is the shape of $n$. Prescribe
$$
 \gamma_0=h,\quad A_0=K_h I+\tfrac12 h^{-1}p,\qquad
            B_0=\eta_0=0,\quad c_0=c'_0=0 .                         \tag{3}
$$
Use the following hierarchy for the formal series, where $Z=A^{\rm tf}$ and $A=Z+\theta I/2$:
$$
 \begin{aligned}
 \gamma'&=2\gamma A,\qquad B'=-4\eta^\sharp,\qquad
 \eta'=\operatorname{div}A-d\theta-\theta\eta,\\
 c''&=2\mathcal K-6|\eta|^2,\qquad \theta'=-\operatorname{tr}(A^2),\\
 (r+c) Z'&=\big[-(r+c)A^2+\tfrac12 AE-\tfrac32 EA
                       -\mathcal L_B A-c'A+2\mathcal S(\eta)\big]^{\rm tf}.
 \end{aligned}                                                       \tag{4}
$$
The trace-free operation subtracts half the matrix trace. The formulas follow from the connection calculation in AffineConeExit.md, whose curvature convention is $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$.

At the entrance $C_0=-I$, $\mathcal K_0=0$, so $c=O(r^3)$ and $B=O(r^2)$. The last right hand side in (4) has zero constant coefficient. At order $k\ge1$ the coefficient for $Z$ on the left is $k Z_k$ plus terms already determined. On the right there is no $Z_k$. Indeed first calculate $\gamma,B,\eta,c',\theta$ to order $k$ by the first five equations using the fields through $k-1$. Every undifferentiated or angularly differentiated $A$ in the last equation is then paired with a vanishing coefficient. This gives a unique formal series with smooth differential expressions of finite angular order at each step. It preserves symmetry. For a self-adjoint $A$,
$$
       (\mathcal L_B A)^*=\mathcal L_B A+2EA-2AE ,
$$
so the right hand side of the last equation is self-adjoint and $\gamma'=2\gamma A$ commutes in mixed form with $A$. More explicitly when computing $A_k$, the order $k$ self-adjointness relation on $A$ can be imposed provisionally by choosing its skew part, which does not affect the right side at this order. The skew defect of the differentiated relation at order $k-1$ is precisely the one tested by the left side since $r+c=r+O(r^2)$. Thus the solved coefficient obeys that same relation.

For this construction it is essential that (4) implies **all** the formal vacuum equations. Here is the verification. The affine connection identities used to derive (4) give $\operatorname{Ric}_{ll}=\operatorname{Ric}_{lA}=0$. The trace-free angular equation says that the symmetric part of the angular tensor $\langle R(l,e_A)n,e_B\rangle$ has zero trace-free part, equivalently $\operatorname{Ric}_{AB}^{\rm tf}=0$ by the tangential contraction in two dimensions. This equivalence does not use its scalar trace. Also the equation for $c''$ gives
$$
             D_0^*=\langle R(l,n)n,l\rangle=-4\mathcal K .
$$
Put $M=\sum_A\langle R(l,e_A)n,e_A\rangle$ in an orthonormal pair. Direct contraction gives
$$
 \operatorname{Ric}_{ln}=-M+D_0^*/2,\qquad
     \operatorname{tr}_\gamma\operatorname{Ric}=2\mathcal K+M.
$$
Thus $\operatorname{Ric}=P g+T$, where $P=\operatorname{tr}_\gamma\operatorname{Ric}/2$, and the symmetric remainder $T$ has only $nA,nn$ components. In particular scalar curvature is $4P$. At $r=0$, the symmetric angular curvature above has trace $M=0$. Indeed $C'_0=A_0$, and the angular mixed curvature is given by $C'+AC-2\gamma^{-1}(D(-\eta)+\eta\otimes\eta)$ with the input derivative slot, as in the derivation of (9) of AffineConeExit.md. Both $\eta_0$ and its angular derivatives vanish. Hence $P_0=0$.

The contracted Bianchi identity gives $\nabla^a T_{ab}=\partial_b P$. Its $l$ equation has zero left side since $T(\cdot,l)=0$, $\nabla_l l=0$ and $\nabla_{e_A}l$ is a combination of $l$ and screen vectors. Thus $P=0$. On $r=0$ also $\operatorname{Ric}_{nn}=\operatorname{Ric}_{nA}=0$. For the first, $n$ is affine along the face, of shape $I/u$, so apply Raychaudhuri. For the second, $\nabla_X n=X/u$ on angular vectors implies $R(X,Y)n=0$ on the face for tangential $X,Y$, and $R(n,X)n=0$ there by taking fields commuting with $n$ on the face and $\nabla_n n=0$. The $e_A$ divergence equations now transport $T_{nA}$ along $l$, with coefficient $-1/2$ on $\nabla_l T_{nA}$ and only smooth linear terms in $T_{nB}$. In detail, $\nabla_n T_{lA}$ contributes no $T_{nn}$ because $\nabla_n l$ has no $n$ component. The same is true for the traced angular terms since both slots there start angular. Then the $n$ equation transports $T_{nn}$ with the same leading coefficient, the other components already zero. Ordinary uniqueness for formal Taylor series proves the claim.

Conversely a smooth solution of (1) has the entrance values (3) in the affine parameter $r=\int_0^v q\,dv$. To see the only potentially nontrivial torsion assertion directly, on the cone $n=\partial_u$ is affine and its angular shape is $I/u$. The transport equation for its angular normal connection follows from $\operatorname{Ric}_{nA}=0$. In the notation of OutgoingTwist.md (7), homogeneity, $b=0$ and $\psi=0$ there give $0=2\eta$. The coordinate change (7) of AffineConeExit.md gives $c=c'=\eta=0$ there. Then $M=0$ by the same mixed curvature calculation, so $\mathcal K_0=0$ gives the trace in (3). The trace-free derivative is unchanged. Thus every such germ has precisely the same affine jet.

## 3. A reference metric of arbitrarily high accuracy

Set $w=\log(-u)$, $x=r/(-u)$ and write $g=e^{2w}G$ in $(w,x,\theta)$. In these coordinates $G$ is independent of $w$. For the flat solution it is
$$
             G_{\rm flat}=4\,dw\,dx+4x\,dw^2+(1+x)^2\sigma .
$$
The formal coefficients of §2 give $G^{xx}=-x+O(x^2)$, $G^{xA}=O(x^2)$ and $G^{AB}$ positive definite. In fact $G^{xx}=-(x+c)$ for (2). Choose a smooth homogeneous reference $g^0=e^{2w}G^0$ with that full Taylor series, preserving the algebraic affine form. It may be obtained by the elementary Borel construction of summing the higher terms against cutoffs supported on successively smaller intervals. Then $R^0=\operatorname{Ric}(g^0)$ vanishes to every order in $x$.

We explain separately the choice for estimates and differentiating in the inputs. For any prescribed finite orders one may use instead the polynomial jet of (2) through order $P$ and subtract the corresponding flat errors, so that $g^0$ is flat for zero data. The flat coefficients are polynomials in these variables. The Ricci residual and its first $j$ data derivatives are then $O(x^{P-1})$ in any fixed needed angular orders, with the zeroth data derivative gaining the input size. This follows by Taylor's formula, or by the finite products and smooth inverses in the expression for Ricci. We will take $P$ as large as needed after the energy constant is fixed. The bounds only cost finitely many input derivatives. For a smooth all-order reference with the same estimates at zero data derivative, keep the coefficients through $P$ and choose supports of the higher Taylor terms so that the sum of their $C^{P}$ norms, including any prescribed additional angular derivatives, is at most the data size. If more derivatives and a stronger remainder are desired, retain a larger polynomial first. The cutoffs can depend on the data for the all-order construction. Smooth dependence will follow from the finite polynomial construction and uniqueness, without differentiating these cutoffs.


## 4. Wave reduction and the singular energy inequality

Use the wave-map reduction
$$
 H^\mu=g^{ab}(\Gamma^\mu_{ab}(g)-\Gamma^\mu_{ab}(g^0)),\qquad
             \operatorname{Ric}(g)-\tfrac12\mathcal L_H g=0.           \tag{5}
$$
This is the usual wave coordinate cancellation of the second derivatives other than the metric wave operator. Both terms are homogeneous of degree zero as covariant tensors in $(w,x,\theta)$. For $G=G^0+U$, expansion of (5), multiplying by a fixed nonzero scalar factor, gives the form
$$
 a\,U_{xx}+2b^A D_A U_x-c^{AB}D_A D_B U
                         =F(x,\theta,U,U_x,DU)+F^0,                 \tag{6}
$$
where $D$ now denotes a fixed smooth sphere connection on the product bundles. We have $a=-G^{xx}$, $b^A=-G^{xA}$, $c^{AB}=G^{AB}$, $F(x,\theta,0,0,0)=0$ and $F^0$ a constant multiple of $R^0$. In fact in the Ricci formula the other second derivatives combine to $g_{\mu\lambda}\partial_\nu H^\lambda/2+g_{\nu\lambda}\partial_\mu H^\lambda/2$ modulo terms with at most one derivative of $g$ and at most two of the reference. Inserting the conformal factor and $w$ independence adds just terms of the latter type. Subtracting the equation evaluated at $G^0$ gives (6) with a smooth $F$, polynomial of degree at most two in first derivatives, with coefficients depending on at most two reference derivatives. The coefficients on the left depend on $U$ but not its derivatives. At positive small $x$ the $x$ levels are spacelike as long as $|U|\ll x$.

Take an angular Sobolev order $k\ge6$ and use a fixed round measure and positive definite bundle contractions. Put
$$
    E_k^2=x\|U_x\|_{H^k}^2+\|U\|_{H^{k+1}}^2,\qquad
    \mathscr E_k^2=\sum_{i=0}^k\int
    \left(a|D^i U_x|^2+c^{AB}\langle D_A D^i U,D_B D^i U\rangle
                                           +|D^i U|^2\right).
$$
On a bootstrap $E_k\le x^3$ and with the reference bounds above these energies are uniformly equivalent, with $a\asymp x$, $\|a\|_{H^k}+\|b\|_{H^k}\le Cx$ and $c$ uniformly positive and bounded in $H^k$. We have $\|\partial_x(a,c)\|_\infty\le C$. The needed reference bounds are finite, for example bounded angular $H^{k+3}$ through three $x$ derivatives in a fixed neighborhood of the flat coefficients, with the first jets of $a,b$ as above. Constants in what follows can be fixed with those bounds before choosing a Taylor order.

The inequality we use is
$$
             \frac{d\mathscr E_k}{dx}\le
         \frac{C_k}{x}\mathscr E_k+\frac{C_k}{\sqrt x}\|F^0\|_{H^k}.   \tag{7}
$$
For the commutator on $a$, solving (6) at one fewer angular order gives
$$
      \|U_{xx}\|_{H^{k-1}}
       \le C x^{-1}\big(x^{-1/2}E_k+\|F^0\|_{H^{k-1}}\big)
$$
by the uniform $H^{k-1}$ bound of $x/a$. Hence the commutator costs at most $C x\|U_{xx}\|_{H^{k-1}}$ in $L^2$ by product estimates. Other commutators cost $C x^{-1/2}E_k$ or less, using the one lower angular order on the differentiated unknown, and the same bound holds for $F$. Multiply the differentiated equation by $D^i U_x$ and integrate on the sphere. The mixed term gives an angular derivative of $b$, the purely angular part gives the derivative of the gradient energy with errors from $\partial_x c$ and $D c$. The remaining derivatives of coefficients in the energy are bounded above as just stated. Cauchy–Schwarz gives (7), using regularization at zero. This proof also applies to a linear wave system of any fixed finite rank with smooth bounded first and zeroth order coefficients. In comparing two solutions, terms in their difference multiplied by the second derivatives of one background are lower-order terms provided one leaves two more orders, and the same estimate holds. All arguments take place on the compact sphere for the homogeneous unknown, independently of the extent of the spacelike $w$ direction.

For $\delta>0$ solve (6) with zero value and derivative at $x=\delta$. For a residual bounded by $C\epsilon x^p$ with $p+1/2>C_k$ the integrating factor $x^{-C_k}$ in (7) gives
$$
                         E_k(x)\le C'\epsilon x^{p+1/2}.              \tag{8}
$$
Take also $p>4$. For the finite polynomial reference take $P$ sufficiently large for this bound and choose $N$ so that $\epsilon=\|(a_{\rm in},c_{\rm in})\|_{H^N}$ controls all required coefficients (using subscripts to distinguish the input here). For a Borel reference one may keep a polynomial through $P+3$ with small tails in $C^{P+2}$ to obtain the same $p=P-1$ bound. At fixed small $\epsilon$ the bootstrap improves and every truncated solution exists to a common $x_0$. Indeed at a positive potential endpoint there is uniform strict hyperbolicity with bounded higher Sobolev norms needed for classical local quasilinear wave existence and continuation, by (8). This is ordinary Cauchy theory on compact positive subintervals.

On every compact positive subinterval take limits as $\delta\downarrow0$, using the bounds with spare angular orders and the solved equation to bound second and higher $x$ derivatives. Alternatively the difference estimate gives convergence. At the larger starting point the difference from the earlier solution costs at most $C\epsilon\delta^{p+1/2}$, which tends to zero even after multiplication by $\delta^{-C_k}$. Derivatives of all desired finite orders tend to zero at the cone after choosing $p$ sufficiently large. For instance from (8) the solved equation gives $U_{xx}=O(x^{p-1})$ at one lower angular order. Repeated differentiation costs finitely many powers and angular orders each time, by $a^{-1}=O(x^{-1})$ and its differentiated identities. In this last step the residual is also differentiated with the corresponding Taylor bounds.

For a fixed smooth Borel reference with flat residual one obtains a single smooth solution with $U$ vanishing to every order. At each higher Sobolev order initialize on the same sequence of truncated problems. Estimate (7) with its own finite constant on a possibly smaller interval gives arbitrarily high decay there. The higher and lower order limits agree by uniqueness of the regular truncated Cauchy problems and convergence at lower order. On compact positive intervals smoothness then propagates by ordinary hyperbolic regularity, using a sufficiently high fixed base order in the continuation estimate. This proves the assertion on the common collar. For the finite Taylor version obtain any preassigned finite number of vanishing jets instead.

The gauge condition in (5) now follows. Contracted Bianchi gives
$$
                  \square_g H+\operatorname{Ric}(g)^\sharp H=0 .
$$
In the chosen coordinates $H$ has the form $e^{-2w}$ times a function independent of $w$. This equation reduces to the linear form of (6) with zero source and bounded lower-order coefficients. For the smooth construction $H$ vanishes to every order at zero. For the finite version choose the vanishing order above the constant in (7) for this linear equation. It suffices to fix this constant at one low order using the same prescribed neighborhood of flat and the finite low derivative bounds. Estimate (7) from a positive lower endpoint and then send the endpoint to zero. This gives $H=0$ identically and proves the full vacuum equation.

## 5. Return to optical coordinates and uniqueness

First restore the affine chart (2). The eikonal equation for an optical function $\tilde u$ agreeing with $u$ at $r=0$ can be solved smoothly there, since the derivative of its symbol with respect to the transverse derivative equals $2g^{ru}=-1$ at the prescribed null covector $du$. Use the branch agreeing with $du$ there. Equivalently make the homogeneous ansatz before solving the resulting first-order equation. Its Taylor coefficients agree with those of $u$ through the available vanishing orders because the reference itself has the affine form. Transport angles along $-2\nabla\tilde u$ from their given values and choose its affine parameter $\tilde r$ zero on the face and increasing at speed one. These changes are smooth, homogeneous and have identity jets through the same orders up to fixed finite losses. The metric has (2) in the new variables, since $\partial_{\tilde r}=-2\nabla\tilde u$. Drop tildes.

To obtain $v$, put $v=(-u)V(x,\theta)$ and $V=xF$ with $F(0,\cdot)=1$. The eikonal equation is
$$
 -V+(x+c)V_x+B(V)=|d_\theta V|_\gamma^2/V_x
$$
at $u=-1$. Equivalently,
$$
 F_x+\frac c{x^2}(F+xF_x)+\frac Bx(F)
                    =|d_\theta F|_\gamma^2/(F+xF_x).                \tag{9}
$$
The quotients are smooth since $c=O(x^3)$ and $B=O(x^2)$, and the coefficient of $F_x$ in the implicit derivative of the equation is one at zero. Thus this also is a regular noncharacteristic first-order problem with $F_x(0)=0$. Shrink $x_0$ uniformly if needed. Keeping the angular labels fixed gives (1), with $q=1/V_x$, $q_v(-1,0)=0$ and the prescribed first jet. Conversely the construction of this optical $v$ with the stated derivative is unique. These local operations have the usual finite-order bounds and differentiability by the characteristic ordinary differential equations and inversion on compact sets. In dividing by $x^m$ a function with vanishing jets of orders $<m$, Taylor's formula costs $m$ derivatives and is uniform up to zero.

For uniqueness independently of the reference, start with any smooth vacuum solution in (1), returning to the affine gauge. It has the full jet of §2. Solve the wave-map equation from this metric to the same chosen $g^0$ with map equal to the identity to infinite order at the face. For explicit construction use a perturbation of the identity in $(w,x,\theta)$, independent of $w$ in its displacement, using the exponential map of the fixed round sphere for small angular displacements. The wave-map equation is
$$
 g^{ab}\big(\partial_a\partial_b\Phi^\mu
   -\Gamma(g)^c_{ab}\partial_c\Phi^\mu
   +\Gamma(g^0)^\mu_{\nu\lambda}(\Phi)\partial_a\Phi^\nu\partial_b\Phi^\lambda
                                                    \big)=0.
$$
After removing the scalar conformal factor it has exactly the form of (6) for the displacement, with fixed principal part and flat residual at the identity. The coefficients are independent of the $w$ origin by simultaneous homogeneity. Thus §4 applies, and the map is a local diffeomorphism on a collar. In its target coordinates the vacuum metric solves (5). Difference uniqueness from (7) identifies it with the constructed metric, first on a smaller collar. The return to affine and then optical coordinates is unique with the prescribed boundary values, proving equality of the original double-null germs. The same reasoning with a sufficiently high finite vanishing order identifies the solution using a polynomial reference with the smooth construction. For that comparison one first works arbitrarily near zero so that the requisite low-order coefficient bounds of the smooth solution hold by its common jet. Equality continues as long as both optical charts are regular, by Cauchy uniqueness on positive spacelike cuts and uniqueness of the two optical choices. In particular it holds on a common fixed smaller collar where the finite and all-order constructions have their uniform estimates.


## 6. Dependence on the characteristic data

Here are details for the uniform parameter assertion. Use the **polynomial** reference, with sufficiently many spare orders fixed in advance. At positive starting value $\delta$ the solution depends differentiably through the prescribed orders, with losses of spatial derivatives, by ordinary differentiated energy estimates for strictly hyperbolic systems on compact subintervals. More explicitly one obtains the derivatives by solving the linearized equations, subtracting the difference quotients and estimating the remainders at a lower order, using the product rule and smooth coefficients. This argument requires no constant uniform in $\delta$ until one uses (7).

The differentiated equations have the same principal part. Terms linear in the highest variation, apart from that part, have bounded coefficients since the undifferentiated background has bounded derivatives through sufficiently high prescribed orders. All remaining sources are sums of a data derivative of the residual and products with at least one factor a lower variation of $U$ (possibly $U$ itself) differentiated at most twice. This uses $F(\cdot,0,0,0)=0$ for all reference parameters and is why the reference is differentiated as well. Reference factors and derivatives are uniformly bounded operators on the input directions by construction. With estimates through two spare angular orders, a factor with energy $O(x^a)$ costs at most $C x^{a-2}$ after the two derivatives, by the solved equation and the same bound on its differentiated source. It follows inductively from (7) that the energy for the $i$th derivative is bounded by
$$
                     C_i x^{p+1/2-3i}\prod_{\ell=1}^i
                                      \|\dot d_\ell\|_{H^N}.         \tag{10}
$$
Indeed at step $i$ the source has exponent at least $p+1/2-3(i-1)-2$ or $p$ from the pure residual. Integration in (7) gains a half power. Take $p$ so all the retained powers exceed the fixed linear energy constants plus the desired differentiability margins. The constants can be fixed first using a finite neighborhood of reference and solution coefficients at the needed angular orders through two ordinary derivatives. To implement this, fix angular orders in descending steps, leaving for example four extra at each differentiation and additional ones for the desired final $x$ derivatives. Estimate the base solution at a higher such order. Take $P$ large and $N$ larger, and restrict the input size so the reference and the base solution have the prescribed bounds. Higher ordinary derivatives follow by differentiating the solved equations, paying finitely many powers and angular orders.

For convergence in these claims one can apply the difference estimate from (7) to two positive starting values, with the extra two derivatives kept for coefficients. It gives a uniform Cauchy bound at the base order in the input ball, since the factor $\delta^{-C_k}$ at the larger starting value is dominated by the vanishing power in (8). On smaller $x$ use (8) directly, extending the unknown by zero there for purposes of this comparison. To pass parameter derivatives it suffices to prove (10) through **one extra** order. For example the derivatives of a uniformly Cauchy family with uniformly bounded second derivatives are uniformly Cauchy on a smaller ball by comparison to first differences at a fixed step and then reducing the step. Iterate with the extra derivative at each stage, in the operator norms and using the lower output spaces. Equivalently work in the fixed output space of all the finitely many requested derivatives on each common positive interval, with estimates uniform down to zero by (10). The tails there are uniformly small by the powers in (10). This gives the claimed continuity and derivative bounds, followed by the regular optical operations in §5. Flat data give exactly the flat metric by uniqueness. The linear size bound follows as well.

Only the incoming germ was constructed in this note. No continuation through a singular exit or regular filling of the bounded side of a sphere follows from this characteristic construction.

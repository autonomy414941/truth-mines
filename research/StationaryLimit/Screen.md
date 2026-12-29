# A screen argument at the stationary limit

This is a paper proof. We use Lorentz signature $(-,+,\ldots,+)$ and smooth metrics and fields. A **prehorizon** of a Killing field $T$ is a connected null hypersurface on which $T$ is tangent, null and nonzero. Small embedded pieces suffice. Write $X=g(T,T)$.

## 1. Statements

Let $d=n+2\ge4$. Locally assume $T$ is Killing, $T\ne 0$ and $\operatorname{Ric}(T,\cdot)=\lambda T^\flat$ for a smooth function $\lambda$. In particular this holds for Einstein metrics.

1. The union of prehorizons of $T$ is relatively closed in the region under consideration. The initial patches at points of a convergent sequence may have arbitrarily small diameters and their surface gravities may vary from one piece to another.
2. If $X$ has zero Taylor series at a point, that point lies on a prehorizon. In fact even the formal horizontal graph criterion in §4 suffices.
3. Suppose now that the hypotheses of [Chruściel–Galloway, Theorem 1.1](https://arxiv.org/abs/1004.0513) hold for an $I^+$-regular stationary vacuum domain of outer communications with this stationary field. Then there are **no stationary prehorizons**. Every zero of $X$ has finite order. The exceptional set
   $$C=\partial\{X<0\}\cap\{g^{-1}(dX,dX)=0\}$$
   is closed, lies in a countable union of smooth hypersurface patches and contains no relatively open piece of any smooth hypersurface. The boundary here and below is relative to the open domain of outer communications.

The last assertion uses the stationary splitting, hence $T\ne0$ on the domain. All assertions about countable covers use second countability. [Continuation.md](Continuation.md) explains the role of the particular set $C$.

The starting point is the four-dimensional horizontal lift and first-order argument of [StationaryPrehorizonClosure](../../TruthMines/Results/StationaryPrehorizonClosure/README.md) and [StationaryKillingPrehorizonExclusion](../../TruthMines/Results/StationaryKillingPrehorizonExclusion/README.md). In dimension five the screen has dimension three and the spacetime twist is a two-form. We derive a system using exterior derivatives and codifferentials, with the full horizontal curl retained. It works in every screen dimension $n\ge 2$. No circularity, second Killing field or coordinate model of the horizon is needed.

## 2. Null geodesic gauge and equations

Fix a null point of $T$. Choose a small spacelike $n$-disk through it, transverse to $T$, with tangent space at the point a spacelike complement of $T$ in $T^\perp$. Sweep it out by the local flow of $T$. Launch null geodesics orthogonal to the disks, normalized by $g(T,N)=1$, using the branch transverse to the swept hypersurface. This choice is smooth. At the central point the two scalar constraints on the two-dimensional normal plane have independent differentials since $T$ and $N$ are independent. Transport the initial choice by the flow. With $z$ affine parameter, $t$ flow parameter and $x^i$ disk coordinates, the coordinate map is nonsingular on a sufficiently small box. Here $N=\partial_z$ and $T=\partial_t$. The null geodesic equation preserves $g(N,T)=1$ and $g(N,\partial_i)=0$ because the coordinate fields commute with $N$ and $g(N,N)=0$. Thus
$$
g=2\,dt\,(dz-A_i\,dx^i)+X\,dt^2+h_{ij}\,dx^i dx^j,
\qquad \mu=\sqrt{\det h}=\sqrt{-\det g},
$$
where all coefficients are independent of $t$, and $h$ is positive definite after shrinking.

Put $E_i=\partial_i+A_iN$. In the frame $(T,N,E_i)$ the metric is the direct sum of the matrix with rows $(X,1),(1,0)$ and $h$. Define
$$
 a_i=NA_i,\quad B_{ij}=E_i A_j-E_j A_i,\quad
 k=NX,\quad p_i=E_iX,\quad q_i=p_i-Xa_i.
$$
Use $h$ to raise screen indices. The commutators are $[E_i,E_j]=B_{ij}N$ and $[N,E_i]=a_iN$. For $F=dT^\flat$, the nonredundant raised components in this frame are
$$
 F^{TN}=k,\qquad F^{Ti}=-a^i,\qquad F^{Ni}=-q^i,\qquad F^{ij}=-B^{ij}.
$$
In particular we have divided by neither $X$ nor a twist.

The Killing identity gives $\nabla_\alpha F^{\alpha\beta}=-2\operatorname{Ric}^{\beta}{}_{\gamma}T^\gamma$. The $N$ and $E_i$ coefficients of the right side vanish. For frame fields $e_A$ the coefficient along $e_D$ on the left is
$$
 e_A F^{AD}+(\operatorname{div} e_A) F^{AD}
 +\tfrac12 F^{AB}[e_A,e_B]^D .
$$
Indeed the last term is the antisymmetric contraction of the connection, using zero torsion. Since $\operatorname{div}E_i=E_i\log\mu+a_i$ and $\operatorname{div}N=N\log\mu$, the two equations are
$$
 \mu^{-1}E_i(\mu q^i)=\tfrac12 B_{ij}B^{ij}, \tag{1}
$$
$$
 \mu^{-1}N(\mu q^i)+\mu^{-1}E_j(\mu B^{ji})+a_j B^{ji}=0. \tag{2}
$$
The $a_iq^i$ terms in (1) cancel. A second cancellation, essential when $k$ is nonzero, gives
$$
 Nq_i=E_i k-XNa_i .
$$
The remaining two curl equations follow directly from the commutators and Jacobi,
$$
 E_i p_j-E_j p_i=k B_{ij},\qquad
 \sum_{\rm cyc(i,j,l)} E_i B_{jl}=\sum_{\rm cyc(i,j,l)}a_i B_{jl}. \tag{3}
$$

## 3. Horizontal disk through a point

Fix a center $(z_0,x_0)$, write $y=x-x_0$, and lift each radial segment by solving
$$
 \frac{dz(s)}{ds}=y^i A_i(z(s),x_0+sy),\qquad z(0)=z_0,\qquad H(y)=z(1).
$$
This is smooth in the center and $y$ on a uniform small ball for centers in a smaller closed box. We write a hat for evaluation at $(H(y),x_0+y)$. Set $v_i=\partial_i H-\widehat A_i$. Radial uniqueness gives $y^i v_i=0$ and
$$
 \partial_i\widehat f=\widehat{E_i f}+v_i\widehat{Nf}.
$$
Consequently
$$
 (y\cdot\partial+1)v_i=-y^j\widehat B_{ji}+ y^j\widehat a_j v_i. \tag{4}
$$
To see the sign, differentiate $y^j v_j=0$, then contract $\partial_j v_i-\partial_i v_j=-\widehat B_{ji}-v_j\widehat a_i+v_i\widehat a_j$.

For any real constant $k_0$ consider a triple of inhomogeneous forms on this ball,
$$
 U=\big(\widehat X,\ \widehat p_i\,dy^i,\
 \tfrac12\widehat B_{ij}\,dy^i\wedge dy^j-(\widehat k-k_0)\big).
$$
The Hodge–Dirac operator $D=d+\delta_{\widehat h}$ acts separately on the three entries. On a uniform ball we have
$$
 |DU|\le L(|U|+|v|),\qquad
 |(y\cdot\partial+1)v|\le L |y| (|U|+|v|). \tag{5}
$$
Here and below any fixed smooth bundle norms with uniform equivalence on the box may be used. To check (5), the first derivative of $\widehat X$ is $\widehat p+v\widehat k$. The exterior derivative of the second entry is controlled by (3). Its codifferential is controlled by (1) on expanding $q=p-Xa$ and using $|B|^2\le C|B|$ on the box. The degree-three part for the last entry follows from (3) and is vacuous when $n=2$. The degree-one part is $\delta_{\widehat h}\widehat B-d\widehat k$. In (2) the leading terms with the output index lowered are $E_i k+h^{jl}E_j B_{li}$. This gives precisely the required cancellation, since the codifferential of a two-form has negative divergence as principal part. Derivatives of the coefficients of $h$ and $\mu$ multiply $q$ or $B$, and each replacement of $E_i$ by a graph derivative costs a smooth bounded factor times $v_i$. Equation (4) proves the other bound. In particular the estimate has no term proportional to $|k_0|$ alone.

## 4. From formal disks to actual disks

We use the uniform estimate of §6. If $U$ and $v$ are Taylor-flat at the center, both vanish on a disk of fixed smaller radius, independent of the center in the smaller box. Linear changes in $y$ normalizing $\widehat h(0)$ preserve $y\cdot\partial$ and are uniformly bounded with bounded inverses.

The geometric condition for a graph to produce a prehorizon after flow by $T$ is exactly $\widehat X=0$ and $v=0$. Indeed the spatial tangents then are $E_i$ and the radical is spanned by $T$. Conversely any prehorizon patch is locally such a graph because $g(T,N)=1$ and $T$ is tangent to the patch. Uniqueness of radial lifting identifies the graph near its center. On this graph $\widehat p=0$ and $\widehat B=0$ by differentiating the two graph conditions. Equation (2) and the cancellation for $Nq$ then give $d\widehat k=0$. The same reasoning holds for Taylor series and yields three consequences.

* If $\widehat X$ and $v$ are Taylor-flat then all of $U,v$ are Taylor-flat for $k_0=k(z_0,x_0)$. The same conclusion follows from a formal solution to the two graph equations because the radial equation has a unique formal series for the prescribed center. Apply (5) and §6.
* Centers with genuine prehorizon germs therefore have genuine disks of uniform radius. Passing to a limiting center uses smooth dependence of the lift, without any assumption on the original radii or equality of the different $k_0$. This proves relative closedness.
* If $X$ is Taylor-flat as a spacetime function, $p,q,k$ are flat. By (1), $B_{ij}B^{ij}$ is flat, so $B$ is flat by positivity of $h$. Equation (4) now gives flatness of $v$ degree by degree since $y\cdot\partial+1$ acts on degree $m$ by $m+1$. Take $k_0=0$ and apply §6.

For the global claim use the free stationary splitting in the $I^+$-regular setting and Chruściel–Galloway, Theorem 1.1. The entire union for $T$ is closed by the local argument, so it is empty. In particular no zero of $X$ is Taylor-flat.

## 5. The boundary of the timelike region

In the domain of part 3, $X=0$ implies $g^{-1}(dX,dX)=h^{ij}p_i p_j$ by the frame inverse. In particular $C$ is closed. The finite order at each zero lets us cover the entire zero set by countably many smooth hypersurface patches. Indeed, in a coordinate chart, a point of order $m$ lies on the regular zero set of some order-$(m-1)$ partial derivative. Take all such regular sets in a countable atlas and then countably many closed subpatches whose union contains them.

Here is why $C$ contains no relatively open hypersurface patch. Suppose such a patch $S$ existed, and take the smallest order $m$ occurring on it. In a smaller open piece
$$
 X=f^m u,\qquad S=\{f=0\},\qquad df\ne0,\qquad u\ne0.
$$
Indeed all lower normal derivatives vanish along the patch and division in a smooth transverse coordinate is valid. At a point of order $m$ the coefficient does not vanish, since the expansion starts at $f^m$. Since $TX=0$, the field $T$ is tangent there, by continuity from $f\ne0$ after dividing the derivative by $f^{m-1}$. If $m=1$, $p=0$ on the patch forces $df$ to annihilate the screen. If $m\ge2$ and $\sum h^{ij}E_i f E_j f>0$ anywhere on it, (1) has left side
$$
 f^{m-2}\big(m(m-1)u h^{ij}E_i f E_j f+O(f)\big).
$$
Nonnegativity on both sides forces $m$ even and $u>0$ there. This gives a neighborhood with $X\ge0$, impossible at a point of $\partial\{X<0\}$. Thus $df$ kills the screen throughout the smaller patch. Its tangent plane is then $T^\perp$, so it is a prehorizon. This contradicts §4.

One related fact is $\{X\ge0\}=\overline{\{X>0\}}$. Suppose $X\le0$ on a neighborhood of a zero. By (1), $LX\ge0$ there for a second order operator with principal form $h^{ij} E_i\otimes E_j$, smooth drift and a bounded nonpositive zeroth order coefficient. Indeed expand $q=p-Xa$ and decrease the zeroth order coefficient if necessary. Let $Z=\{X=0\}$ in this neighborhood.

Here is the needed propagation of maxima argument. Every interior ball in $\{X<0\}$ touching $Z$ at an interior point of the neighborhood has radius vector at contact perpendicular, in Euclidean coordinates, to every $E_i$ there. Otherwise take a smaller tangent ball with center $c$ and radius $R$, its closure in the original ball except for that contact. Near contact, $s=|x-c|^2$ has $h^{ij}(E_i s)(E_j s)$ bounded below by a positive constant. The function $w=e^{-\lambda s}-e^{-\lambda R^2}$ has $Lw>0$ there inside the ball for large $\lambda$, by the term quadratic in $\lambda$. On the intersection with a sufficiently small neighborhood ball about the contact, $X+\epsilon w$ is nonpositive on the boundary for small $\epsilon>0$ since $X$ is strictly negative on the inner cap. It cannot have a positive interior maximum because $L(X+\epsilon w)>0$. Along the radius at contact this contradicts $dX=0$.

Consequently a local integral curve $\gamma$ of any constant linear combination $V$ of the $E_i$ starting in $Z$ stays there. In a smaller ball take a closest $z\in Z$ to $x=\gamma(t)$, still away from the chart walls. The upper right derivative of the squared distance is at most
$$
 2(x-z)\cdot V(x)=2(x-z)\cdot(V(x)-V(z))\le C|x-z|^2.
$$
Use the touching ball just proved when $x\notin Z$, and the zero right side otherwise. The squared distance is locally Lipschitz so Grönwall applies. At points in $Z$, $p=0$ and its horizontal derivatives vanish by this invariance. Hence (1) gives $B=0$ on $Z$. Each radial lift from the zero lies in $Z$ and (4) forces $v=0$, again giving a prehorizon. This contradiction proves the claimed density.

**Why the boundary matters.** In five dimensions take $h$ Euclidean, $A=b x^1 dx^2$ and $X=b^2(x^1)^2/2$ with $b\ne0$. The only potentially nonzero Ricci component is
$R_{tt}=-\Delta X/2+B_{ij}B^{ij}/4=0$.
The full critical zero set contains a hypersurface, with $T$ spacelike on both sides. This local vacuum metric has no timelike end for $T$. It prevents using (1) alone to claim that every critical zero set has codimension at least two. The choices $A=0$, $h$ Euclidean and $X=\operatorname{Re}(x^1+i x^2)^m$ give vacuum examples with sign changes and arbitrarily high finite order. The metric with $A=0$, $h$ Euclidean and $X=0$ has prehorizons through every point. The exclusion in §4 genuinely uses the global hypotheses.

## 6. The uniform first-order estimate

Here is the analytic detail for (5). Work in the coordinates normalized at the center. Set $r=|y|$, $t=\log r$, $\theta=y/r$ in this section only. Denote the exterior-algebra Clifford symbol by $c(\xi)=\xi\wedge-\iota_{\xi^\sharp}$. Its square is $-|\xi|^2$ and it is skew-adjoint. Use a smooth orthonormal trivialization of the forms for $\widehat h$, equal to the Euclidean one at the center. Use the fixed product measure $dt\,d\theta$ with round spherical measure. Multiplication by $r c(dr)^{-1}$ puts $D$ in the form
$$
 \partial_t+\mathcal A(t)+\mathcal B(t)+R(t).
$$
Here $\mathcal A$ is a formally self-adjoint angular first-order operator, $\mathcal B$ is a formally skew-adjoint scalar angular first-order operator, and $R$ is order zero of size $O(r)$. We give the details of the decomposition.

* If $P_i$ is the spherical gradient of $\theta_i$, the angular term before symmetrization is $\sum_i c(dr)^{-1}c(dy^i)P_i$. By the Clifford relation the symmetric matrix part of each coefficient is a scalar. Its sum as a vector field is $O(r)$ because $\sum_i\theta_iP_i=0$. Skew-adjointize this scalar drift by adding half its divergence.
* Symmetrize the part with skew matrix coefficients to obtain $\mathcal A$. At $r=0$ its coefficients are $C_i=-c_0(\theta)c_0(dy^i)-\theta_i I$, with $c_0$ Euclidean. Their angular divergence vanishes. In fact $\sum_i\theta_i C_i=0$, $\operatorname{div}P_i=-(n-1)\theta_i$ and $\sum_i P_i C_i=-\sum_i c_0(dy^i-\theta_i\theta)c_0(dy^i)-(n-1)I=0$. The symmetrization errors are therefore $O(r)$, as are the lower-order terms in $rD$. Here $\theta$ in $c_0(\theta)$ denotes the Euclidean radial covector.
* Smoothness in $r,\theta$ makes the coefficients of $\partial_t\mathcal A$ and $\mathcal B$ of size $O(r)$ with any fixed finite number of angular derivatives. The commutator $[\mathcal A,\mathcal B]$ has order at most one with $O(r)$ coefficients because the principal coefficients of $\mathcal B$ are scalar. The symbol of $\mathcal A(0)$ on tangential covectors is $-c_0(\theta)c_0(\xi)$, invertible for $\xi\ne0$. The elliptic estimate on the compact sphere gives
  $$
   \|\nabla_\theta w\|\le C(\|\mathcal A(t)w\|+\|w\|).
  $$
  It suffices to use the estimate at zero and absorb the $O(r)$ perturbation. All constants here are uniform in the family of graphs in §3 by smooth dependence and compactness.

Use $\phi(t)=-t+e^{t/2}$ and $m=-\tau\phi'=\tau(1-\sqrt r/2)$. For a function with compact support in $0<r<r_*$ multiply by $e^{\tau\phi}$, calling the result $w$. For $S=\mathcal A+m$ and $L_0=\partial_t+\mathcal B$ we have
$$
 \|(L_0+S)w\|^2
 =\|L_0w\|^2+\|Sw\|^2+
 \langle([\mathcal A,\mathcal B]-\partial_t\mathcal A-m')w,w\rangle .
$$
These norms now integrate both variables. The two angular error terms are bounded together by
$$
 \tfrac12\|Sw\|^2+C\int r(1+\tau)|w|^2.
$$
This follows by the slice elliptic estimate, $\mathcal A w=Sw-mw$ and Young's inequality. Since $-m'=\tau\sqrt r/4$, shrink $r_*$ once, uniformly for $\tau\ge 1$. The $O(r)$ operator $R$ is also absorbed, giving
$$
 \tau\int \sqrt r\ e^{2\tau\phi}|U|^2
 \le C\int r^2 e^{2\tau\phi}|DU|^2. \tag{6}
$$
For the transport term, conjugation gives $\partial_t+1+m$. Expansion of the square yields the positive terms $(1+m)^2-m'$, hence
$$
 \tau^2\int e^{2\tau\phi}|v|^2
 \le C\int e^{2\tau\phi}|(\partial_t+1)v|^2. \tag{7}
$$

Apply (6)–(7) to a common cutoff of $U,v$, identically one below $r_*/2$ and zero above $3r_*/4$, with an additional inner cutoff at first. At fixed $\tau$, Taylor flatness removes the inner cutoff by taking it to $t=-\infty$ with bounded $t$-derivative. The $L^2r^2$ terms from (5) are absorbed by decreasing $r_*$ further. Only the fixed outer annulus remains on the right, bounded by a constant times $\exp(2\tau\phi(\log(r_*/2)))$. On any closed subannulus of $0<r<r_*/2$ the weight grows strictly faster. Letting $\tau$ tend to infinity gives the asserted uniform zero disk. Uniformity is required only for the radius.

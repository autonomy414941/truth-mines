# Four-point inscriptions on rapidly winding spiral arcs

Fix four distinct points in the plane. Every sufficiently small annulus of the spiral $r\exp(i r^{-p})$, $p>0$, contains at least $c h^{-3p}$ directly similar copies of these four points, where $h$ is the inner radius and the outer radius is $2h$. Each copy has diameter comparable to $h$. After any fixed linear deformation with unequal singular values the bound is $c h^{-4p}$ for every noncollinear template. The vertices all lie on the same arc. This gives a local quantitative square and rectangle theorem on the spiral singularities in Asano and Ike’s examples, including their non-Liouville-regular range.

The one-arm Fermat spiral has a different rectangle spectrum. The arm omits squares. For each fixed nonsquare aspect ratio, the total number of rectangles in the annulus $h<r<2h$ is asymptotic to a positive constant times $h^4$. An area formula below gives that constant. A fixed anisotropic linear stretch gives at least $c h^8$ squares in those same scales.

## Reusable core & next barrier

Four points of a variable directly similar copy have four radii and four angles about the spiral pole. An open set of attainable *phase differences* supplies three independent integers counting relative turns. With elliptical level sets, the four *absolute phases* can vary independently. A fixed-point argument preserves a whole box of attainable phases even when the radius and unwrapped angle both backtrack. The Jacobian arguments below decide when such a box exists. Earlier square-only winding arguments and the affine-arm square obstruction are credited in the [source comparison](sources-and-audit.md).

The missing step for general Jordan curves is a geometric substitute for a limiting winding profile with a full-dimensional phase image. Even for circular windings, quadratic phase in the radius forces a rank loss for rectangles. The arbitrary continuous square peg problem remains open.

## The annular theorem

Identify the plane with $\mathbb C$. A copy of $Q=(q_1,q_2,q_3,q_4)$ is the set of four points $c+d q_i$ for $d\ne0$. Reflections of a template are separate templates unless directly similar. Only vertices are required to lie on the arc; the parameters of the vertices may occur in any order.

Consider a family of continuous injective arcs on $1\le s\le2$, expressed as

$$
 \gamma(s)=z+h A\!\left(\rho(s)e^{i(Lg(s)+\omega)}\right),
 \qquad L\longrightarrow\infty,\qquad
 \|\rho-\mathrm{id}\|_\infty+\|g-f\|_\infty\longrightarrow0 .
$$

Here $h>0$, $z\in\mathbb C$, and $\omega\in\mathbb R$ may depend on the arc; $A$ is a fixed invertible real linear map. The real functions $\rho,g,f$ are continuous. The powers below use positive radii. Write $r(x)=|A^{-1}(x-z)|/h$.

**Theorem.** Fix a template $Q$ of four distinct points and an open interval $I\subset(1,2)$.

1. If $A$ is the identity and $f(s)=u+v s^b$, where $v\ne0$ and $b\in\mathbb R\setminus\{0,2\}$, each sufficiently advanced arc contains at least $c L^3$ distinct copies of $Q$ with all $r(x)\in I$. The four points may be collinear.
2. If $A$ has unequal singular values, $Q$ is noncollinear, and $f$ is strictly monotone on $I$, the corresponding bound is $cL^4$. This allows strictly monotone $f$ with derivative zero almost everywhere. Three points of $Q$ may be collinear.

In both cases the copies counted have diameter between $c_1h$ and $c_2h$ with $c,c_1,c_2>0$ depending on the fixed data. The bounds count vertex sets. Any Jordan curve containing the given arc inherits all these inscriptions. The proof only uses injectivity on the restricted parameter interval and uniform convergence on a compact subinterval of the chosen open interval containing the chart radii in its interior.

## From a chart of phases to inscribed figures

Translate by $-z$ and rescale by $1/h$. In the circular case use a three-dimensional chart of representatives $w_i(x)$ of directly similar labeled copies modulo rotation about zero. Write $r_i=|w_i|$, and choose local continuous arguments $\alpha_i=\arg w_i$. Suppose that at one chart point all $r_i\in I$ and
$$
 x\mapsto \Phi(x)=\big(f(r_j)-f(r_1)\big)_{j=2}^4
$$
has invertible derivative, with $f$ continuously differentiable here. For the elliptical case use the four parameters $x=(c,d)$ of $w_i=c+dq_i$. Write $r_i=|A^{-1}w_i|$, $\alpha_i=\arg(A^{-1}w_i)$; suppose that $x\mapsto(r_i)_{i=1}^4$ has invertible derivative with radii in $I$. Restrict to small charts with compact closure and $d$ bounded away from zero.

Use four extra variables $t_i\in I$. In either chart take as first four outputs the residuals $\rho(t_i)-r_i(x)$. In the circular case take the remaining three outputs to be
$$
 g(t_j)-g(t_1)-(\alpha_j(x)-\alpha_1(x))/L,\qquad j=2,3,4 .
$$
The limiting seven-dimensional map is locally invertible at $t_i=r_i(x)$. Indeed substitute $t_i=r_i(x)+y_i$ using the first four limiting outputs. At $y=0$ the derivative in $x$ of the last three outputs is $D\Phi$. In the elliptical case use four further outputs $g(t_i)+(\omega-\alpha_i(x))/L$, reducing $\omega$ modulo $2\pi$ to a bounded interval. The limiting eight-dimensional map is a local homeomorphism onto an open neighborhood. Its inverse first recovers $t_i$ from $f(t_i)$ and then recovers $x$ from the four radii $t_i-y_i$.

In each case choose a closed cube in the limiting image centered at the output of the chart point. In the coordinates of this cube the perturbed map is uniformly close to the identity. Every target $v$ in its concentric half-cube is attained once $L$ is sufficiently large and both uniform approximation errors are sufficiently small: the continuous map $u\mapsto v+u-F(u)$ sends the cube into itself and has a fixed point by Brouwer. Take the targets with first four coordinates zero and remaining coordinates $2\pi k/L$, $k\in\mathbb Z^m$, $m=3$ or $4$. Their number is at least $c' L^m$.

In the circular case rotate all $w_i$ by $Lg(t_1)+\omega-\alpha_1$; in the elliptical case use $w_i$ themselves. The equations put the four vertices exactly on the curve. For a fixed ordered copy, the parameters $t_i$ are unique by injectivity. Its representative modulo rotation is unique in the circular chart used below; in the elliptical chart two labeled vertices determine $c,d$. The chosen arguments therefore give just one vector $k$ per ordered copy. At most $4!$ orders have the same vertex set. Compactness of the restricted charts gives the claimed diameter bounds.

## Three independent relative turns

Represent a circular placement by $w_i=a(e+\delta q_i)$ with $a,\delta>0$, $e=(\cos\theta,\sin\theta)$. Indeed rotation makes the coefficient of $q_i$ positive, and then $a$ is the modulus of the translation. Take $a\in I$ and $\delta>0$ small. Constants and nonzero scalar factors in $f$ leave rank unchanged. For $f(s)=s^b$, write $\ell=a^b$, and let $\Delta$ subtract the first evaluation from the last three. The vector of differences is $\ell V$, where
$$
 V=\delta P+\delta^2 H+O(\delta^3),\qquad
 P=b\Delta(e\cdot q),\quad
 H=\tfrac b2\Delta\big(|q|^2+(b-2)(e\cdot q)^2\big).
$$
These are Taylor series of real analytic functions for small $\delta$, including after differentiating termwise.

Suppose the points span the plane affinely. There is a nonzero affine dependence $\eta$, unique up to scale: $\sum\eta_i=0,\ \sum\eta_iq_i=0$. Put $M=\sum\eta_i q_iq_i^T$. Then $M\ne0$. To see this, fix any target point. Of the other three, some pair lies on a line avoiding the target, since otherwise all four points would be collinear. Multiply an equation of that line by an equation of a line through the remaining point avoiding the target. The resulting quadratic vanishes at the three other points and is nonzero at the target. If $M=0$, $\eta$ would annihilate this quadratic for every target, forcing every $\eta_i=0$.

The vectors $P,\partial_\theta P$ span the differences of linear evaluations. Modulo this plane the component of $H$ is tested by
$\operatorname{tr}M+(b-2)e^TMe$. If this vanished for every $e$, the assumption $b\ne2$ would force $M=mI_2$, and then $bm=0$, impossible. Choose $e$ giving a nonzero value. In the three-column determinant for $(\ell,\theta,\delta)$, replace $\partial_\delta V$ by $\partial_\delta V-V/\delta=\delta H+O(\delta^2)$. The coefficient at order $\delta^3$, up to a nonzero factor, is $\det(P,\partial_\theta P,H)\ne0$. This constructs the required chart in every $I$.

For collinear points, a direct similarity of the template makes $q_i=t_i$ real and distinct. Write $u=\cos\theta\in(-1,1)$ on a local branch. The three vectors $\Delta t^j,\ 1\le j\le3$, are a basis by the Vandermonde determinant. The coefficient of $\delta^j t_i^j$ in $(1+2u\delta t_i+\delta^2t_i^2)^{b/2}$ for $j=1,2,3$ is respectively
$$
 A_1=bu,\quad A_2=\tfrac b2(1+(b-2)u^2),\quad
 A_3=\tfrac{b(b-2)}6(3u+(b-4)u^3).
$$
In this basis the differences have entries $\ell(\delta^j A_j+O(\delta^4))$. Differentiate in $\log\ell,\log\delta,u$; after division of row $j$ by $\ell\delta^j$ the rows tend to $(A_j,jA_j,A'_j)$. Their determinant is $A_1A_2A_3\,\partial_u\log|A_1A_3/A_2^2|$ wherever the factors are nonzero. The ratio has a nonzero quadratic leading term at $u=0$ since $b\ne0,2$. Fix a sufficiently small positive $u$, then a sufficiently small positive $\delta$. The three relative phases have full rank here as well.

## Four independent absolute turns

Set $B=A^{-T}A^{-1}$ and use $D=\lambda R_\theta$, the matrix for multiplication by $d$. The eigenvalues of $B$ are positive and distinct. Write $C=c^TBc>0,\ X=2D^TBc,\ B_\theta=R_\theta^TBR_\theta$. These give coordinates $(C,X,\theta)$ for $X\ne0$: take $\lambda^2=X^TB_\theta^{-1}X/(4C)$, $\lambda>0$, and solve the equation for $c$. The four squared elliptical radii are
$$
 S_i=C+X\cdot q_i+
       \frac{X^TB_\theta^{-1}X}{4C}\,q_i^TB_\theta q_i .
$$
Choose $\sqrt C\in I$, $X=t v$ with $v$ any unit vector. As $t\to0$, the first three Jacobian columns tend to the evaluations of $1,q_x,q_y$. Divide the fourth column by $t^2$. Its pairing with the affine dependence $\eta$ above is
$$
 \frac{1}{4C}\frac{d}{d\theta}
 \left[(v^TB_\theta^{-1}v)\operatorname{tr}(B_\theta M)\right].
$$
The first factor in brackets is positive and has a nonzero harmonic of frequency two. The second is a constant plus a harmonic of frequency two. If that harmonic is nonzero their product has a nonzero fourth harmonic (the two positive-frequency coefficients multiply). If it vanishes, diagonalizing $B$ shows the traceless part of $M$ vanishes, so $M=mI_2$ with $m\ne0$; then the second factor is a nonzero constant. The product thus has a nonzero derivative somewhere. At this angle the four columns are independent for sufficiently small $t>0$. Taking square roots preserves rank. This proves the second assertion of the theorem. For a collinear template parametrized by real coordinates, the squared elliptical radii evaluate one quadratic polynomial at the four coordinates. The radius map then has rank at most three.

## An elliptical criterion without a limiting profile

The four-radius chart also gives a finite criterion for a single simple arc. Fix a noncollinear template and a linear map $A$ with unequal singular values. Choose a closed box $J_1\times\cdots\times J_4\subset I^4$, with nonempty interior, in the image of one regular radius chart. Write $w_i(r)=c(r)+d(r)q_i$ for its inverse placements and choose bounded continuous branches $\alpha_i(r)=\arg(A^{-1}w_i(r))/(2\pi)$, measured in turns. The box can be made small enough that the diameters of these placements have a positive lower bound.

Suppose a single embedded arc has four parametrized subarcs $A(R_i(t)e^{2\pi i T_i(t)})$, $0\le t\le1$, continuous with $R_i(t)\in J_i$. Each subarc may be traversed in either direction. Write $a_i=\min\alpha_i,\ b_i=\max\alpha_i$ on the box, and reverse the individual parameters as necessary so that $T_i(0)\le T_i(1)$. There are at least
$$
 \frac1{24}\prod_{i=1}^4
 \#\left(\mathbb Z\cap[T_i(0)-a_i,\ T_i(1)-b_i]\right)
$$
distinct copies. Arbitrary phase histories between the two ends are allowed. In particular four radial windows with at least $N$ net turns each give a quartic bound as $N$ grows. The windows and inverse chart are fixed.

For any integer vector $k$ in the product, use the variables $t=(t_i)$ and set $r=(R_i(t_i))_{i=1}^4$. The continuous residual $G_i=T_i(t_i)-\alpha_i(r)-k_i$ is nonpositive on $t_i=0$ and nonnegative on $t_i=1$. Projecting $t-G(t)$ onto the unit cube coordinatewise and applying Brouwer gives a fixed point; the face signs force every residual there to vanish. All four points are then on the arc. For each assigned subarc an ordered placement fixes its times by injectivity, hence fixes its labels. Dividing by $4!$ proves the claim. In the annular theorem this argument even allows a continuous $f$ that varies somewhere in the interior of *each* of the four windows. Choose endpoints of distinct $f$-values inside each window. Uniform convergence keeps each traversed radius in its window and gives a net phase change of order $L$.

## Applications to singular Jordan arcs

For $\gamma(r)=r e^{i\psi(r)}$ with continuous real phase $\psi$, suppose $\psi(h)\to+\infty$ and $\psi(hs)/\psi(h)\to s^{-p}$ uniformly on $[1,2]$, with $p>0$. Take $L=\psi(h)$. Every sufficiently small annulus $h<r<2h$ supplies at least $c\psi(h)^3$ copies of each fixed template, all of diameter comparable to $h$. If $A$ has unequal singular values, the image of this arc in the elliptical annulus $A\{h<|x|<2h\}$ contains at least $c\psi(h)^4$ copies of a noncollinear template. For example, the power spiral, its rotation by $\pi$, their common tip, and a semicircle connecting their outer endpoints on the outer boundary form a Jordan curve.

The outward Archimedean spiral $\gamma(r)=r e^{ir}$ gives another instance by taking $h\to\infty,\ L=h,\ f(s)=s$. In every sufficiently distant annulus $h<r<2h$ it inscribes at least $c h^3$ copies of *each* prescribed four-point template. This strengthens the square existence question for the unclosed spiral raised in 2021 to a count for every four-point template. [Original question and numerical examples](https://mathoverflow.net/questions/398072)

**An arc of infinite length on every subinterval.** Put $n_j=2^{j^2}$ and $W(r)=\sum_{j\ge1}2^{-j}\cos(2\pi n_j r)$. The spiral of phase $\psi(r)=r^{-p}+W(r)$ is embedded by its radius and has the same limiting profile as $r^{-p}$, by boundedness of $W$. It has infinite length on every nontrivial radial interval. Indeed, on a fixed compact interval away from zero consider consecutive mesh points $k/(2n_j)$. All higher cosine terms have the same value at both points, while the $j$-th term changes by $2^{1-j}$ in absolute value. The total change of the lower terms and the smooth background is bounded by $(C+2\pi n_{j-1})/(2n_j)=o(2^{-j})$ there. For large $j$ the angular increments thus have magnitude at least $2^{-j}$ and less than $\pi$. The corresponding chord has length at least $2r_{\min}|\Delta\psi|/\pi$, by the cosine rule. Summing over the mesh gives unbounded polygonal length. Consequently even the full cubic inscription count on a single small annulus can hold on an arc with no rectifiable subarc of positive length.

Asano and Ike study $r(\vartheta)=\vartheta^{-\alpha}(\log\vartheta)^{-\beta}$. For $\alpha>0$ take the decreasing tail and write $\psi$ for its inverse. The ratio $r(Lt)/r(L)$ converges to $t^{-\alpha}$ uniformly on compact positive $t$-intervals by direct division. On a compact interval containing the inverse image of $[1,2]$ in its interior, strict monotonicity and uniform continuity of the limiting inverse imply uniform convergence of the inverses (sandwich between nearby argument values). This gives $p=1/\alpha$. In particular, the cubic count applies throughout the non-Liouville-regular range of this family with $\alpha>0$, namely $2\alpha<1$ or $2\alpha=1,\ 2\beta\le1$. In their Lemma 6.5 the inward branch is $\kappa(\vartheta)=R(1/2-\vartheta/(8\pi N))e^{i(\vartheta+\pi)}$ for $0\le\vartheta\le2\pi N$. Taking $h=R/4$ gives $g(s)=2\pi(2-s)$, $L=N$, up to an angle offset. Each inward branch has at least $cN^3$ copies once $N\ge N_0(Q,I)$. One may perform their endpoint smoothings outside the fixed interior subannulus used for the count; this gives the same conclusion on the resulting coils of Proposition 6.6. [Asano–Ike, Theorem 6.3, Lemma 6.5 and Proposition 6.6](https://arxiv.org/pdf/2609.11598v3)

## The rectangle spectrum of a Fermat spiral arm

**Theorem.** The single arm $r e^{ir^2}$, $r\ge0$, inscribes rectangles of precisely the nonsquare similarity classes. For each fixed nonsquare rectangle, the annulus $h<r<2h$ contains at least $c h^4$ distinct copies of diameter comparable to $h$ for all sufficiently large $h$. The total number, including copies of every diameter, is asymptotic to $C_\theta h^4$ with the positive coefficient given below. Every linear deformation with unequal singular values has at least $c h^8$ copies of each fixed noncollinear four-point template there, with radii measured before deformation. In particular a deformation arbitrarily close to the identity can produce the quartic-in-turns square count.

The square exclusion was already recorded for affine squared radius as a function of angle. Here is its argument. Write the square as $c+d,c-d,c+id,c-id$. Opposite pairs have equal sums of squared moduli. On the Fermat arm this makes their summed arguments equal modulo $2\pi$, so $(c^2-d^2)/(c^2+d^2)$ is positive real if no vertex is zero. Consequently $(c/d)^2$ is real, and $c/d$ is real or purely imaginary. One opposite pair then has equal radii. That pair cannot consist of distinct points on a single-valued radial graph. A square with a vertex at zero has its two neighbors at the same radius and is excluded as well. [Earlier proof for the affine arm](https://tangled.org/zzstoatzz.io/notes/blob/bd1daa7761bbe44c52cf2f8f7cc8791106227dbd/math/geometry/squares-on-bursts.md)

For existence, represent a nonsquare rectangle by $q=(u,-u,v,-v)$ with $u=e^{i\theta},\ v=e^{-i\theta}$, $0<\theta<\pi/2,\ \theta\ne\pi/4$. In the normalized annulus the phase is $Lr^2$, $L=h^2$. Take the representatives $w_i=d(\zeta(t)+q_i)$, $d>0$, on a smooth square-root branch
$$
 \zeta(t)^2=\cos(2\theta)+it,\qquad t>\sin(2\theta).
$$
For large fixed $t$ choose $d$ so that all $r_i=|w_i|$ belong to $(1,2)$: one may center $d|\zeta|$ at $3/2$. The ratio $w_1w_2/(w_3w_4)=(t-\sin(2\theta))/(t+\sin(2\theta))$ is strictly positive. Choose local arguments $\alpha_i$ with $\alpha_1+\alpha_2=\alpha_3+\alpha_4$. Also $r_1^2+r_2^2=r_3^2+r_4^2$. Thus if the two relative phases for $j=2,3$,
$$
 L(r_j^2-r_1^2)-(\alpha_j-\alpha_1),
$$
are multiples of $2\pi$, the phase for $j=4$ automatically is one too.

The two opposite squared-radius differences form the vector
$$
 (r_1^2-r_2^2,r_3^2-r_4^2)
   =4d^2(\zeta\cdot u,\zeta\cdot v).
$$
The real linear map on the right applied to $d^2\zeta$ is invertible. The argument of $\zeta$ has derivative $\cos(2\theta)/(2(\cos^2(2\theta)+t^2))\ne0$, so $d,t\mapsto d^2\zeta(t)$ has rank two. The two differences relative to vertex 1 are an invertible linear recombination of the two opposite differences by the equal-sums identity. On a compact two-dimensional chart in these coordinates the angle correction divided by $L$ tends uniformly to zero. The cube argument therefore supplies at least $c L^2$ relative integer pairs, with one common rotation aligning vertex 1. Injectivity and the finite relabeling bound apply as before. Finally the elliptical assertion follows from the annular theorem with the strictly increasing profile $s^2$.

**Upper bound across the entire annulus.** Write $a=\zeta\cdot u$, $b=\zeta\cdot v$, and $\kappa=b/a$. We now use actual radii, with $d>0$ in the original units. Every inscribed rectangle in the annulus, after removing a common rotation, has the form $d(\zeta+q_i)$. The opposite product ratio must be positive, as in the exclusion proof. Since $u^2,v^2$ have the same real part and different imaginary parts, this requires $\zeta^2=\cos(2\theta)+it$ with $|t|>\sin(2\theta)$. The two choices of square root on each of these two intervals give four branches. On each branch $a\ne0$: if $\zeta=i x u$ for $x$ real, taking real parts of the square would give $-x^2\cos(2\theta)=\cos(2\theta)$. The function $\kappa$ is a smooth coordinate on that branch. Indeed the direction angle of $\zeta$ has nonzero derivative in $t$, and the ratio of its projections on $v,u$ has nonzero angular derivative because $u,v$ are independent.

Choose continuous arguments
$$
 U=\arg((\zeta+u)/(\zeta-u)),\qquad V=\arg((\zeta+v)/(\zeta-v))
$$
with limit zero as $|t|\to\infty$. Both stay bounded. At the finite endpoint each nonzero factor has a limiting argument; a vanishing factor has a simple zero in $t$ since $\zeta'=i/(2\zeta)\ne0$. Opposite-pair equations on the Fermat arm give $4d^2a=U+2\pi k$ and $4d^2b=V+2\pi j$. Each squared-radius difference has absolute value less than $3h^2$, so both integers are $O_\theta(1+h^2)$ in magnitude. Eliminating $d$ leaves a line intersection
$$
 W(\kappa):=V-\kappa U=2\pi(\kappa k-j).
$$
Each root fixes $d$ by the first equation and fixes the common rotation by the first vertex.

There is a finite bound depending only on the branch and the shape for the number of intersections of $W$ with *any* line. To see this, the real coordinates of $\zeta$ are algebraic functions of $\kappa$. In coordinates $\zeta=(x+iy)u$, the ratio $y/x$ is affine in $\kappa$ since $v/u=e^{-2i\theta}$, and $\Re(\zeta^2)=\cos(2\theta)$ then determines $x^2$ rationally. Derivatives in $\kappa$ of $U,V$ are algebraic by $d\arg Z=\Im(dZ/Z)$. Consequently $W''=V''-2U'-\kappa U''$ is algebraic. An algebraic function that is not identically zero has finitely many zeros on this analytic branch: a minimal polynomial relation over the rational functions has nonzero constant coefficient, so zeros can only occur among its finitely many roots or poles after clearing denominators.

To rule out $W''\equiv0$, let $R=|\zeta|\to\infty$ and $\phi=\arg\zeta\to\phi_0$, where $\phi_0$ equals $\pi/4$ or $-\pi/4$ modulo $\pi$. Since $R^2\cos(2\phi)=\cos(2\theta)$ and $\cos(\theta-\phi_0)\ne0$, we have $\kappa-\kappa_\infty=O(R^{-2})$. Expanding the two arguments at infinity gives
$$
 W=\frac{2\sin(-2\theta)}{R\cos(\theta-\phi)}+O(R^{-3}).
$$
Indeed the first terms of $U,V$ are $2\Im(u e^{-i\phi})/R$ and $2\Im(v e^{-i\phi})/R$. Their displayed combination tends to zero with a nonzero coefficient of $R^{-1}$, whereas an affine function vanishing at $\kappa_\infty$ would be $O(R^{-2})$. Rolle's theorem now bounds the number of roots for every line by two plus the number of zeros of $W''$. The four branches and $O_\theta((1+h^2)^2)$ integer pairs give the asserted upper bound, even when counting arbitrarily small rectangles.

**Leading coefficient.** The upper-bound proof also determines the asymptotic number $N_\theta(h)$ of unordered rectangles of this shape. On each of the four branches $\sigma$, return to normalized scale $\delta=d/h$ and let $D_\sigma$ be the following bounded region of squared-radius differences:
$$
 D_\sigma=\{4\delta^2(a,b):\ \zeta\in\sigma,\ \delta>0,\
                       1<\delta|\zeta+q_i|<2\ \text{for all }i\}.
$$
Then, with planar area denoted by $|D_\sigma|$,
$$
 N_\theta(h)=\frac{\sum_\sigma |D_\sigma|}{4(2\pi)^2}\,h^4+o_\theta(h^4).
$$
Indeed $\kappa=b/a$ determines $\zeta$ on each branch, and then the first difference determines $\delta$. These and their inverses are smooth in the interior; thus $D_\sigma$ is an open chart. At least one has positive area by the lower-bound construction. Each region is Jordan measurable. In a direction of slope $\kappa$ the admissible $\delta$ form the interval between $1/\min_i|\zeta+q_i|$ and $2/\max_i|\zeta+q_i|$, empty if the lower endpoint is at least the upper one. As functions of the interior direction these endpoints are continuous. Each ray in an interior direction therefore meets the boundary at at most two points away from zero, including where the interval closes. The two limiting directions, together with the origin, have area zero. Polar integration proves the assertion.

Choose the individual arguments of $\zeta+q_i$ to tend to the same direction angle at infinity along the branch. Their sums over opposite pairs agree throughout the branch since their product ratio is positive. The differences are the branches $U,V$ above. Consequently the four phases $h^2\delta^2|\zeta+q_i|^2-\arg(\zeta+q_i)$ have equal opposite-pair sums. When the two opposite-pair differences are $2\pi k,2\pi j$, all four phases agree modulo $2\pi$ exactly when $k\equiv j\bmod 2$. This makes the earlier necessary equations sufficient, with exactly one common rotation. In the $y\in D_\sigma$ coordinates the two equations are
$$
 y-(U,V)/h^2=2\pi(k,j)/h^2 .
$$

The correction is bounded throughout the region and has bounded derivative on every compact cube in its interior. In a fixed such cube, every target at distance more than $C/h^2$ from the faces has exactly one preimage for large $h$, by the fixed-point argument and the Lipschitz bound. Uniform boundedness of the correction rules out additional preimages from outside the cube for these targets. The parity sublattice has index two, so its scaled point density is $h^4/(2(2\pi)^2)$. To pass to the whole region, take finitely many cubes of disjoint interiors inside it with omitted area less than $\varepsilon$. Jordan measurability gives this approximation and bounds the number of remaining targets in the $O(h^{-2})$ neighborhood of the omitted set and cube faces by $(O(\varepsilon)+o(1))h^4$: equivalently, first use a fixed grid cover of the leftover closure, then let the mesh tend to zero. The uniform intersection bound controls all their multiplicities. Taking $\varepsilon\to0$ gives the leading term for each branch. Each unordered nonsquare rectangle has exactly two direct-similarity labelings of the prescribed ordered template, related by a half-turn. Dividing the sum by two gives the stated coefficient.

For a four-point template spanning the plane and lying on no circle the same circular quadratic phase gives at least $cL^3=ch^6$ copies in the annulus. In the gauge $d>0$ its relative squared radii are $2d\,c\cdot\Delta q+d^2\Delta|q|^2$. The three coefficient coordinates $(2d c_x,2d c_y,d^2)$ are free. The three difference vectors are independent precisely because a relation between the evaluations of $1,q_x,q_y,|q|^2$ would put the template on a line or a circle. Choose small $d>0$ and $|c|\in(1,2)$, then apply the three-dimensional chart argument.

## What determines the exponent

**Circular rectangles.** For a rectangle choose the four template points $u,-u,v,-v$ with $u,v$ independent unit vectors. For a differentiable phase $f(r)=F(r^2)$ on an open radial interval, assume $F$ is $C^1$ with $F'\ne0$, and put $H=1/F'$ on the squared interval. A chart of full relative phase rank exists in that interval if and only if $H$ is nonaffine there.

Indeed, the squared radii satisfy $s_1+s_2=s_3+s_4$. After removing rotation write the placement as $c+dq_i,\ d>0$; the radii squared are $S+a,S-a,S+b,S-b$, where $S=|c|^2+d^2,\ a=2d\,c\cdot u,\ b=2d\,c\cdot v$. These are free coordinates near $c=0,\ d=\sqrt S$ for each interior $S$, since $u,v$ are independent. On the squared-radii hyperplane, the kernel of the derivative of the phase-difference map consists of vectors proportional to $(H(s_i))_i$ lying in its tangent space. Thus at a free placement the rank is three exactly when $H(S+a)+H(S-a)\ne H(S+b)+H(S-b)$. If there are no such placements, fix an interior $S_0$. The coordinate image contains a product of open intervals centered at $(S_0,0,0)$. Set $b=0$; for any two nearby arguments take $S$ to be their midpoint and $a$ their half-difference. The midpoint equation for all pairs in this smaller interval implies local affinity by dyadic interpolation and continuity. Overlapping intervals imply affinity throughout. Conversely an affine $H$ makes the hyperplane derivative rank deficient everywhere, including at placements where the radii themselves fail to be free. For $F(s)=s$ the equality of sums even restricts the winding lattice: on a bounded argument chart a signed sum of relative labels is bounded independently of $L$ for the exact phase, leaving $O(L^2)$ possible triples. This is a statement about labels, with no bound on the multiplicity of a single label.

**Local counts for smooth exact phases.** For $\rho(s)=s,\ g=f$, use a closed axis-parallel cube $U$ in the regular phase chart. In the elliptical case assume here also that $f$ is $C^1$ with nowhere-zero derivative on the chosen neighborhood. Eliminating the four times, the finite phase map in phase coordinates is $y\mapsto y+b_L(y)/L$, where $b_L$ and its derivative are uniformly bounded (only a constant angle offset can depend on $L$). Its Lipschitz perturbation from the identity has constant less than one for large $L$; hence the map is injective. Its image lies between the cubes obtained by shrinking and enlarging $U$ by $O(1/L)$ in each coordinate, by the same fixed-point argument. Counting lattice points proves that the number of ordered solutions represented in this chart is
$$
 \frac{\operatorname{vol}_m(U)}{(2\pi)^m} L^m+O(L^{m-1}).
$$
This establishes the local growth exponent. Global upper bounds for inscriptions, or upper bounds for rough perturbations, do not follow from the chart.

**Five vertices.** On the power spiral including its tip almost every ordered five-point template, in the usual six-dimensional normalized shape coordinates, is absent. Normalize the first two distinct vertices to $0,1$ by a direct similarity. The three other normalized complex coordinates are smooth functions of five positive radial parameters as long as the first two vertices differ. This domain has a countable cover by compact cubes on each of which the map is Lipschitz. A Lipschitz image of a bounded five-dimensional cube has zero six-dimensional volume, by subdividing into cubes of side $1/n$ and summing $O(n^5)n^{-6}$. Strata with one tip have only four positive parameters and the same argument applies. Universal four-point inscription is therefore maximal in the number of vertices for this example.

## A square count with explicit constants

Consider $A=\operatorname{diag}(1,1/2)$ and the arc $A(r e^{2\pi i N r^2})$, $1\le r\le2$, with integer $N\ge400$. Every integer vector satisfying $|k_i/N-5/4|\le1/100$ gives a different inscribed square. For $N=10\,000$ this gives at least **1,632,240,801 squares**.

Use the ordered square $q=(1,i,-1,-i)$ and set $c=0,\ d=(1+i)/2$ at the center of the placement chart. For displacements $v=(\Re c,\Im c,\Re(d-(1+i)/2),\Im(d-(1+i)/2))$ in the cube $\|v\|_\infty\le1/40$, direct expansion gives $S_i=|A^{-1}(c+dq_i)|^2=5/4+(Jv)_i+Q_i(v)$, where
$$
 J=\begin{pmatrix}1&4&1&4\\-1&4&4&1\\-1&-4&1&4\\1&-4&4&1\end{pmatrix},
 \qquad \|J^{-1}\|_\infty=1,\qquad 0\le Q_i\le20/40^2=1/80 .
$$
The last bound follows by bounding each displacement coordinate of $c+dq_i$ by $2/40$ before applying $A^{-1}$. Take $\alpha_i=\arg(A^{-1}(c+dq_i))/(2\pi)$ continuously with $|\alpha_i|<1$, possible since all four points stay in their original open quadrants. For each specified $k$ the map
$$
 v\longmapsto J^{-1}\left(k/N-\tfrac54{\bf1}+\alpha(v)/N-Q(v)\right)
$$
sends the cube into itself because $1/100+1/400+1/80=1/40$. A fixed point satisfies $N S_i=k_i+\alpha_i$; the label and argument bounds give $1.2375<S_i=(k_i+\alpha_i)/N<1.2625$, so $r_i=\sqrt{S_i}$ is in the parameter domain. The angle identity places each vertex on the arc. A relabeling of the same square allowed by direct similarity multiplies $d$ by a quarter-turn power; only one of these lies in this chart. Thus every vector gives a distinct unordered square. There are $201$ choices per coordinate at $N=10\,000$.

[Primary sources and independent audit](sources-and-audit.md) · [Uncached prior-art report](prior-work.md) · [Exact arithmetic verifier](verify_spiral_inscriptions.py) · [Independent collinear determinant verifier](independent_collinear_rank.py) · [Clean-room square certificate](independent_square_certificate.py)

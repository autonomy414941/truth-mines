# A slow displacement of the blocked Wilson marginal by oscillating gauge tests

30 December 2026, w-9c5a. Proof for review. The direct smooth shift of the bare distribution in [the Fisher comparison](fisher.md) has an error of order $m^2/B$ at stride $m$. We first go to an intermediate grid of spacing $h$, and **there** shift the marginal over a distance scale $r=m/h$. Two inputs are important. The full marginal Hessian has a local comparison on typical pins. A gauge identity at nonzero frequencies plus interpolation from those frequencies makes the comparison useful near momentum zero even without an entrywise error of order $1/B$.

## 1. Result

Use the isotropic homogeneous positive-sector periodic 4D SU(2) Wilson law at $B=\beta\to\infty$ with $g=B^{-1/2}$. Use $J\ge1$ normalized centered 81-shift steps with $c B\le\kappa_j\le C B$ and independent shortest connectors as in [the action calculation](residual.md). Let $V=U^J$, $h=2^J$, and let $r$ be dyadic. We assume
\[
  h\asymp B^a,\quad r\asymp B^b,\quad
  0<a<1/4,\quad b>0,\quad 2/5<a+b<1,\quad b+a/3<1/2 .
 \tag{1}
\]
Use periods divisible by $h$ and at least $C_0 m$ with $m=h r$, $C_0$ sufficiently large depending on the support shapes below. Constants may depend on the strict margins in (1). A polynomial in $1+\log B$ is denoted by $P$ and can increase finitely often. We call an error negligible when it is $O_D(B^{-D})$ for every fixed $D$, with constants uniform in the periods.

Write $S_h(V)$ for the negative log **probability density** of this intermediate field. Use smooth interpolated frames $H_x(V)$ on a box of side $C r$ around a fixed test patch, as in Section 2 below. For a smooth compactly supported scalar profile $p$ and a fixed unit color $c$ put, on the intermediate grid,
\[
     w_{x,\mu}=\mathbf1_{\mu=i} r^{-1}p(x/r)c,\qquad
        X_e=g\,\bar H_x w_{x,\mu} H_x \quad(e=(x,\mu)).
\]
Here and below a quaternion generator is applied by left multiplication. Denote the resulting vector field by $X$. Define $H_{\rm cl}$ to be the Hessian at the identity of the minimum of
\[
   \mathcal E=S(U^0)+\sum_{j<J}(\kappa_j/B)
                 \sum_e(|M_e^j|-\langle M_e^j,U_e^{j+1}\rangle)
\]
over the input variables with fixed terminal links. The bare action $S$ sums $1-\operatorname{Re}U_p$ over positive faces.

**Theorem.** The full marginal score of this displacement satisfies
\[
        \mathbb E (X S_h-\operatorname{div} X)^2
                =H_{\rm cl}(w,w)+o(1)\ \le\ C_p .
 \tag{2}
\]
The divergence is for product Haar. In particular the bound is independent of both strides and of the volume. One may add a fixed number of such displacements for the upper bound by the triangle inequality. No assumption on a macroscopically good exterior, mixing of the marginal or positivity of a blocked transfer matrix enters the proof. The number $J$ in this result still has order $\log B$.

## 2. Two frames and the coarse link estimate

Use the interpolated frames of Section 2 of [the curvature comparison](undifferenced.md), first on the bare box of side $C m$ with bounded extra margins. These frames, denoted $H^0$, are inherited at all retained vertices. Each is a convex mean of path products, radially normalized smoothly, exactly to unit length above norm $3/4$. Each path has a bounded number of straight runs of length $O(d)$ at each dyadic spacing $d$. Use nested boxes large enough for the relevant paths on the intermediate grid. By [the run estimate](runs.md), which uses the rectangle bound of w-7d21, *The signed replica estimate XXXIV*, at `d972e7ff973b` on `ym-gear1-shell-7d21`, with negligible failure the frames are unit and the level-$j$ link chords in these frames are at most $P\sqrt{2^j/B}$. The cited proof applies on the whole box since there are only polynomially many links, $m\log^3 B=o(B)$, and all the individual failure estimates can use a logarithmic moment or threshold of sufficiently large constant. For negligibility with a single power of the logarithm in the threshold, use an extra factor $1+\log B$ so each fixed required constant fits eventually.

We will need the following extra consequence, simultaneously on the box in the $H^0$ frames:
\[
             |1-V_{[x,x+d e_\mu]}|\le P\sqrt{d h/B},
                           \qquad 1\le d\le C r .
 \tag{3}
\]
To verify it, use the linear expansion (3) in the run estimate and the uniform control in Section 4 there. At each $V$ link the nonlinear error in **unscaled** imaginary coordinates is at most $P h/B$ outside negligible events, by summing the quadratic errors on the simultaneous good set. For the sum over a straight run of $d$ links, the endpoint gradient terms in (7) there telescope. The terms on the bare links use the convex averages of sums over straight runs of length $dh$, and bounded sums of endpoint terms with shorter runs of dyadic lengths at most $h$. By (5)–(6) there and the union bound these cost at most $P\sqrt{dh/B}$. For the innovations, at each level the deterministic row of the run sum has Euclidean norm at most $C\sqrt d$. Indeed each individual link row has bounded second norm, and a single input appears in only a bounded number of these rows by finite propagation in terminal units. Conditional subgaussianity and summation over the $J$ levels suffice. The summed nonlinear error $P d h/B$ fits the bound. Thus the sum of imaginary increments on every subrun has the claimed size. The real deficits have total at most $P d h/B$ by the link chord bound. A binary induction gives (3) for products: if the two child chords are bounded by $2P\sqrt{d h/B}$, the product-minus-sum error at that node is at most $4P^2 d h/B$. Sum within each generation and over $O(\log(2d))$ generations, choosing $P$ first for the linear sums. The error is absorbed since any polylogarithm times $\sqrt{m/B}$ tends to zero.

Now construct $H_x=H_x(V)$ by the same interpolation using **only $V$**, with top spacing comparable to $r$ and a common root $o$ on that lattice. In the inherited frames (3) and summation on the paths put all these products within $P\sqrt{m/B}$ of 1. In particular
\[
                |H^0_{ho}\,H_x\,\bar H^0_{hx}-1|
                                     \le P\sqrt{m/B}.
 \tag{4}
\]
Also, in the new $H$ frames,
\[
                  |1-\widehat V_e|\le d_V=B^{2\zeta} h^{1/3} g,
                   \qquad \widehat V_e=H_x V_e\bar H_{x+e_\mu},
 \tag{5}
\]
with negligible failure for any fixed $\zeta>0$. To prove this improvement over the single-link bound in (3), all intermediate plaquette chords at stride $h$ are at most $B^\zeta g$ except on a negligible event by the all-fixed-moment result in [the three-correction proof](three_tenths.md). Its period requirement holds by (1). A rectangle at intermediate length scale $d$ costs at most $C B^\zeta g d^2$ by filling, or $P g\sqrt{dh}$ by (3). For the maximum mismatch $b_d$ of the **unnormalized** interpolated frames across a $d$-grid edge, longitudinal rounding and shared transverse rounding give
\[
     b_d\le b_{2d}/2+C B^\zeta g\min(d^2,\sqrt{dh}),
\]
absorbing polylogarithms. Indeed the two rounded ends agree with probability $1/2$ and otherwise differ by one coarse edge. Reordering the two short connectors and the segment costs boundedly many such rectangles. The initial mismatch is at most $P\sqrt{m/B}$ by (3). Sum $\min(d,\sqrt{h/d})$ over dyadic $d$, splitting at $h^{1/3}$. The sum is $O(h^{1/3})$. The final radial normalization is uniformly Lipschitz and equivariant, proving (5).

We choose $\zeta$ sufficiently small throughout. In particular $r d_V$ tends to zero by a power, as does
\[
                         d_F=B^{2\zeta}h^2g .
 \tag{6}
\]
The estimate (4) will matter when returning to the bare links.


## 3. Conditional coordinates and good regions

We give a local version of the estimates needed for the **actual conditional law given all of $V$**. The observation box below may be enlarged by fixed margins proportional to $r$, which dominate any of the polylogarithmic widths used below. All probabilities in this section are for the joint law or the indicated conditional law.

After fixing $V$, gauge it by $H$ on the unit event in the box. On failure or beyond that box use arbitrary measurable unit extensions. Extend the gauge to all the necessary finer vertices. We can discard the tree variables of each finer grid while retaining all observables invariant under changes of the integrated vertex gauges fixing the retained vertices. In particular this includes the means $M_e^{J-1}$ at the last transition, since their endpoints are retained. It also includes any function of the original links invariant under those changes.

Here is the coordinate choice. Use the identity as reference throughout the patch. In the notation of (5)–(6) of the action calculation put
\[
 z_J=\log\widehat V,\qquad z_j=\mathcal I^0_j z_{j+1}+u_j .
 \tag{7}
\]
On links $U^j=\exp z_j$, $\mathcal I^0$ assigns half the multilinear interpolation in the three transverse coordinates, with the same value on both halves of a coarse parallel link. On the coordinate-order tree rooted at each even vertex put $u_j=0$. Use the remaining entries as free variables. To have a global prescription, take a smooth bounded extension $\ell$ of the logarithm from a small neighborhood of 1, and use $\mathcal I^0\ell(U^{j+1})$ in place of the interpolation on the right, even for free edges. The tree logarithms are always in the identity chart by choosing $\ell$ of small norm. On free edges use ordinary group Haar before passing to free principal logarithms and subtracting the interpolation. Thus outside the small region the exact domain of the free entries is still included. The gauge change and unit triangular Jacobian follow as in Section 2 of the action calculation, descending from the coarsest grid. With smooth $\ell$ this also gives coordinates using free **group** links, with product Haar and smooth tree values everywhere. In the small region (7) is exact.

Group the free $u$ entries into cells $u[x]$ of side one in intermediate units. There are $147(h^4-1)/15$ real entries per cell. The dependence radius in these units of any input link on the cells is bounded absolutely, since the radii at finer levels sum geometrically. This includes the free log domain conditions. The density in the small region, up to constants, is
\[
      \exp(-\mathcal S),\qquad
      \mathcal S=B\mathcal E+\mathfrak p,\qquad
      \mathfrak p=\sum_{j,e}\log\frac{G(\kappa_j)}{G(\kappa_j |M_e^j|)}
          -\sum_{\rm free}\log\operatorname{sinc}^2 |z_{j,e}|,
 \tag{8}
\]
where $G(t)=e^t/(2 I_1(t)/t)$. The two sums use the normalized spherical draws and the free log Haar factors, respectively. We retain this density with its true normalization in conditional probabilities.

In the whole patch, with negligible joint failure,
\[
                         |u[x]|\le d_F/10.
 \tag{9}
\]
Indeed the local sum of actual energy over the necessary enlarged intermediate cell has square root at most $B^\zeta h^2 g$ with negligible failure. Use the bare fixed plaquette moments, the exponential tails for $\kappa_j(|M|-\langle M,U^{j+1}\rangle)$ from the normalized kernels, and the $O(h^4)$ terms, with union over the polynomially many cells. The proof of (7) in the action calculation works here starting from nonzero $z_J$ of size $O(d_V)$ on any bounded cell neighborhood. For clarity the comparison with the interpolated links at step $j$ has exact straight double product equal to the prescribed coarse link. Its face second norm costs at most $C(e+\|z_{j+1}\|_4^2)$, where $e$ denotes the local energy square root. This uses the curl of flat interpolation and the local classical bound on actual face chords. Comparing by the shared trees gives
\[
   \|u_j\|_2\le C(e+\|z_{j+1}\|_4^2),\qquad
   \|z_j\|_4\le\|z_{j+1}\|_4+C(e+\|z_{j+1}\|_4^2).
\]
Use nested patches with bounded total enlargement. Since $e+d_V$ tends to zero by a power, induction keeps the logarithms small, gives $\|z_j\|_4\le P(e+d_V)$ and proves (9). By decreasing the intermediate $\zeta$ used in (5) if necessary, any fixed small factor in (9) is available. In particular all smooth extensions agree with the intended formulas there.

We record the estimates on **any** such lifted patch with $|u[x]|\le 2d_F$ and terminal log lengths at most $2d_V$, including a fixed collar. Group the energy by cells and write $\mathcal E_x=\tfrac12\|F_x\|^2$ using the real quaternion differences on bare faces and $\sqrt{(\kappa_j/B)|M|}\,(U^{j+1}-\widehat M)$ on transitions. In $u$ and the terminal log entries the local bounds are
\[
 \|F_x\|\le P(d_F+d_V),\quad
           \|F_x^{(i)}\|\le P\quad (1\le i\le4),\qquad
           \|\mathfrak p_x^{(i)}\|\le P h^4\quad(1\le i\le3).
 \tag{10}
\]
These are multilinear operator norms to the second norm. They follow from (10)–(11) of the action calculation with the terminal variation treated as additional forcing on all its edges. Explicitly, the flat linear curl norm is propagated contractively under interpolation, and the difference of the centered linear link map and the straight double is bounded in second norm by the curl. This gives the first derivative bound at zero. The maps to any level of $z$ have second-to-fourth norm at most $P$, by the fourth norm bound on $\mathcal I^0$ and summation over levels. For higher derivatives use two such fourth norms with the remaining factors in sup norm, bounded stencil incidence and smoothness. The elementary logarithms in (8) have bounded derivatives on their link arguments in these charts, by the spherical moment calculation in [the connected expansion](localized.md). All these estimates have fixed interaction range in cells.

Let $A$ be the flat Hessian in **free variables** of $\mathcal E$. By (10) of the action calculation, $P^{-1}I\le A\le P I$. Every principal compression $A_\Omega$ to a set of cells $\Omega$ satisfies these bounds. On the product of the balls $|u[x]|\le d_F$ over $\Omega$, with exterior collar of the same size, we have
\[
      \| B^{-1}\mathcal S''_{\Omega}-A_\Omega\|
             \le P(d_F+d_V+h^4/B)\le B^{-c_1}
 \tag{11}
\]
for some $c_1>0$, by summing the finite range block rows in (10). This gives the same coercivity up to a factor two. The conditional law **restricted** to these balls is the indicated smooth Gibbs density on the whole product. In fact all the domain constraints affected by an interior change are then inactive, including in the collar after it is enlarged by the fixed range. More distant exterior data are immaterial. This is a local argument and requires no concentration statement for the global maximum on the torus.

## 4. From restricted to actual conditional estimates

Here are details used also for the time-zero application. Write $M_0=\lceil(1+\log B)^A\rceil$ for a sufficiently high fixed power, increasing $A$ finitely often. Distances in this section are in intermediate cells. For two Lipschitz functions $f,d$ of cells in $E_1,E_2$ in a restricted product as above,
\[
 |\operatorname{Cov}_\Omega(f,d)|\le
       (P/B)\exp(-\operatorname{dist}(E_1,E_2)/P)
       \|\nabla f\|_{L^2(\Omega)}\|\nabla d\|_{L^2(\Omega)} .
 \tag{12}
\]
In particular we use its Poincaré consequence. To verify the boundary convention, first extend the local terms smoothly by their quadratics through order two at zero in the free variables, multiplying the remainders by local cutoffs. Take cutoffs equal to one through $d_F$ per cell and zero beyond $2d_F$, in the bounded neighborhoods used by each term. For fixed exterior and terminal data the error Hessian of the extension from its quadratic is $O(P B d_F)$ by (10) and the Taylor remainders, also when derivatives hit the cutoffs. Add increasing convex one-cell penalties vanishing exactly on the prescribed balls. Smooth convex penalties growing at most quadratically at infinity suffice. Thus we have global coercivity $B/P$ and off-diagonal row bounds $PB$ with fixed range, uniformly in the penalties.

For the reversible diffusion with generator $\Delta-\nabla\mathcal S\cdot\nabla$ in these coordinates, the gradient of the evolved function solves the componentwise diffusion equation with additional term $-\mathcal S''$ applied to the gradient. Weight its components by $\exp(\alpha\operatorname{dist}(x,E_1))$ in cell $x$. The commutator in the conjugated Hessian costs at most $C\alpha P B$ for $\alpha\le1$ by the range and block bounds. One-cell penalties commute. For $\alpha$ a sufficiently small inverse polynomial, integration by parts gives exponential decay at rate at least $B/P$ of the weighted gradient norm, after adjusting $P$. Integrate the pairing of the evolved gradient with $\nabla d$ in time using reversibility. Convergence to the constant mean follows also from ordinary uniform convexity. This proves (12). Passing to the increasing penalty limit by dominated convergence gives the product-ball assertion. Smooth bounded extensions of the local tests, followed by approximation, suffice.


Consequently a test on a core separated by $M_0$ from the exterior, with polynomial bound and polynomial Lipschitz constant, has restricted expectation changing negligibly between any two good exterior collars at fixed terminal data. Interpolate the collar entries linearly. The derivative is a covariance with a boundary-layer derivative of (8), with polynomial gradient norm, handled by (12). All regions we use have at most polynomially many cells, and the exponential over $M_0$ beats any polynomial.

For the unrestricted conditional law given $V$, fix pins satisfying (5) and such that the conditional probability of failure of (9) on the patch is negligible. More precisely for any desired power in the estimates we may exclude pins of probability smaller than that power and require the conditional failure probability smaller than any prescribed power, by (9) and Markov. Apply the same argument after further conditioning on the exterior of $\Omega$ in the free variables. For typical exteriors the collar is good and the conditional probability of exiting even the half balls is negligible. Thus one can use the restricted law and then average back over typical exteriors at negligible cost for polynomially bounded tests. The restricted conditional means in the core are insensitive to the good exterior. This argument uses only polynomially many applications and is valid to each prescribed accuracy. In particular:

* A local polynomially bounded test with polynomial Lipschitz bound on the small chart has negligible conditional covariance with **any** polynomially bounded test depending only on free cells at distance at least $3 M_0$, provided the required collars around the first test fit. Indeed put a box of radius $2 M_0$ about it and condition on the exterior. No derivative bound for the distant test is needed.
* For a sum of local terms with polynomial total bounds supported in a core, the conditional variance can be estimated inside a good outer collar using the product-ball variance, up to negligible errors, provided the core has margin at least $M_0$. This follows by decomposing the variance and using the same stability of conditional means.

A test involving free **links** may use the fixed enlargement needed to express it in the cell coordinates. The polynomial bound here includes the number and size of its derivatives used in the estimate, never an exponential in the number of cells.

## 5. Marginal Hessian

Let $\mathcal H$ denote $B^{-1}D^2 S_h$ in fixed left generators, evaluated in the chosen frames but **without** differentiating them. We use the noncommuting order $\mathcal H(z,y)=B^{-1}D_z D_y S_h$. Let $s_e$ be $g$ times the left gradient of the last negative log kernel at intermediate link $e$. Differentiating the conditional integral in the original variables yields
\[
      \mathcal H_{ef}
           =\mathbf1_{e=f}\,\mathbb E[\text{last kernel Hessian}/B\mid V]
                        -\operatorname{Cov}(s_e,s_f\mid V).
 \tag{13}
\]
The kernel Hessian here differentiates the negative log, with the same order. The scores have bounded fixed moments by the one-link cap estimate, since their squared norms are bounded by $C\kappa_j(|M|-\langle V,M\rangle)$. Thus the entries of $\mathcal H$ and $g\nabla S_h$ have bounded fixed moments, including after rotation. The scores are bounded deterministically by $C\sqrt B$ and have polynomial Lipschitz bounds on the chart. From Section 4 the entries of $\mathcal H$ at separation beyond $C M_0$ have negligible first absolute moment in the patch.

We claim also, for each pair in the patch, that
\[
             \mathbb E|\mathcal H_{ef}-(H_{\rm cl})_{ef}|
                                              \le B^{-c_2}
 \tag{14}
\]
for some $c_2>0$. Enlarge $M_0$ and the collars as needed. For a nearby pair put both supports in a common box $\Omega$ with margin $M_0$. On the typical restricted law of Section 4, write $Y=\sqrt B\,u|_\Omega$. Its covariance has operator norm at most $P$ by (12), and
\[
                  \|\operatorname{Cov}_\Omega(Y)-A_\Omega^{-1}\|
                                               \le B^{-c_3}.
 \tag{15}
\]
Indeed for any two deterministic unit directions the covariance of $Y$ and the corresponding scaled score $g\nabla_\Omega\mathcal S$ is the identity up to a negligible error by integration by parts. Insert a smooth cutoff equal to one on the half balls and supported away from all boundaries. The complement has negligible probability for the typical exteriors and pins under consideration. The number of coordinates and bounds on scores, variables and cutoff derivatives are polynomial, so this gives an operator estimate. Subtract $A_\Omega Y$ from the scaled score. For each scalar direction the remaining variance is at most $P B^{-2c_1}$ by (11)–(12). Cauchy–Schwarz and the inverse bound prove (15).

At flat data, let $L_e$ be the row of the derivative in $u$ of the last transition mismatch, normalized as the derivative of the **unscaled energy gradient** with respect to the output link at fixed input. Explicitly if $\lambda=\kappa_{J-1}/B$ and $C_1$ is the flat centered link derivative, this row sends $u$ to $-\lambda(C_1 z_{J-1})_e$ with $z_J=0$ in (7). It has bounded norm and fixed range. Under the same restricted law the covariance of $s_e,s_f$ equals
\[
                         L_e A_\Omega^{-1} L_f^{\mathsf T}
                                      +O(B^{-c_4}).
\]
Indeed $s_e-L_e Y$ after subtracting its mean has variance bounded by $P(d_F+d_V)^2$ by (12) and the local first derivative comparison on the small chart. The diagonal first term of (13) is $\lambda I+O(P(d_F+d_V))$ there, including its skew part. Section 4 justifies passage to the full conditional covariance. Conditional means of the scores can be polynomially large in this step, since their dependence on the typical exterior is negligible to every power.

The compression inverse can be replaced between these rows by the full inverse $A^{-1}$ with negligible error. In the geometric series in $I-A/P$, the terms before a walk reaches the boundary agree, and the rest have operator sum bounded by $P\exp(-M_0/P')$, for suitable polynomials from the spectral bounds. The same estimate applies to the tails of the full inverse. The resulting expression
\[
                         \lambda I-L A^{-1} L^{\mathsf T}
 \tag{16}
\]
is $H_{\rm cl}$. To see this, in computing the flat classical Hessian one may fix trees independently of the terminal direction. The quadratic with fixed output variation then has terminal block $\lambda I$, mixed block $L$ and internal Hessian $A$. The moving prescription (7) moves integrated tree links for a varying terminal field. At flat data those changes can be undone by integrated vertex gauge variations fixing the output, plus a shift of the free variables. The linear defects vanish on these gauge variations by equivariance. Hence the minimum quadratic, and its Schur complement, are unchanged. Equivalently first vary the integrated links at fixed terminal links by all free directions of (7), and then vary **only** the terminal links. The former directions span the quotient by integrated gauges by the tree construction. Positivity on that quotient and uniqueness of the zero-energy history there at identity justify the local minimum Hessian, also by the local converse. By the all-pin classical bound in [the cost calculation](classical.md),
\[
                        0\le H_{\rm cl}\le C d^*d
 \tag{17}
\]
as forms on intermediate links, since the minima are bounded by $C S(V)$ and both functions vanish at identity. The same bound follows by linearizing the trial extension. These arguments prove (14), including at larger separations by the inverse tail. In particular (14) is a finite-parameter comparison in the full conditional law. It does not follow from convergence of finitely many blocked plaquettes.


## 6. Oscillating vertical variations

On the unit-frame event use the intermediate frames as fixed coordinates at the evaluation point. For a site field $v$ put $(\Gamma v)_e=v_x-\operatorname{Ad}_{\widehat V_e}v_y$, $e=(x,y)$. By terminal gauge invariance, with $s=B^{-1}\nabla S_h$ in these coordinates,
\[
     \mathcal H(z,\Gamma v)=
                \sum_e s_e\cdot[z_e,\operatorname{Ad}_{\widehat V_e}v_y],
 \qquad
     \mathcal H(\Gamma v,z)=\sum_e s_e\cdot[z_e,v_x].
 \tag{18}
\]
For the first differentiate the vanishing gauge derivative, including the variation of $\Gamma$. For the second use $[D_x,D_y]=-D_{[x,y]}$ for the generators of left multiplication. This is an ordered identity. Extend bilinearly to complex vectors.

Use the compact profile in Section 1, extended by zero, writing $w(x)=r^{-1}p(x/r)c$. For any real $q$ with $|1-e^{iq}|\ge 1/P$ put
\[
 \Xi_{x,\mu}(q)=e^{iq x_i}w_{x,\mu},\quad
 v_x=\frac{e^{iq x_i}}{1-e^{iq}}w(x),\quad
         d_q=\Xi-\Gamma v,\quad d_q^0=\Xi-\Gamma_1 v ,
\]
where $\Gamma_1$ uses identity links. Coordinates are taken on the lifted patch including a unit margin. Then
\[
 |v|_\infty\le P/r,\quad |d_q^0|_\infty\le P/r^2,\qquad
                   |d_q-d_q^0|_\infty\le P d_V/r
 \tag{19}
\]
on (5). The first difference of $w$ gives the second bound. The second identity in (18) gives $\mathcal H(\Gamma v,\bar\Xi)=0$, since the generators at a given base use parallel color. The first identity now yields
\[
   \mathcal H(\Xi,\bar\Xi)
     =\mathcal H(d_q,\bar d_q)
            +\sum_e s_e\cdot[(d_q)_e,\operatorname{Ad}_{\widehat V_e}\bar v_y].
 \tag{20}
\]
The flat comparator has value $H_{\rm cl}(d_q^0,\bar d_q^0)$ by (17). In expectation subtract these expressions. The bracket costs at most $P g r(1+r d_V)$ using $\|s_e\|_1\le Cg$. In the Hessian difference beyond $C M_0$ only negligible errors occur. Within this range there are at most $P r^4$ pairs. Apply (14) on $d_q^0$ and (19) for the remaining terms using the entry moment bounds. We obtain
\[
 \left|\mathbb E\mathcal H(\Xi,\bar\Xi)-H_{\rm cl}(\Xi,\bar\Xi)\right|
       \le P\big(B^{-c_2}+r d_V+r^2 d_V^2+g r(1+r d_V)\big)
       \le B^{-c_5}
 \tag{21}
\]
for some positive exponent. Throughout, failures of the frame and smallness bounds contribute negligible errors by the unconditional moment estimates and polynomial support. One may use arbitrary unit frames at failure for defining the expectation.

We need (21) at **zero**, where the potential in (19) is undefined. Cut the sum defining the difference on the left before absolute values to pairs with base lag in coordinate $i$ of modulus at most an integer $M\ge C M_0$. The omitted lag has negligible contribution uniformly in $q$. The remaining expression is a trigonometric polynomial of degree at most $M$. Use $s_0=2M+1$ and the $s_0$ midpoints $(2j+1)\pi/s_0$, $0\le j<s_0$. Each is admissible in (19) with a polylogarithmic cost if $M=\lceil C M_0\rceil$. By Fourier interpolation the value at zero is a linear combination of those values with coefficients of modulus at most one. This gives
\[
                         \mathbb E\mathcal H(w,w)=H_{\rm cl}(w,w)+o(1).
\]
For example the nonnegative function $(1+\cos(s_0 q))/2$ is zero at every sample and one at zero. Its range of Fourier indices violates the cutoff, illustrating why the frequency test needs a locality estimate.

Finally apply the exact twice-integrated score identity (6) of the Fisher comparison on the intermediate grid, with the actual vector field $X$. Its first Hessian term is the last display up to a negligible failure error. The coefficient derivatives and bracket term cost $O(r^2/B)$ by the reciprocal path-visit bound (7) there. Indeed the smooth generator and derivative bounds have prefactor $g/r$, there are $O(r^4)$ weighted reciprocal visits, and no distributional estimate is required for this count. The cost vanishes by (1). Since $\|d w\|_2\le C_p$, (17) proves (2).

`meso_checks.py` tests both orders of (18) by independent quaternion evaluations, the subtraction in (20), midpoint reconstruction and the missing-mode counterexample, and Gaussian compression and invariance of the Schur complement under changes of lift. The two derivative orders differ by more than 170 on its finite example. A gauge derivative in both slots cannot simply be deleted away from a critical point.

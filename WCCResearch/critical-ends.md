# Exact replacement at spatial infinity in the weighted vacuum constraint space

**Research note, 29 December 2026.** This is a paper argument for checking. The target application is the generic initial-data question in §8. The gluing construction below concerns genuine nonlinear vacuum data. It gives no a priori control of their late evolution. In particular there is no proof here of weak cosmic censorship.

## 1. Result

On the marked $\mathbb R^3$ put $\rho=(1+|x|^2)^{1/2}$. For a pair of symmetric two-tensors define
$$
 p_m(u,v)=\sum_{j=0}^m \sup_x \rho^{1+j}|\partial^j u|
                 +\sum_{j=0}^m \sup_x \rho^{2+j}|\partial^j v| .
$$
The restricted seminorm $p_{m,R}$ takes these suprema on $|x|\ge R$ and $t_m=\lim_{R\to\infty}p_{m,R}$. Use the space $\mathcal D$ of smooth positive initial metrics and smooth second forms $d=(g,k)$ with all $p_m(g-e,k)<\infty$, $e$ Euclidean, satisfying
$$
 \Phi(d)=\big(R_g+(\operatorname{tr}_g k)^2-|k|_g^2,\
              \nabla^j k_{ij}-\partial_i\operatorname{tr}_g k\big)=0 .
$$
Use the topology of $p_m$ on differences. Positivity and the decay give completeness. There is no parity, prescribed leading coefficient, maximal slicing or charge restriction in $\mathcal D$. Let $\mathcal D_+$ denote the open part where the ADM energy-momentum is future timelike. Two data have the same **class** if $t_m$ of their difference vanishes for every $m$. In particular their energy-momenta agree. Two data have the same **exact end** if they agree outside some compact set, without a coordinate change. The distinction matters even among metrics with a full asymptotic expansion.

**Theorem 1 (prescribed exterior).** Given $a\in\mathcal D_+$, $m<\infty$ and $\varepsilon>0$, there are an order $j$ and $\eta>0$ with the following property. If $b\in\mathcal D$ and $t_j(b-a)<\eta$, then there is $c\in\mathcal D_+$ with
$$
        p_m(c-a)<\varepsilon,\qquad c=b\quad\text{outside a compact set}.
$$
For each fixed $b$ satisfying this inequality one can use a common outer radius for all $b'$ in a sufficiently small weighted neighborhood of $b$. In particular
$$
 \overline{\{c\in\mathcal D:c=b\ \text{outside a compact set}\}}^{\ p_\bullet}
 =\{a\in\mathcal D:t_\ell(a-b)=0\ \text{for every }\ell\}
 \qquad(b\in\mathcal D_+).                                             \tag{1}
$$
The limit in (1) is in every fixed seminorm. At each stage the entire four-momentum is the prescribed one. Even finite or convergent angular momentum and center of mass of either input are unnecessary. Small changes on the compact core are permitted. The construction does not assert exact agreement with the inner datum there.

**Why the endpoint matters.** The weighted Sobolev approximation in [Corvino–Schoen, §3](https://arxiv.org/abs/gr-qc/0301071) and [Huang–Schoen–Wang, Theorem 3](https://arxiv.org/abs/1008.4996v3) uses an exponent strictly less than one. The latter changes the angular momentum and center of mass at fixed energy-momentum, with parity assumptions in its statement. [Huang](https://arxiv.org/abs/1002.1472v2) gives examples where the former two charges fail to exist. Replacing the exterior by an assigned one at the weights of (1) leaves ten finite-radius obstructions. The four translation errors have small tails. The other six can be as large as $O(\log R)$ when matching at radius $R$. One annulus can contribute only $O(\alpha^2)$ from a packet of weighted size $\alpha$ through the quadratic term. We use many disjoint annuli with bounded **supremum** cost, killing the six mixed terms separately on each annulus. The projected inverse is estimated in a sum norm for the **sources**. This keeps the constants in the contraction independent of the number of annuli.

The linear annular inputs are [Mao–Oh–Tao, Lemma 2.2](https://arxiv.org/abs/2308.13031), abbreviated MOT. Their Theorem 1.7 uses a positive energy jump dominating quadratic norms. For (1) the two ADM energies can be identical. No such jump will be assumed.

## 2. Fluxes and four parameters

Write $u=g-e$. Fiber traces without a subscript below use $e$. Put
$$
 L(u,k)=(\partial_i\partial_j u_{ij}-\Delta\operatorname{tr}u,\
                      \partial_j k_{ij}-\partial_i\operatorname{tr}k).
$$
Thus $\Phi(e+u,k)=L(u,k)+Q(u,k)$, where $Q$ starts in degree two. On large annuli $Q=O(r^{-4})$ with symbol estimates. This follows by counting $k$ as one derivative. Every term has total derivative order two and each field supplies one more inverse power. Equivalently $\Phi$ in coordinates $y=x/R$ on $(g(Ry),R k(Ry))$ equals $R^2\Phi(d)(Ry)$.

For $f=(f_0,f_i)$ define
$$
 T(f)=\int (f_0,f_i)\,dx,\qquad
 H(f)=\left(\int x_\ell f_0\,dx,\ \int Y_\ell^i f_i\,dx\right)_{\ell=1}^3,
 \qquad Y_\ell=e_\ell\times x .
$$
Use the three boost components then the three rotation components. With $f=L(u,k)$ on $B_R$ these are boundary terms $T_R(d),H_R(d)$ by integration by parts. The adjoint tests are scalar affine functions and Euclidean Killing fields. In these units
$$
     T_R(d)=T_\infty(d)+O(1/R),\quad
     T_\infty(d)=(16\pi E,8\pi P_i),\qquad H_R(d)=O(1+\log R).       \tag{2}
$$
Indeed integrate $L=-Q$ on exterior annuli. For the momentum flux replacing the flat trace by its physical counterpart costs $O(R^{-1})$. We use only flat finite-radius fluxes in $H_R$. In particular $|T_\infty(a)-T_\infty(b)|\le C t_1(a-b)$. The constants in (2) are uniform under bounds on a finite number of weighted derivatives and uniform ellipticity on the end. For $H_R$ this follows by starting on one common large sphere, not by bounding any interior curvature.

**Lemma 2.** Near any $a\in\mathcal D_+$ there is a family $a(q)$ with $a(0)=a$ and $T_\infty(a(q))=T_\infty(a)+q$ for $q$ in a neighborhood of $0\in\mathbb R^4$. In every fixed $p_j$ the family is continuously differentiable with locally bounded derivative.

Here are the construction and the signs. Use the convention $k=-\tfrac12\partial_t g$ in Gaussian coordinates. The smooth local vacuum Cauchy theorem gives the Gaussian metric $-dt^2+g(t,x)$ near the initial surface. One can use a common strip $|t|<c\rho(x)$, allowing a locally isometric parametrization. To see this, on balls about $x_0$ of radius comparable to $R=|x_0|$ rescale both lengths and times by $R$. On a fixed smaller ball the rescaled data are $O_j(R^{-1})$ from flat in each fixed smooth order. In wave coordinates with flat initial lapse and zero shift, the usual local quasilinear wave estimates on a smaller domain give a common time and the same $O_j(R^{-1})$ bounds for the spacetime error. For this use a fixed low Sobolev smallness threshold and the differentiated energy inequalities for higher orders on the same domain. At each order the estimate against the constant flat solution uses a finite number of initial orders, all $O(R^{-1})$. One may extend the reduced initial data by cutoffs to a slightly larger ball and then use finite speed and gauge propagation in the inner domain. The normal exponential map has the same scaled estimates by the geodesic ODE and its variations. Its differential is close to the identity on a smaller uniform slab. Local geometric uniqueness identifies the germs in the development, or one can use the normal exponential there directly by the domain-of-dependence theorem. A finite cover supplies the remaining compact strip. This argument needs no global Gaussian foliation.

For small $v$ take the graph $t=v\cdot x$, pull back its induced data by $x=(I-vv^t)^{-1/2}y$ and use the future normal. The pullback exactly removes the constant slope error in the flat first form. These data satisfy the constraints locally by Gauss–Codazzi and are complete by decay. On the above rescaled balls all parameter derivatives have the same error bounds, since differentiating the rescaled graph and the coordinate change has bounded cost there. This gives differentiability in each weighted seminorm, for example by the second parameter derivative bound. At $v=0$ the spatial normalization has zero first derivative. The variation in the $j$ direction, with $f=x_j$, is
$$
  h=-2fk,\qquad
  p=-\nabla^2 f+f\big(\operatorname{Ric}_g+(\operatorname{tr}_g k)k-2k\circ_g k\big).
$$
Consequently $\dot E=-P_j$ by the momentum equation, since $fL_M k=O(r^{-3})$. For the other derivative let $S=\operatorname{Ric}'_e(u)$, $D=\operatorname{tr}S$ and $\Gamma$ be linearized Christoffel symbols. Then $p_{il}=\Gamma^j_{il}+f S_{il}+O_1(r^{-3})$ and
$$
 \partial_l(\Gamma^j_{il}-\delta_{il}\Gamma^j_{aa})=-S_{ij},\quad
 \partial_l\{p^{\rm lin}_{il}-\delta_{il}p^{\rm lin}_{aa}\}
       =-\tfrac12\partial_i(fD)-\tfrac12\delta_{ij}D,\qquad
 p^{\rm lin}_{il}=\Gamma^j_{il}+f S_{il}.
$$
The second identity uses $\partial_l S_{il}=\partial_iD/2$. Integrate this exact linear expression on the full ball. The boundary term from $fD$ vanishes in the limit as $D=L_H u=O(r^{-4})$, and $\int D\to16\pi E$. Thus $\dot P_i=-\delta_{ij}E$. Differentiation of fluxes is legitimate by their uniform $p_1$ bounds as linear functionals. The dilation $(g(x/\lambda),\lambda^{-1}k(x/\lambda))$ multiplies $(E,P)$ by $\lambda$. Together the four columns in physical units have determinant $-E^2(E^2-|P|^2)$, nonzero precisely in the case needed. Apply the finite-dimensional inverse function theorem, then restore the normalizations of $T_\infty$.

**Scope of the Cauchy input.** Only a short neighborhood in units of the starting spatial radius was used. The graph need not be proved Cauchy in the old development. We use it as a family of initial data and draw no invariance conclusion for the affine test under this change of slice.

## 3. A projected inverse on an arbitrarily long annulus

Take $L_*>4$ and $S_*=2^n L_*$, $n\ge6$. In this section write $L_*=l,\ S_*=s_*$, and use $s\ge 4$ for the integer Sobolev index. Write $A=\{1<|y|<2\}$. For smooth pairs and sources supported in the closed annulus $l\le |x|\le s_*$ use
$$
 \|w\|_B=\sup_R\left(R\|u(R\cdot)\|_{H^{s+2}(A')}
                  +R^2\|k(R\cdot)\|_{H^{s+1}(A')}\right),\qquad
 \|f\|_Y=\sum_R R^3\|f(R\cdot)\|_{H^s(A')},                            \tag{3}
$$
where $R=2^i l$ for $0\le i\le n$, $A'=\{1/2<|y|<4\}$ and functions are taken on all of space. For nonsupported backgrounds take the same supremum on the indicated annuli around the support, enlarged by a fixed factor when needed. At fixed endpoints take the closed supported Sobolev spaces, equivalent in (3) to ordinary whole-space Sobolev norms with constants possibly depending on the endpoints. All base estimates below are uniform in the endpoints.

**Lemma 3.** There are linear maps $\mathcal R,\Pi$ such that
$$
 \operatorname{supp}\mathcal R f\subset\{l\le r\le s_*\},\quad
 L\mathcal R f=f-\Pi f,\quad
 \|\mathcal R f\|_B\le C_s\|f\|_Y,\qquad
 \Pi f=0 \ \Longleftrightarrow\ T(f)=H(f)=0 .                         \tag{4}
$$
Here $\Pi f$ is supported in $s_*/2<r<s_*$. For fixed endpoints the operators preserve smoothness, and $[\partial_i,\mathcal R]$ has the same gains of two and one derivatives in ordinary Sobolev spaces, at every higher order, with constants allowed to depend on the endpoints.

Choose ten smooth test-dual sources in $1/2<|y|<1$, e.g. multiply the ten tests by a positive bump there and invert the Gram matrix. Dilate to $s_*$ with factors $s_*^{-3}$ on the four constant duals and $s_*^{-4}$ on the six linear duals. Use the actual ten moments as coefficients to get $\Pi f$. Its $Y$ norm is bounded by $C_s(|T(f)|+|H(f)|/s_*)\le C_s'\|f\|_Y$.

First solve on all of space with decaying Newton potentials
$$
  -2\Delta U=f_0,\quad \Delta W_i=f_i,\qquad
 Gf=\left(Ue,\ \partial_i W_j+\partial_j W_i
                          -\tfrac12\operatorname{div}W\,\delta_{ij}\right).
$$
Then $LGf=f$. The potential bound on each enlarged scale is
$$
 R\big(\|U(R\cdot)\|_{H^{s+2}}+\|W(R\cdot)\|_{H^{s+2}}\big)\le C_s\|f\|_Y.
$$
Indeed for the pointwise bound sum smaller shells using the kernel estimate $C/R$ and larger shells using $C/R'$ at source scale $R'$. On comparable shells integrate the singular kernel against the scaled supremum of the source. After scaling, interior Poisson estimates give the derivative bound. All enlargements can be covered a bounded number of times, with zero extension beyond the two endpoints.

Cut $Gf$ to zero at both ends by factors $\chi_-,\chi_+$, the first increasing from zero to one strictly inside $(l,2l)$, the second decreasing from one to zero strictly inside $(s_*/2,s_*)$. The inner error
$$
 e_-=L((1-\chi_-)Gf)
$$
is supported in $[l,2l]$ and has ten zero moments by compact support of its potential. The remaining error $e_+=f-L(\chi_-\chi_+Gf)-e_-$ is supported in $[s_*/2,s_*]$ with the moments of $f$. Both errors have $Y$ norm at most $C_s\|f\|_Y$ by the potential estimate and scaling. Invert $e_-$ and $e_+-\Pi f$ separately by MOT on their respective annuli. The flat trace reversal $h\mapsto h-(\operatorname{tr}h)e$ is invertible in dimension three. Use it to convert double divergence and symmetric divergence to $L$. Scaling gives the claimed $B$ bound, since each inverse gains exactly the number of derivatives in its row. Add these two corrections to $\chi_-\chi_+Gf$.

For clarity, the operators of MOT are defined on all interior test sources and the right inverse identities require the indicated moments. They extend by the estimates to whole-space Sobolev functions supported in the closed annulus. Smooth inward displacement of the two boundaries followed by mollification gives the needed approximation, subtracting ten fixed duals if preserving the moments. Derivatives of smooth functions flat at both boundaries are again supported. For fixed endpoints the formulas for the errors use a multiplication of $f$ and a commutator of $L$ with a cutoff applied to $Gf$. Differentiation commutes with the Newton potentials on compact sources. A commutator with a smooth multiplier replaces it by its derivative, and commutators of the moment projection are smoothing. Now (S4), (T4) of MOT give the asserted first commutator bounds by composition. Only these fixed-endpoint commutator estimates will enter smoothness.

**Nonlinear correction.** Let $w$ be a smooth background pair with the flat part removed, supported or not, of bounded $B$ size $K$ near the annulus. Suppose $F=\Phi(e+w_g,w_k)$ vanishes off the annulus and has small $Y$ norm. To simplify notation write $\Phi(w)$ for this expression. Solve
$$
 f=-F-\big(Q(w+\mathcal R f)-Q(w)\big).                               \tag{5}
$$
Then $\Phi(w+\mathcal R f)=-\Pi f$. On the unit $Y$ ball the Lipschitz constant of the bracket is at most $C_{s,K}/l$. In scale-one coordinates the background and corrections have norm at most $C(K+1)/R$ with the scaled second form. The quadratic difference therefore costs $C_{s,K}\|f-f'\|_Y/R^2$ there. Undo $R^2$ on the equation, multiply by $R^3$ and sum the geometric series. Matrix inversion is uniformly smooth on the resulting positive metrics for large $l$. This proves a contraction for $l$ large and $\|F\|_Y\le1/4$, with $\|f\|_Y\le2\|F\|_Y$. It depends continuously in base norm on $w,F$ at fixed endpoints.

At each fixed choice of endpoints a single base smallness suffices for smoothness. Iterate (5) from zero. For a multi-index $\gamma$ of length $j>0$, differentiating the iteration gives the term
$$
     -DQ(w+\mathcal R f_i)\,\mathcal R\,\partial^\gamma f_i
$$
and a remainder bounded in $Y$ given bounds for $\partial^\nu f_i$ in $Y$ for $|\nu|<j$. For the commutator, expand the higher commutator into derivatives before and after a first commutator, with at most $j-1$ further derivatives in total. For the other terms use the chain rule for smooth functions of jets through orders two and one and the algebra property of $H^s$. Here the terms involving the fixed background and cutoffs need only finite bounds at fixed endpoints. The displayed term has norm at most $\tfrac12\|\partial^\gamma f_i\|_Y$ by the base estimate after increasing $l$ once. Induction and weak compactness at each higher order give a smooth compactly supported correction across both boundaries. No uniform smallness in infinitely many orders has been imposed.

## 4. Six signed quadratic moments with no linear contamination

The following packet is used independently in each of many annuli. All tensors in this section use Cartesian components. Let $\Phi_2$ be the coefficient of $t^2$ in $\Phi(e+t h,t p)$. A compactly supported flat transverse traceless (TT) tensor is symmetric with zero divergence and trace in the Euclidean metric. Pairs of TT tensors solve $L(h,p)=0$.

**Lemma 4.** For any six real linear functionals $\ell_1,\ldots,\ell_6$ on compactly supported smooth TT pairs in $A$, there is a continuous family $z(u)$, $u\in[-1,1]^6$, of such pairs with
$$
    \ell_i(z(u))=0,\qquad H(\Phi_2(z(u)))=u,\qquad
                       \|z(u)\|_{C^j}\le C_j                         \tag{6}
$$
for all $j$, uniformly in the functionals. The maps need only be continuous in $u$, with the functionals fixed.

Here are details of the signs, locality and rank. Start with a nonzero smooth compact radial bump about zero. Apply the homogeneous differential operator with polynomial matrix
$$
 U=|\xi|^2 e_1-\xi_1\xi,\qquad V=\xi\times e_1,\qquad
 P(\xi)=U\otimes U-|\xi|^2 V\otimes V .
$$
The contraction with $\xi$ and the trace vanish. The result $h$ is nonzero by Fourier transformation, even about its center, and equivariant under coordinate reflections with the tensor pullback action. In particular
$\int\partial_i h:\partial_j h=0$ for $i\ne j$ and each diagonal integral is strictly positive. Dilations and translations put copies in arbitrarily small fixed balls.

For a boost component use $(0,p)$ with such a tensor centered at $v$. The scalar quadratic term is $-|p|^2$ and the vector term is zero. Its boost vector is $-v\int|p|^2$. Use centers on either signed axis.

For a rotation component use $h$ translated to $v$ and $p=\partial_d h$ for a coordinate unit vector $d$ with either sign. For a Euclidean rotation $Y$ one has
$$
       \int Y\cdot(\Phi_2)_M(h,p)=-\tfrac12\int p:\mathcal L_Y h .      \tag{7}
$$
Indeed integrate the full momentum constraint against $Y$ in the perturbed volume. Integration by parts yields minus one half the contraction of the metric trace reversal of $t p$ with $\mathcal L_Y(e+t h)$. The first-order momentum constraint vanishes, so at second order the volume factor on the left changes nothing. In (7) the rotation about the center $v$ contributes zero by parity, including the index terms of the Lie derivative. The constant part contributes the rotation vector $-\frac12(v\times d)\int|\partial_d h|^2$ by the diagonal derivative integrals. Include the pullback of **both** fields by $x\mapsto -x$ in the antipodal ball. This doubles the rotation vector and kills every boost component by parity. In particular one must reflect $p$ as a tensor, not differentiate the reflected $h$ in the same direction without changing sign.

Make seven disjoint copies for each of the twelve signed axes of the moment space. For rotations use centers on a coordinate axis perpendicular to $d$, arranging the sign of $v\times d$ as required. All balls, including antipodal ones, can be disjoint by choosing distinct radii in $(1,2)$ before fixing a sufficiently small ball radius. Normalize each pair by a positive constant so its quadratic vector is exactly the desired signed unit vector. In each group of seven a Euclidean unit linear combination annihilates all six functionals. Its quadratic vector is unchanged by disjoint supports and the sum of the squares of its coefficients. Use the appropriate signed group for $u_i$ multiplied by $\sqrt{|u_i|}$, with zero contribution at zero. Sum over $i$. Disjointness gives (6) and the finite template gives uniform bounds. The linear tests may have arbitrarily large coefficients or deficient rank.

At radius $R$ use $(R^{-1}h(x/R),R^{-2}p(x/R))$. The source quadratic term scales by $R^{-4}$ and its six linear moments are invariant. Choose the six tests to be the six components of $H(D\Phi_b[z_R])$, integrating on that shell in the physical coordinates, where $z_R$ denotes the scaled pair. They are fixed before $u$ is varied. Thus for $0<\alpha\le1$ the exact perturbed shell has
$$
  H\big(\Phi(b+\alpha z_R)-\Phi(b)\big)=\alpha^2 u+O(\alpha^2/R).     \tag{8}
$$
This follows by Taylor expansion after scaling, since $b$ in scale-one variables is $O(1/R)$ from flat, the linear contribution is killed exactly, and the rescaled second differential differs from the flat one by $O(1/R)$ on the joining segment. The four constant moments of the difference are $O(\alpha/R)$ by the vanishing of $L z_R$. No parity of the background was used.

## 5. Balancing and proof of Theorem 1

Fix an integer $s\ge m+4$ and take $j=s+3$. Work in a fixed small closed parameter ball in Lemma 2. All constants below can depend on the central $a$, this ball and the orders. On the distant end use only a fixed bound on $p_{j,l/4}(b-a)$, say one, before selecting the small parameters. Thus all constants are independent of the compact part of $b$.

Let $q_0=T_\infty(b)-T_\infty(a)$, of size $\le C\eta$. Choose $l$ large with $p_{j,l/4}(b-a)<2\eta$. Let
$$
 N=\lceil(1+\log l)^2\rceil,\qquad s_*=2^{N+5}l .
$$
Use the parameter box $q=q_0+(D_0/l)v$, $v\in[-1,1]^4$, $u\in[-1,1]^6$, with $D_0$ a fixed large constant. Use $\alpha\in(0,1]$ independent of $l$. Form the smooth approximate data as follows.

1. Keep $a(q)$ in $r\le l$ and switch by a fixed scaled smooth radial cutoff to $b$ inside $(l,2l)$.
2. Beyond $2l$ keep $b$ and add $\alpha z_R(u)$ from §4 on $N$ disjoint annuli at $R=2^{i+2}l$, $0\le i<N$. The background for the six linear tests is always $b$.
3. The data are exactly $b$ near and beyond $s_*$. Write $w$ for their difference from flat.

Let $\delta=p_{j,l/4}(b-a)+C_a |q|$. The transition error in $Y$ is at most $C\delta$ by rescaling and comparison with either solution. The packet defects cost $C\alpha/R$ per shell in $Y$, since their linear flat terms vanish. Thus
$$
 \|w\|_B\le K,\qquad \|F\|_Y\le C(\delta+\alpha/l),\qquad
 \|\mathcal R f\|_B\le C(\delta+\alpha/l) .                          \tag{9}
$$
Here $\|w\|_B$ is measured only near the large annulus as in §3. For the last inequality take $\eta$ small and then $l$ large so (5) applies. Set $B_f=F+Q(w+\mathcal R f)-Q(w)=-f$. It is continuous in the finite parameters in $Y$. We will zero its ten moments.

For the constant tests, the linear flux across the transition is
$T_{2l}(b)-T_l(a(q))=q_0-q+O(l^{-1})$ by (2). The nonlinear integral on that shell is $O(1/l)$. The packets contribute at most $C\alpha/l$ in total. The bracket in (5) contributes at most $C(\delta+\alpha/l)/l$. Thus
$$
           T(B_f)=-D_0 v/l + O(1/l).                                  \tag{10}
$$
For the six other tests the transition flux costs $O(1+\log l)$ by (2) and its nonlinear integral is bounded. The packets contribute $N\alpha^2 u+O(\alpha^2/l)$ by (8). The correction difference on a single shell has scaled source norm at most $C(\delta+\alpha/l)/R^4$ in the **unscaled components** evaluated at $Ry$. Integrating against a linear test costs $O(\delta+\alpha/l)$ per shell. Hence
$$
      H(B_f)=N\alpha^2 u+
       O\big(1+\log l+(N+6)(\delta+\alpha/l)\big).                    \tag{11}
$$
In (10) and (11) the constants are independent of $D_0$, provided $q$ stays in the fixed ball and (9) is small. No bound on $\log s_*$ was substituted for $\log l$ in the first error of (11). Outside the transition and packets the uncorrected data solve the equations exactly. The correction really does incur the extra $N$ in the last error.

Choose $\alpha$ small enough that the $p_m$ cost $C_m\alpha$ of all packets is below $\varepsilon/3$, using disjoint supports. Choose $D_0$ larger than twice the uniform error constant in (10). Then take $\eta$ so small that $q_0$ is well inside the parameter ball, the parts of (9) coming from $\eta$ meet the contraction bounds, and the normalized error contribution $C(\delta+\alpha/l)/\alpha^2$ in (11) is less than $1/4$ for all sufficiently large $l$. Finally increase $l$ to meet the remaining estimates. The term $(1+\log l)/(N\alpha^2)$ tends to zero. The combined transition, core variation and correction cost in $p_m$ is $\le C_m(\eta+D_0/l+\alpha/l)$ by (9), scaling and Sobolev embedding. Make it below $2\varepsilon/3$ by the same choices. The estimates also ensure positivity, using the original metrics on the inner and outer regions and uniform closeness to flat on the gluing region.

The ten continuous components of $(-lT(B_f)/D_0,\ H(B_f)/(N\alpha^2))$ differ from $(v,u)$ by less than one in the maximum norm. They have a joint zero by the cube intermediate value theorem, or by applying Brouwer to the identity minus this map. There $\Pi f=0$, so (5) gives exact vacuum. All corrections and packets are supported in the fixed finite annulus. This proves the theorem, including the uniform outer radius assertion by taking all bounds strict at a sufficiently large fixed $l$. In (1) necessity follows immediately from $t_j\le p_j$ and sufficiency by taking successively $m=i,\ \varepsilon=1/i$. This proves the nontrivial inclusion in (1) without taking a limit of data on a fixed annulus.

## 6. What can and cannot be dense

Here is a test involving exact vacuum data. In marked coordinates condition
$$
 g=(1+c/r)e+o(r^{-1}),\qquad k=o(r^{-2})                              \tag{12}
$$
is contained in the closed set of data with $t_0(0,k)=0$. The latter has empty interior. Indeed for a datum in it use the same Gaussian strip as in Lemma 2 and take the graph $t=\epsilon F(x)$ with $F$ equal to $\log r$ outside a ball and smoothly cut off inside. The data converge to the original in every $p_j$ as $\epsilon\to0$. In the rescaled exterior $t/R=O(\epsilon\log R/R)$, while its positive-order rescaled derivatives are $O_j(\epsilon/R)$. The metric error from moving the slice is $O_j(\epsilon \log R/R^2+\epsilon^2/R^2)$ in scale-one coordinates. The flat graph change of second form is $-\epsilon\partial^2 F$ to leading order. The background changes this by $O_j((|\epsilon|+\epsilon^2+|\epsilon|^3)(1+\log R)/R^3)$ in unscaled components, by the same strip estimates and the graph normal formula. Thus on a fixed unit ray $n$
$$
  \lim_{r\to\infty} r^2 k_\epsilon(rn)
          =-\epsilon(I-2n\otimes n).
$$
This is a slicing test. It does not obstruct a different choice of initial hypersurface. In flat spacetime the example is explicit, with $g_\epsilon=e-\epsilon^2 dF^2$ and $k_\epsilon=-\epsilon\,\partial^2 F/\sqrt{1-\epsilon^2|dF|^2}$. For small $|\epsilon|$ it is an entire Cauchy graph. In particular the obstruction does not exhibit a violation of censorship.

An independent invariant obstruction within a prescribed marking is $P\ne0$, which excludes (12) by the flux formula even after compact modifications. Merely eliminating $P$ does not remove the graph example. The radiating-end hypothesis $g=(1+c/r)e+O_{40}(r^{-1-\gamma})$, $k=O_{39}(r^{-2-\gamma})$ with $\gamma>0$ therefore cannot serve as a dense class for the marked data topology. Neither the proof above nor a slower weighted density theorem permits substituting it for an arbitrary class in (1).

By the [rigid positive energy theorem, Beig–Chruściel, Theorems 4.1–4.2](https://arxiv.org/abs/gr-qc/9510015), the remaining data outside $\mathcal D_+$ have zero four-momentum and a realization in Minkowski space. The decay and dimension here satisfy their hypotheses. The spatial projection is a covering by completeness of the first form, since it increases lengths and admits continuation of local inverses along finite segments. Thus the slice is an entire graph. Its normal has one limit in the unit hyperboloid by integrating $k=O(r^{-2})$ along rays and arcs on the large spheres. It therefore has slope uniformly less than one, so is Cauchy. Its full development is Minkowski space. In rest coordinates $(w,Y)$ write $w=f(Y)$. The reference domain $|Y|-f(Y)<Q$ and enclosing domains $|Y|+f(Y)<D$ for large fixed $Q$ and $D\to\infty$ have smooth radial rims by the slope bound. Their flat cones are the actual boundaries by the speed inequality. The intersection has $|Y|=(Q+D)/2$ and every inward ray generates to the apex. Conversion of the initial $T-N$ normalization to the inertial speed is bounded above and below by positive constants. This proves the affine test in this case. We do not require (1) on this exceptional set.

## 7. Category on the actual constraint space

Let $\mathcal T$ be the set of classes of elements of $\mathcal D_+$ with the topology of the $t_j$ on differences. Write $\pi:\mathcal D_+\to\mathcal T$ and $\mathcal D_\tau=\pi^{-1}(\tau)$. Choose any one representative $b_\tau$ of each class, and let
$$
   \mathcal C_{b_\tau}=\{d\in\mathcal D_\tau:
                   d=b_\tau\text{ off some compact set}\}.
$$

**Theorem 5.** The map $\pi$ is continuous, open and onto. The base is metrizable and Baire, its fibers are separable and completely metrizable, and $\mathcal C_{b_\tau}$ is dense in each fiber. For every property $W\subset\mathcal D_+$ with the Baire property,
$$
 W\text{ is residual in }\mathcal D_+
 \quad\Longleftrightarrow\quad
 W\cap\mathcal D_\tau\text{ is residual in }\mathcal D_\tau
                       \text{ for residual }\tau\in\mathcal T .       \tag{13}
$$
Here residual means containing a dense $G_\delta$. The test in (13) does not mean residuality in $\mathcal C_{b_\tau}$ with its induced topology.

Indeed $t_j\le p_j$ gives continuity and the separating seminorm distances on classes give a metric by a countable truncated sum. The common-order conclusion in Theorem 1 makes the image of every neighborhood a neighborhood of its center's class. This proves openness. Density is (1). The space of smooth pairs with finite $p_j$ is Fréchet by compact smooth convergence followed by passage to the limit in the uniform weighted Cauchy inequalities. Positivity is open by a global positive lower bound at each positive metric, the two constraints are relatively closed by continuity of local jets, and timelike four-momentum is relatively open by (2). Thus $\mathcal D_+$ is completely metrizable and its fibers are closed in it. In a fixed fiber the weighted derivatives of differences from any one datum are continuous functions vanishing at infinity. This realizes the fiber as a subspace of a countable product of separable $C_0$ spaces, hence it is separable. Openness and continuity imply that the base is Baire by pulling back open dense sets.

Here are details of (13) that avoid assuming separability of the whole data space. For a dense open $O\subset\mathcal D_+$ take a $\sigma$-discrete base $\mathcal U$ of the metric space $\mathcal D_+$. For each $U$ in the base, $\pi(U\cap O)$ is open dense in $\pi U$. In one discrete level the family of open sets $\pi U$, counted with multiplicities, is point-countable, since a separable fiber meets only countably many disjoint opens. The union of the relative exceptions $\pi U\setminus\pi(U\cap O)$ in this level is meagre. To see this use a $\sigma$-discrete base downstairs. For each nonempty base member $V$ there are only countably many $\pi U$ containing $V$. Restrict their exceptions to $V$ and take their countable union there. Over a discrete level of such $V$ the union is still meagre by grouping the corresponding nowhere dense terms. These sets cover the exceptions because each $\pi U$ is open. Taking all levels proves the assertion. The $\sigma$-discrete bases used here are the standard metrization theorem for metric spaces, or follow by taking discrete refinements in countably many layers at each mesh.

Consequently a residual set is residual on residual fibers. Conversely if $W$ has the Baire property and fails to be residual, its complement is residual on some nonempty open patch. Apply the forward statement there with the restricted open map onto the open image. Each fiber patch is open in a Baire fiber. This contradicts fiberwise residuality over a residual subset of the base, proving (13).

## 8. Application to the full affine question

Use the smooth vacuum maximal globally hyperbolic development (MGHD) with the marked slice $\Sigma$. Its existence and geometric uniqueness are the smooth vacuum Cauchy and maximal development theorems. Let $W$ assert [Christodoulou's condition, p. A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf#page=5) in the following separated smooth domain formulation.

* One bounded connected smooth domain $B_0$ has **all** outward normal null rays generating $\partial J^+(B_0)$ at every positive affine parameter.
* For every $A>0$ there is a bounded connected smooth domain $B$ with $\overline B_0\subset B$. Every inward normal null ray from its rim meets $\partial J^+(B_0)$ and generates $\partial D^+(B)$ from its start through at least $A$ additional affine units after that meeting. Use the lateral boundaries in the open future of $\Sigma$. The initial tangents are $T+N$ and $T-N$ for the future unit slice normal $T$ and the corresponding outward unit rim normal $N$.

No spherical replacement, exhaustion by the enclosing domains, or common marking of an asymptotic limit of the rays is assumed.

**Theorem 6 (fixed exact exterior test).** The full assertion that $W$ is residual in $\mathcal D$ is equivalent to the following requirement. For residual $\tau\in\mathcal T$, choose an arbitrary exact end $b_\tau$ as above. In the separable space $\mathcal D_\tau$ the responder must have a strategy for the tests below. It suffices to use any fixed countable dense subset of $\mathcal C_{b_\tau}$ for the centers of **both** parties' data balls.

* The first challenge is any nonempty open data ball. At step $n\ge1$ the responder chooses a nonempty smaller open data ball $V_n$ with closure contained in the challenge and diameter $<2^{-n}$. The next challenge may be any nonempty data ball with closure in $V_n$.
* The response also includes a nonempty open neighborhood $U_n$ of reference domains in the parameter space below, with diameter $<2^{-n}$ and $\overline{U_n}\subset U_{n-1}$ for $n>1$. On $V_n\times U_n$ all outward rays must generate strictly beyond parameter $n$, and there must be an enclosing domain with regular crossings and strict post-crossing generation beyond length $n$. The enclosing domain can be chosen common throughout the rectangle. The strategy must answer every finite challenge along every play.

Use compatible complete metrics for the diameter tests and take rational data ball radii. Thus every challenge center and every response center is obtained from the *same prescribed end by a compactly supported change solving the exact vacuum constraints*. The support may grow. The open neighborhoods in the rules are relative to the full fiber. Verifying a strict finite experiment at a center permits shrinking to a rectangle by the openness proved below. The assertion about an arbitrary exact end is equivalent to the assertion for one such end per tested class.

### Parameter space and openness

Use as reference parameters the countable disjoint union over positive integers $j$ of smooth functions on the closed ball of radius $j$ that are positive on its boundary, negative somewhere, have zero as a regular value and have connected negative set. They define the interior region, with a smooth positive extension made constant outside by a cutoff in the positive collar. One can use functions smooth up to the boundary in the usual Fréchet space. The conditions are open by compactness and a regular level collar, which gives stability of components. Every allowed domain is represented using a signed tubular defining function. This is a separable completely metrizable parameter space $\mathcal P$. Distinct functions may represent the same domain.

For $n\ge1$ let $F_n$ denote the two finite tests in Theorem 6, where regular crossings require that the outward generator at the crossing still generates strictly beyond the crossing as well. These are open conditions in $\mathcal D_+\times\mathcal P$, locally with a single enclosing domain.

For the geometric justification, a null rim normal strictly before its first cut or end is free of focal points and of a second minimizing normal, by the null index lemma and push-up for a broken null curve. Conversely loss of generation in a smooth compact family before the end can first occur only by a focal point or by a competing arrival. This is the usual cut argument for a spacelike codimension-two edge on a Cauchy surface. More explicitly, at a proposed first loss take minimizing arrivals at nearby front points, including along a timelike line through the loss. Their initial points are in a compact initial shadow. A causal connector at the frontier is a null normal by push-up and first variation at the rim. A competitor converging to the same normal is excluded by the local embedding of the normal flow on a neighborhood of a nonfocal segment, adjoining the initial collar at parameter zero. Arrival on the forbidden starting side would give a timelike arrival by varying its starting point. For the incoming front the forbidden source is $\Sigma\setminus B$, since the lateral frontier of its causal future is that of $D^+(B)$.

In using this argument with varying data, take a compact enlargement of the regular segments in question and the past slab of this enlargement down to $\Sigma$ in the background MGHD. This is compact by global hyperbolicity and the Cauchy property. Smooth finite Cauchy stability gives corresponding metrics converging in $C^2$ on a neighborhood of the slab with the initial marking identified. One can use slightly larger compact past slabs to apply stability. No returning competitors from outside that neighborhood need be assumed away. Take a smooth Cauchy time based at the initial slice, and a precompact spatial neighborhood of the slab in its finite time range. If a backward causal arc first leaves the neighborhood above the initial slice for a sequence of nearby metrics, its portions before first exit have uniformly bounded coordinate speeds in Cauchy time on the compact closure. A subsequence converges to a background causal arc to the lateral boundary, contradicting the strict interior margin around the background past. The same argument works down to initial time zero. Thus competitors and all their initial feet remain controlled. The limit-curve argument and nonfocal local normal charts now apply to nearby data. Normal geodesic speeds normalized on the slice stay bounded above and away from zero in the time parameter on such compact strips by the geodesic equation. This also gives compactness of the corresponding affine parameters. Strict generation persists on a compact prefix. Near the initial cap use the regular local normal collar.

The crossing is transverse, since equal future null tangents up to scale would give a common backward geodesic with identical initial point on disjoint rims. After crossing, push-up places the incoming normal in the chronological future of the reference domain. This gives uniqueness, and the implicit function theorem gives continuous local crossing times. Compactness of the rim and a finite cover give uniform strict margins for each fixed experiment. These arguments apply to small variations of the reference defining function, and the enclosing domain can be kept fixed. They use only ordinary compact-scale Cauchy stability, not future stability of the entire solution.

Therefore $W\cap\mathcal D_+$ is exactly the projection of $\bigcap_n F_n$. The strict versions at integers are equivalent to the original length quantifier by requesting a larger integer. The regularity of the outward generator at every crossing follows from the fixed reference condition, and the data assertion is invariant under marking-preserving isometries.

### Baire property and strategy

For completeness here is a direct proof even if the data space $X$ is nonseparable. Use $X=\mathcal D_+$ or one of its fibers. Consider finite sequences $\sigma$ of basic nonempty parameter balls with nested closures inside the preceding balls and diameters $<2^{-i}$ at step $i$. Let $A_\sigma$ be the open set of $x$ with a neighborhood whose product with each of these balls lies in the corresponding $F_i$. An infinite such sequence with $x\in A_{\sigma|n}$ at all stages gives a single limit witness by completeness. Conversely a witness gives such a sequence by product openness. For a finite prefix let $S_\sigma$ be the set of $x$ admitting an infinite continuation, and put $S_\varnothing=W\cap X$. Then $S_\sigma\subset A_\sigma$ and $S_\sigma$ is the union of its countably many successor sets.

Let $H_\sigma$ be the complement of the closure of the union of opens on which $S_\sigma$ is meagre. Then $S_\sigma\setminus H_\sigma$ is meagre. Indeed in that union take a maximal disjoint family of such opens. It is dense in the union and meagreness on disjoint opens combines by grouping the nowhere dense terms. The missing boundary is nowhere dense. Also $S_\sigma$ is nonmeagre on every nonempty subopen of $H_\sigma$. It follows that $A_\sigma$ is dense there and that the union of the successor $H$ sets is dense there. Removing all corresponding relative nowhere dense exceptions for the countably many prefixes leaves a branch through each remaining point of $H_\varnothing$. Hence $S_\varnothing$ has the Baire property and is residual precisely when $H_\varnothing$ is dense.

If $W\cap X$ is residual in a fiber, the responder can keep the data ball inside the current $H_\sigma$. In any next challenge there is a smaller open meeting $S_\sigma$ nonmeagrely. At such points an infinite continuation yields a witness in the current parameter ball. To keep a common enclosing domain, take the next successor rectangles witnessing the next test with one enclosing domain per rectangle. There is a countable choice of such rectangles covering all witnessing pairs in the current ball, by second countability of $X\times\mathcal P$ in a fiber. One of their corresponding projections with a witness in the smaller ball is nonmeagre in the challenge. Equivalently one may refine the prefix scheme in a fiber at the outset by allowing only those parameter balls and data neighborhoods admitting such a common enclosing domain, using a countable subcover of each test. Shrinking inside the resulting open patch and successor $H$ gives the next response. At every step the smaller data ball can have center in the fixed countable dense set.

Conversely, from a strategy take a maximal pairwise disjoint collection of possible response balls inside the initial space, recording one history for each. Their union is dense since a challenge fits in every open set. Repeat within each response, using its history. At every level the union is open dense, and a point in the intersection has a coherent play by disjointness. The single limit reference satisfies every test at that point. This proves residuality. Apply (13) and the zero-mass case of §6. A meagre exception in the open part is meagre in the whole space. This proves Theorem 6.

## 9. Remaining evolution problem

The strategy is an equivalence, not a constructed winning strategy. With a fixed complete spherical reference on a patch, a sufficient version is density there of the strict finite experiments of each integer length. That density can now be tested by **compact perturbations at a prescribed exact end on each tested class**, allowing the support to depend on the experiment. A simpler criterion is to produce such patches densely in each of a residual family of fibers. The reference must stay fixed on each such patch, or be chosen by the nested rule. Allowing it to run out to infinity with the requested length would already fail to distinguish a flat spacetime missing the future of a point from its full development.

The gluing does not generate the required post-crossing estimates. The local continuation results [#1796](https://github.com/tomato414941/truth-mines/pull/1796), [#1812](https://github.com/tomato414941/truth-mines/pull/1812), [#1821](https://github.com/tomato414941/truth-mines/pull/1821) and [#1826](https://github.com/tomato414941/truth-mines/pull/1826) require bounds in a window or on a past set. The exclusions [#1756](https://github.com/tomato414941/truth-mines/pull/1756) and [#1777](https://github.com/tomato414941/truth-mines/pull/1777) have hypotheses on an entire collapse region. No estimate here establishes those hypotheses on the actual causal pasts of late crossings. In particular a finite affine test concerns the **boundary**, and continuation of the underlying geodesics alone does not pass it.

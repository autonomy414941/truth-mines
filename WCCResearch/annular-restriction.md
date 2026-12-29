# A compact right inverse on distant annuli and open restriction to vacuum data on a ball

**Paper argument for audit, 29 December 2026.** The objective is to test the possible persistence of a finite obstruction to the affine criterion under **all** sufficiently small perturbations of vacuum data on a finite ball. Neither an asymptotic ansatz nor satisfaction of a linearized moment condition is imposed on those local perturbations. We use [Mao–Oh–Tao (MOT), Lemma 2.2](https://arxiv.org/abs/2308.13031), the charge variation in [critical-ends.md](critical-ends.md) Lemma 2 and its elementary packet identities. The long-annulus gluing and the near-Kerr exterior extension are **not** inputs.

## 1. The local extension problem

Use the marked three-dimensional data space $\mathcal D$, its future timelike part $\mathcal D_+$, the critical norms $p_j$ and the constraint map $\Phi$ in [critical-ends.md](critical-ends.md) §1. All data are smooth. Write $B_R=\{|x|<R\}$, $A_R=\{R<|x|<2R\}$, $A=A_1$. The restricted seminorms $p_{j;B_R}$, $p_{j;A_R}$ use exactly the same weights on the indicated sets. Let $Y_R$ be all positive vacuum data on the **closed** ball $\overline B_R$, smooth up to the boundary, in the relative smooth topology. This is a Polish space by the usual countable compact derivative norms, openness of positivity and relative closedness of the equations. A member of $Y_R$ is not assumed to have an extension. Use $r_R$ for restriction.

**Theorem 1.** For each $a\in\mathcal D_+$ and finite $m$ there are $j\ge m$, $C,c,t_0>0$ and a threshold $R_*(t)$ for $0<t<t_0$ with the following properties. For **each** $R\ge R_*(t)$ one can find $d\in\mathcal D_+$ such that
$$
       d=a\quad (|x|\ge 2R),\qquad p_m(d-a)\le Ct.                   \tag{1}
$$
At $d$ there is a continuous local section of $r_R$ through $d$ preserving this exterior exactly. More precisely if $u\in Y_R$ and
$$
             \Delta=p_{j;B_R}(u-r_R d)<c\,t^2/R ,
$$
the section gives $d_u$ satisfying
$$
       r_R d_u=u,\qquad d_u=d\quad (|x|\ge2R),\qquad
                  p_m(d_u-d)\le C(R/t)\Delta .                     \tag{2}
$$
The continuity claimed is in the full smooth topologies. In particular the estimate in (2) does not require smallness of all orders. One can take $R_*(t)=C_0/t$ increasing the constant and decreasing $t_0$ as needed.

There are open sets $\mathcal G_R\subset\mathcal D$ where the local section conclusion holds with constants depending on the center. They contain the constructed $d$ for every $m$ in (1). If $\mathcal S\subset\mathcal D_+$ is saturated under equality outside a compact set, then for every unbounded sequence of radii $R_i\to\infty$,
$$
   \bigcap_{N\ge1}\ \bigcup_{i\ge N}(\mathcal S\cap\mathcal G_{R_i})
                                                                       \tag{3}
$$
is an intersection of relatively open dense sets. It is dense when $\mathcal S$ is Baire. In particular this holds for the full timelike space and for **each** timelike leading-tail class. At a good radius the sections stay in the same exact-end class, regardless of what is done in any other part of that class. No Baire assertion about an exact-end class itself is used.

There is a sharp obstruction to removing the factor $R$ in (2). Even at a single fixed timelike datum, allowing the alteration to extend all the way to spatial infinity with **only** the ADM vector fixed still costs at least order $R\Delta$ for some local perturbations. See §6.

For comparison, local gluing by absence of Killing initial data (KIDs) and generic absence of KIDs are classical. See [Chruściel–Delay](https://arxiv.org/abs/gr-qc/0301073), [Beig–Chruściel–Schoen](https://arxiv.org/abs/gr-qc/0403042), and [Chruściel–Isenberg–Pollack](https://arxiv.org/abs/gr-qc/0403066). The issue addressed here is quantitative control as the annulus becomes nearly flat, including perturbations up to the actual boundary of the closed ball and centers **equal to the old end**. We construct a full right inverse after making an arbitrarily small exact vacuum change at a chosen radius. We require no assumption on local Killing fields of the original datum.

## 2. Linear ingredients

Use scaled variables $y=x/R$, $d^{[R]}=(g(Ry),R k(Ry))$. The scalar and vector equations scale by $R^2$. On $A$ let $X_s$ be pairs supported in $\overline A$ in $H^{s+2}\times H^{s+1}$ on all of $\mathbb R^3$, and $Z_s$ scalar and vector sources supported there in $H^s$. Use $s\ge4$ integer, the same Sobolev norms without support for backgrounds on a neighborhood of $\overline A$. Subtract $(e,0)$ from data when measuring background sizes. A pair of size $D$ in $X_s$ costs $C RD$ in $p_{m;A_R}$ after scaling back if $s\ge m+2$. We take $s\ge m+4$.

For $z=(h,p)$ put
$$
 Lz=\big(\partial_i\partial_j h_{ij}-\Delta_e\operatorname{tr}_e h,\
                    \partial_j p_{ij}-\partial_i\operatorname{tr}_e p\big).
$$
Write $\Phi((e,0)+w)=Lw+Q(w)$, and let $\Phi_2(z)$ denote the coefficient of $\epsilon^2$ in $\Phi((e,0)+\epsilon z)$. All product, first variation and Taylor estimates used below follow on the fixed domain by Sobolev multiplication and smooth inversion of a uniformly positive matrix. In particular $DQ(w)$ has norm $O_s(\|w\|)$ near zero, with the indicated two and one derivative losses. Define the ten moment functionals on $f=(f_0,f_i)$ by
$$
   {\cal M} f=(T f,H f),\qquad
   T f=\int f\,dy,\qquad
   H f=\left(\int y_j f_0\,dy,\ \int(e_j\times y)^i f_i\,dy\right)_{j=1}^3
$$
listing boosts before rotations. All ten vanish on $L X_s$. Let $J$ be a smooth compactly supported right inverse of $\mathcal M$ on the ten-dimensional space, constructed by a bump times the tests and its inverse Gram matrix. Write $\Pi=J\mathcal M$, $\mathcal Q=I-\Pi$.

By MOT Lemma 2.2 there is a bounded $\mathcal R:Z_s\to X_s$ with
$$
            \mathcal R\Pi=0,\qquad L\mathcal R=\mathcal Q .            \tag{4}
$$
Apply the double and symmetric divergence inverses to $\mathcal Q f$ and invert the Euclidean trace reversals. The operators and their commutators with one coordinate derivative are bounded with these gains at every integer order $s$ by (S3)–(S4), (T3)–(T4) there. The finite rank projection has the same commutator property by integration by parts. For the closed support use approximation by smooth compactly supported inputs in $A$, moving the boundaries inward a little before mollifying. The smooth outputs of the extended operators vanish to infinite order at the boundaries.

We will make use of the following elementary regularity observation. If an iteration on $Z_s$ uses these operators, compact smooth multipliers and smooth functions of the supported jets with smooth backgrounds, differentiation with $\partial^\nu$ gives its Fréchet differential acting on $\partial^\nu f$ plus a remainder bounded in $Z_s$ in terms of the background and the previous derivative norms through $|\nu|-1$. Indeed the highest derivative of a composition is linear on the highest jet. Commuting $\partial^\nu$ through an operator writes its commutator as a sum with one first commutator and $|\nu|-1$ other derivatives distributed before and after it. Use the Sobolev algebra property and the operator bounds at the corresponding orders. Thus a strict contraction at the base order, iterated from zero on smooth inputs, has bounded iterates in each higher order by induction. The fixed point is smooth by weak compactness or interpolation. It depends continuously at every order on smooth input varying in the full smooth topology. For the latter assertion the bounds are uniform along a converging sequence and interpolation uses convergence at the base order. The same argument applies to linear Neumann series whose base iteration is a contraction. Constants for these higher-order assertions may depend on $R,t$ and the background.

## 3. Compact packets spanning all ten moments

**Lemma 2.** Given any ten linear functionals on smooth compactly supported flat transverse traceless pairs in $A$, there are sixteen such pairs $z_i$ with disjoint supports, annihilated by the ten functionals and bounded in every $C^k$ independently of the functionals. Their quadratic moments $M_i=\mathcal M\Phi_2(z_i)$ have the following form, in the order (energy, momentum, six first moments).
$$
\begin{array}{c|ccc}
  & T_0 & T_{\rm vec}& H\\ \hline
 z_0  &-1&0&0\\
 z_i,\ i=1,2,3 & e_i'&-e_i&0\\
 z_{j,\pm},\ j=1,\ldots,6 & e_{j,\pm}'&0&\pm e_j
\end{array}                                                         \tag{5}
$$
Here the primed scalars are uniformly bounded. In particular the ten columns selecting the positive last signs form a matrix with uniformly bounded inverse.

Use the bump tensors of [critical-ends.md](critical-ends.md) Lemma 4. To recall the construction, apply the homogeneous polynomial differential operator
$$
 U\otimes U-|\xi|^2 V\otimes V,\qquad
 U=|\xi|^2 e_1-\xi_1\xi,\qquad V=\xi\times e_1
$$
to a nonzero compact radial bump. This gives a nonzero symmetric trace-free divergence-free tensor $h$ even about its center, with diagonal positive derivative Gram matrix by coordinate reflection symmetry. Translate and dilate to small balls. Each pair below lies in $\ker L$. For a pure second form $(0,p)$ the scalar quadratic density is $-|p|^2$ and momentum zero. For $p=\partial_d h$ and a Euclidean translation or rotation $Y$, integration by parts in the metric volume gives
$$
       \int Y^i(\Phi_2)_i(h,p)=-\tfrac12\int p:\mathcal L_Y h.
$$
The use of the Euclidean volume on the left is justified by the vanishing first-order momentum equation. Hence a packet centered at $v$ with $d$ a signed coordinate direction has momentum $-\tfrac12 d\int|\partial_d h|^2$ and rotation $v$ crossed with that momentum. The rotation around $v$ gives zero by parity. Its scalar quadratic density is even about $v$ by the scalar curvature expansion and the square of $p$.

For the first row take two identical pure second-form packets at antipodal centers. For the second take two **translated** copies with $d=e_i$ at opposite centers. Their momenta add and both first moments cancel. For a boost in the third row use one pure second form centered on the desired signed axis, with the sign reversed because the scalar density is negative. For a rotation use opposite centers with **opposite** derivative directions as in the reflected pair of Lemma 4. This time momenta cancel and rotations add. Take the centers and directions on the appropriate perpendicular coordinate axes. Normalize each construction by a positive scalar for (5). In each of the sixteen groups take eleven disjoint copies with this normalization, using distinct radii strictly between one and two before fixing all the small support sizes. A Euclidean unit vector of coefficients in the kernel of the ten linear tests on these eleven copies gives the desired $z_i$. Disjointness makes the quadratic entries sums with weights the squares of the coefficients. Thus all fixed entries in (5) are preserved. The unspecified ones stay uniformly bounded by the finite templates. No continuous choice in the linear tests is needed.

## 4. Producing an exact center on a single annulus

Take the small family $a(q)$ of [critical-ends.md](critical-ends.md) Lemma 2, with
$$
             T_\infty(a(q))-T_\infty(a)=q
$$
in units $(16\pi E,8\pi P)$. It is obtained from small graph tilts in local vacuum evolution with flat linear relabeling and a dilation. The determinant for these four parameters in physical units is $-E^2(E^2-|P|^2)$, which is nonzero here. The family has bounded first derivatives in each fixed weighted norm on a small parameter ball. For the flat physical sphere fluxes in that note,
$$
\begin{split}
 T_R(a(q))-T_R(a)&=q+O(|q|/R),\\
 H_R(a(q))-H_R(a)&=O(|q|(1+\log R)).
\end{split}                                                        \tag{6}
$$
Indeed the difference of the nonlinear remainders in the constraints is $O(|q|r^{-4})$ on the exterior. Integrate from $R$ to infinity for the first line, and from a fixed sphere to $R$ against a linear test for the second. This difference estimate, including the factor $|q|$, is important on a single annulus.

Put $w=a^{[R]}-(e,0)$ on the scaled annulus, of size $O(1/R)$. Use Lemma 2 with the ten components of $\mathcal M D\Phi_{(e,0)+w}$ as tests. Keep those packets fixed throughout the following parameter argument. For $u\in[-1,1]^6$ set
$$
 z(u)=z_0+\sum_{i=1}^3 z_i+
      \sum_{j=1}^6\left(\sqrt{1+u_j/2}\ z_{j,+}
                          +\sqrt{1-u_j/2}\ z_{j,-}\right).
$$
Then $\mathcal M\Phi_2(z(u))=(T_z(u),u)$ with $T_z$ uniformly bounded. All coefficients stay at least $1/\sqrt2$, even at the faces. These nonzero coefficients will be used again in the right inverse.

Fix $0<t\le1$ small and use parameters
$$
             q=t^2 v/R,\qquad v\in[-W,W]^4,
$$
where $W>1+\sup\|T_z\|_\infty$ is a fixed uniform bound. Interpolate from $a(q)$ on $B_R$ to $a$ outside $B_{2R}$ by a smooth radial cutoff in $A_R$, constant near both boundaries. In scaled variables add $(t/R)z(u)$ on $A$. Denote the resulting perturbation of flat in the scaled annulus by
$$
           w_*= w+\eta_q+(t/R)z(u),\qquad \|\eta_q\|\le C|q|/R.
$$
Here $\eta_q$ is the cutoff times $a(q)^{[R]}-a^{[R]}$. The constraint error $F$ of these scaled data belongs to $Z_s$ and has norm $\le C t/R^2$ since $Lz(u)=0$. In particular this bound includes the linear interaction with the old annular field.

Solve the projected correction equation on the closed support
$$
        f=-F-\big[Q(w_*+\mathcal R f)-Q(w_*)\big].
$$
For $R$ sufficiently large the bracket has Lipschitz constant $O(1/R)$ on the ball of radius $2Ct/R^2$ in $Z_s$. This follows from (4), $\|w_*\|\le C/R$ and the quadratic estimates of §2. Thus there is a smooth fixed point by the contraction and the regularity observation there. It depends continuously on $(v,u)$ and $\|\mathcal R f\|_{X_s}\le C t/R^2$. The corrected error is $-\Pi f$.

To choose the parameters, compute the ten moments of $-f$. The transition alone, before adding packets, contributes
$$
 \left(-q/R+O(|q|/R^2),\ O(|q|(1+\log R)/R^2)\right).
$$
In fact the linear term is the difference of outer and inner flux variations with respective scaling factors $1/R,1/R^2$ for the two lists. The outer variation is zero. Use (6) at the inner sphere. The nonlinear difference costs $O(|q|/R^2)$ on the fixed domain. For the packet change, the linear term at $w$ has exactly zero moments by construction. Using $w+\eta_q$ instead costs $O(t|q|/R^2)$. The quadratic term is $t^2(T_z(u),u)/R^2$ with Taylor errors $O(t^2/R^3)$. The correction bracket contributes $O(t/R^3)$. In total
$$
       \frac{R^2}{t^2}\mathcal M(-f)=
        \big(-v+T_z(u),u\big)+
             O\left(\frac{1+\log R}{R}+\frac1{tR}\right).             \tag{7}
$$
The constants depend on the central datum and fixed orders and templates, not on the choice of coefficients annihilating the mixed terms. Increase $C_0$ so each error is less than $1/2$ for $R\ge C_0/t$. If $(F_T,F_H)$ denotes the left side, the map $(v,u)\mapsto(v+F_T,u-F_H)$ sends the closed box into itself. Brouwer gives a zero of (7). Thus the corrected data are exact vacuum.

Scale back and denote these data by $d$. They have unchanged exterior, interior $a(q)$, and in the annulus differ from $a$ by $O(t)$ in $p_{m;A_R}$. The inner change costs $O(t^2/R)$ in $p_m$. Positivity follows on the interior from the family, and on the annulus from scaled smallness. This proves (1). At the resulting parameter values,
$$
  w_d=d^{[R]}-(e,0)
        = w+\frac tR z(u)+O_{X_s(A)}(t/R^2)                         \tag{8}
$$
on $A$, where the last bound denotes the ordinary annular Sobolev norms without a support condition. The data themselves are smooth across both boundaries.

## 5. The full inverse and the section

Let $P=D\Phi_{d^{[R]}}$, $E_1=P-L$ on supported inputs, so $\|E_1\|_{X_s\to Z_s}\le C/R$. First eliminate the zero-moment source block. Define
$$
      A_0=I+\mathcal Q E_1\mathcal R,\qquad
      U=\mathcal R A_0^{-1}\mathcal Q .
$$
Here $A_0$ is invertible on $Z_s$ by a Neumann series. The inverse preserves the kernel of $\mathcal M$. Hence $\mathcal Q P U=\mathcal Q$ and $\|U\|\le C$. The bounds with higher orders and first commutators hold for fixed center by §2 and
$$
  [\partial_j,A_0^{-1}]
      =-A_0^{-1}[\partial_j,A_0]A_0^{-1}.
$$
This identity is first used on smooth supported inputs, where both derivatives continue to be supported, then by the commutator estimates. The commutator with $E_1$ differentiates the smooth coefficients.

Use the ten columns in (5) with positive signs for the last six, now indexed by $i$ in that selection. Set
$$
             b_i=z_i-U P z_i,\qquad S_i=\mathcal M P b_i .
$$
Thus $\mathcal Q P b_i=0$. Since $L z_i=0$, $\|P z_i\|\le C/R$ and $\|U P z_i\|\le C/R$. Also $\mathcal M L=0$ on supported inputs. It follows that the change from $\mathcal M P z_i$ to $S_i$ is $O(1/R^2)$. By (8), expanding $D\Phi$ once, using the annihilation at $w$ and disjointness, we have
$$
        S_i=\frac{2t}{R} c_i(u) M_i + O(1/R^2),                      \tag{9}
$$
where $c_i(u)$ is the coefficient of $z_i$ in $z(u)$. Indeed $D^2\Phi$ at flat applied to $z_i,z_i$ gives $2\Phi_2(z_i)$, and its difference at $w$ costs $O(1/R)$. All the leading $c_i$ are bounded below. By (5) the matrix $S$ with these columns has inverse of size $\le C R/t$ for $R\ge C_0/t$, with $C_0$ enlarged once more.

With $\mathsf B$ the map whose columns are $b_i$, an **exact** supported right inverse is
$$
   \mathcal T=U+\mathsf B S^{-1}\mathcal M(I-PU),\qquad
       P\mathcal T=I,\qquad \|\mathcal T\|_{Z_s\to X_s}\le C R/t .     \tag{10}
$$
For the identity, $I-PU$ takes values in the image of $J$ and $P\mathsf B=JS$. The finite rank term has the higher-order and first commutator properties. To see this in the derivative on the input, commute it through $PU$ and integrate it by parts in $\mathcal M$, which has affine test functions. Derivatives on the output differentiate the fixed smooth $b_i$.

Now let $u$ denote local data in the statement of (2). Extend their difference from $d$ across the sphere by the usual continuous smooth extension operator for a closed ball, cutoff to zero near the outer sphere. This is applied to tensors componentwise **before** solving the constraints. In scaled variables use $g$ and $Rk$ and a fixed boundary collar on the unit ball, with the extension on $A$ depending only on the inner collar. For example use the Seeley extension in boundary product charts and a partition of unity. Each fixed output seminorm is controlled by finitely many input seminorms. Thus the added pair $b$ on $A$ has norm $\le C\Delta/R$ in the $s+2,s+1$ orders by taking $j$ sufficiently large. The errors on the two collars fit smoothly. The constraint error $G$ of the extended data is supported in $\overline A$, of size $\le C\Delta/R$ in $Z_s$. It vanishes to infinite order at the inner sphere since the local data satisfy the equations up to that sphere. No decay weight at the boundary beyond smooth support is used.

With $w_d$ as in (8), put $N(z)=\Phi(d^{[R]}+z)-\Phi(d^{[R]})-Pz$ on $A$. Solve
$$
      y=-G-\big[N(b+\mathcal T y)-N(b)\big].
$$
The bracket takes values in the supported source space. On a ball of radius $2C\Delta/R$ the Lipschitz bound is at most
$$
        C(\Delta/R+\Delta/t)\,R/t\le C'\Delta R/t^2 .
$$
Thus $\Delta<c t^2/R$ suffices with fixed small $c$. Equation (10) proves exactness and §2 gives smoothness and continuity. Scaling back the correction costs $C(R/t)\Delta$ in $p_m$, as claimed. The local data remain unchanged, and the scaled annulus stays positive by the same bounds. For the zero input the construction gives back $d$.

For a definite open set $\mathcal G_R$ take the centers admitting (10) with some finite constant at base order four and the higher-order and commutator properties above. The centers constructed using higher $s$ have this property too. In fact in the Neumann inversion for $A_0$ one can impose smallness at both orders four and $s$ by increasing $C_0$. The inverses agree by uniqueness and the finite matrix is the same. If $P'$ is sufficiently close, use $\mathcal T(I+(P'-P)\mathcal T)^{-1}$ with the same regularity argument. This proves openness. At such centers use the section construction at the base order, with center-dependent constants. In particular restriction on $\mathcal G_R$, or on its intersection with an exact-end saturated set, is an open map **into $Y_R$**. To see (3), in any prescribed relative neighborhood choose a controlling finite seminorm and then $t$ small. Construction (1) works for all sufficiently large $R_i$ and stays in the given saturated set. Each tail union is therefore dense.

## 6. Sharpness and the role of the charge

For $a\in\mathcal D_+$ consider $a_\lambda=(g(x/\lambda),\lambda^{-1}k(x/\lambda))$ and $u_\lambda=r_R a_\lambda$. Then $p_{j;B_R}(u_\lambda-r_R a)\le C_{a,j}|\lambda-1|$ for every fixed $j$, uniformly in $R$ and $\lambda$ near one. Yet by the charge estimate (6) applied to dilation,
$$
       T_R(a_\lambda)-T_R(a)
                  =(\lambda-1)T_\infty(a)+O(|\lambda-1|/R).
$$
For any extension $d'$ of $u_\lambda$ with $T_\infty(d')=T_\infty(a)$ and $D=p_{2;\{r\ge R\}}(d'-a)\le1$, the difference of nonlinear constraint remainders on the whole exterior is at most $C_a D r^{-4}$. Integrate the linearized rows using the exact constraints from $R$ to infinity. This yields
$$
             c_a|\lambda-1|\le C_a D/R                              \tag{11}
$$
for all sufficiently large $R$. The same lower bound on $D$ holds trivially with an adjusted constant for $D>1$ and $|\lambda-1|\le 1/R$. This proves the asserted linear radius loss, even if one fixes only the charges. At centers (1) used for a given $j$ the bounds can be made uniform for (11) and the local size estimate by constructing them with sufficiently many orders. In scaled linear form, $\mathcal M P w=\mathcal M(P-L)w=O(R^{-1})\|w\|$ on supported pairs already requires a norm of order at least $R$ for an inverse on arbitrary sources. We do not claim optimal dependence on $t$.

For the zero-charge Minkowski end, such unrestricted open restriction with exact end is impossible in general. Any complete vacuum filling with that end is flat-spacetime data by the rigidity statement of the positive energy theorem. But the restriction of arbitrarily small nonflat vacuum data to a ball need not have its intrinsic Gauss curvature tensor equal to the required second-form products. For instance use $g=(1+\epsilon x_1)^4 e$, $k=0$ on the ball, for $|\epsilon|R<1/2$. This is scalar-flat and smooth, and at zero $\operatorname{Ric}_{ij}=6\epsilon^2\delta_{i1}\delta_{j1}-2\epsilon^2\delta_{ij}$ by the conformal formula. The timelike charge hypothesis of the construction matters.

## 7. A category consequence for the dynamical question

Here is one use of the open sections. Let $U_i\subset Y_{R_i}$ be residual for each $i$, possibly given by countably many strict finite evolution tests at the corresponding radius. On $\mathcal G_{R_i}\cap\mathcal S$, restriction into $Y_{R_i}$ is continuous and open. The inverse image of $U_i$ is relatively residual there, even when that open image is proper. The exceptions are meagre in $\mathcal S$ since the good patches are open. Combining with (3), for residual data in a Baire $\mathcal S$ as above there are arbitrarily large good radii and the data at **every** good radius on the list satisfy the corresponding local generic conditions. The same argument applies on prescribed open subsets of the local input spaces.

More pointedly, suppose a relatively nonempty open patch of $\mathcal S$ fails an assertion $F$, and an intrinsic finite experiment in the domain of dependence of $B_R$ would imply $F$. For all sufficiently large $R$ there is an open patch of **unrestricted** local vacuum data in $Y_R$ on which the experiment fails. In fact choose $m\ge2$ and a seminorm neighborhood inside the failure patch, choose $t$ so (1) fits with margin, and decrease $c$ in (2) if necessary. The resulting failure neighborhood contains the whole $p_{j;B_R}$ ball of radius $c t^2/R$ about $r_R d$. The extension agrees with the original exterior for every local perturbation in this ball. The input radius $R$ can be chosen after the patch and $t$. A stronger radius-independent version when charges are free is possible by using an exterior inverse instead of a compact one.

An intrinsic finite experiment here must be determined on the common local development, for instance by strict segments whose entire past footprints are in $B_R$. A generator known only to exist as a local geodesic does not qualify without controlling competitors from the full starting side. This local transfer result does not prove the requisite density of any late-time experiment. In particular it does not change quantification over a single reference cut into permission to move the reference for each length.

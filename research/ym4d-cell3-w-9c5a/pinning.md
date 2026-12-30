# A time-zero variance floor for every locally good terminal pinning

30 December 2026, w-9c5a. Proof for review. This strengthens the quantifier on the conditioning in [the earlier time-zero estimate](spatial.md) in a shorter range of strides. It uses a local conditional energy estimate from [the graded collar](collar.md) and the coordinates of [the fourth-power action bound](residual.md). It concerns the homogeneous isotropic periodic four-dimensional SU(2) Wilson lattice with the normalized centered 81-shift hierarchy. The observable is spatial and gauge invariant.

## 1. Statement

Write $B=\beta$, $K\ge2$, $k=K+1$, $m=2^K$, $n=m/4$, $M=m/2=2n$, $V=U^K$. Put $c_0\le\kappa_j/B\le C_0$ with fixed positive endpoints. There exist constants $p,C,v>0$, $m_0$ such that for
\[
     m\ge m_0,\qquad B\ge C m^4 k^p,\qquad
                       \min_i L_{i,\rm term}\ge C k^p
 \tag{1}
\]
one can use a smooth electric-zero real function $f=f_{B,m}$ of the bare spatial links at time zero in a cube of side $C m$, satisfying
\[
        |f|\le1,\qquad
        \sup_X\sum_e\|\nabla_e f(X)\|^2\le C B/m .
 \tag{2}
\]
For **every** terminal field with
\[
              q_p(V)=|1-V_p|\le (C k^p)^{-1}
           \quad\text{within terminal distance } C(1+\log k)
                            \text{ of the test},
 \tag{3}
\]
\[
                            \operatorname{Var}(f\mid V)\ge v .
 \tag{4}
\]
Use the maximum metric in four dimensions and the canonical positive density on the finite lattices. Outside the prescribed neighborhood the terminal data are arbitrary. One may even pin all history links beyond distance $C k$ with arbitrary values, while requiring (3) only on the smaller neighborhood, increasing the constants. This last assertion uses the local form of the exterior estimate explained below. Every gradient here is in the unit quaternion metric.

Together with the all-field action sandwich in [the action bound](residual.md), this realizes the three **types** of estimates (H1)–(H3) simultaneously at strides $m\le B^\alpha$ for fixed $\alpha<1/4$, subject to the period condition and sufficiently large parameters. The radius in (3) grows logarithmically in depth and its chord threshold is inverse polynomial in depth. These are significant qualifications. In particular (4) is a deterministic pinning assertion on this neighborhood. The previous estimate in probability over the pins reaches much larger strides. Neither one supplies a physical-scale mass bound.

## 2. The spatial observable

Use spatial coordinates $(x,y,z)$ and time $t$. A superscript spatial step below means the deterministic 27-shift analogue $P$ of the four-dimensional link map, with weights $2^{-3-|z'|_1}$ for shifts $z'\in\{-1,0,1\}^3$, independent shortest connectors, a straight double and normalization to length one. Take $J=K-2$ steps. Observe the positive $xy$ square based at $(0,2,0)$ on that last grid, i.e. $(0,M,0)$ in the original grid. Take the backward boxes of Section 2 of the earlier time-zero estimate, translated to this base. Each is obtained by doubling the preceding coarser box and adding two sites on either side, beginning with a radius-two final box. They and a fixed enlargement fit inside the chosen chart by (1).

On the ambient quaternion arrays $Y$ of the initial box first normalize each link to length one. Use the same length cutoff as in the earlier estimate, one for minimum length at least $3/4$ and zero at or below $1/2$. Multiply by the cutoffs of the largest square chords on each spatial box at levels $0$ through $J$. Use here the **common** threshold
\[
                            d=\epsilon_0/k
\]
with $\epsilon_0$ a sufficiently small constant. The cutoffs are one through $d/2$, zero from $d$ and Lipschitz with constant $C/d$. Write their full product including the length cutoff as $A(Y)$. On this active set every needed normalized mean is well defined, by the bounded fillings. Let $P_\square$ be the final square, and define
\[
        O(Y)=A(Y)\cos(\sqrt B\,|\operatorname{Im}P_\square|),
        \qquad f(X)=\mathbb E_\xi O(X+\xi)
 \tag{5}
\]
with zero extension at a vanishing cutoff and independent centered ambient Gaussian noises of covariance $I_4/B$ on the initial spatial links. This is a single fixed observable independent of the pinning. Gauge invariance of $O$ and isotropy of the smoothing imply gauge invariance of $f$. An electric sheet can be displaced off this contractible support by a vertex gauge. Smoothness follows by convolution.

For the gradient estimate use the horizontal derivative bound (5)–(6) of the earlier time-zero estimate. The straight transported part at each spatial step has second-norm operator bound $1/\sqrt2$ by row sum 2 and column sum at most $1/4$. The connectors are a vertical derivative up to operator error $C d$ by small face chords. Exact gauge equivariance propagates the vertical part vertically, and each chord and the final norm annihilate vertical variations. The product of the remaining bounds through level $j$ is at most $C 2^{-j/2}$ since $J d$ is bounded. The initial normalization has bounded derivative on the active set. Hence
\[
          {\rm Lip}(O)\le C\left(1+\sqrt{B/m}
                         +\sum_{j=0}^{J}2^{-j/2}/d\right)
                    \le C'\sqrt{B/m}
 \tag{6}
\]
by (1). Maxima use the individual Lipschitz bounds, and the locally Lipschitz zero extension gives the global estimate by restriction to lines. This proves (2). The initial noise variance is chosen to permit the discrete Wilson transfer estimate as well.

## 3. Local coordinates and the likely small set for each pin

We use positive polynomial majorants $P_0(k)$ in bounds below, allowed to increase finitely many times. They exclude positive powers of $m,B$. Use a lifted four-dimensional box of a **fixed** sufficiently large radius in terminal units containing the entire observable, all paths of the variation below and margins for the local estimates. Require small terminal chords on its fixed enlargement. The smooth reference links $R_j$ of Section 2 of the action bound can be put in a common radial frame there. For $h_j=2^j/m$,
\[
                         |1-R_j|\le C h_j\max_{\rm loc} q(V).
\]
The spatial slice at time zero is retained by every grid. Changing all frames consistently on the lifted box and on its retained sites preserves the conditional calculation after the corresponding change in the fixed data. The observable is gauge invariant.

In the residual coordinates of that proof,
\[
   U^j_e=\exp z_{j,e}\,R_{j,e},\qquad
               z_j=\mathcal I_j z_{j+1}+r_j,\qquad z_K=0 .
 \tag{7}
\]
On each even-rooted $2^4$ block the tree entries of $r_j$ vanish, with free entries on all other links. Here $\mathcal I_j$ inserts half the multilinear interpolation of the coarse parallel component in the **three transverse variables**, transporting to the fine base along the fixed short reference paths. It uses the same longitudinal value on both halves in a flat frame. Put $r_x$ for all free variables assigned to a terminal cell $x$ by link base. The density in these variables is, up to constants,
\[
              e^{-\mathcal S(r)},\qquad
       \mathcal S=B\mathcal E+\mathfrak p .
 \tag{8}
\]
Here $\mathcal E$ is the bare action plus $\sum (\kappa_j/B)D$ and $\mathfrak p$ is the sum of the Bessel log losses and the negative log Haar sine-squared factors on the free principal logarithms. The free chart restrictions are $|z_{j,e}|\le\pi$. The triangular change has unit determinant on the free real coordinates and the redundant tree Haar variables have total mass one.

Only a fixed neighborhood of the test needs these coordinates. With exterior link values fixed one can perform this change just on complete blocks of a larger terminal box, using the incident-link convention in Section 3 of the graded collar. At each step prescribe the tree targets from the already fixed coarser logs, rotating finer levels at retained sites, with all changes identity outside the varied vertices. For inputs near a block boundary use the fixed exterior logs for any frozen coarser values. The conditional product Haar argument is unchanged. Formula (7) and (8) apply to all terms of the variation in the smaller box. Changing a free entry influences finer rows only within a bounded distance in terminal units by the geometric sum of stencil radii. Thus the variation has no effect on the exterior, and boundary chart restrictions outside that distance do not move. Equivalently one can first condition on the larger exterior box and use these local coordinates for the remaining integration. All gauges used for the reference on interior patches can be extended to the boundary by arbitrary consistent site choices.

For any prescribed inverse polynomial $\eta(k)$, the set
\[
                        |r_x|\le\eta
          \quad\text{for every required cell in the fixed box}
 \tag{9}
\]
has conditional probability at least $3/4$ for every pinning in (3), increasing $p,C$ of (1)–(3) as necessary. Here and below choose the fixed box to include all needed enlargements. To prove this use the local converse (7) of the action bound. Each $|r_x|^2$ is bounded by $P_0(k)$ times the summed nearby nonnegative classical costs once those are below an inverse polynomial. These costs are bounded by the corresponding full $E$ of the graded collar since the Bessel losses are nonnegative. In (3)–(4) of that estimate the deterministic contributions for each of these fixed cells are bounded, in energy units, by
\[
             C\left(m^4/B+\delta^2+ e^{-c R_1}
                                  + m^4 e^{-c R_2}\right)
 \tag{10}
\]
with $\delta$ the terminal chord bound, $R_1$ the good terminal radius and the last term present only with exterior history pins at radius $R_2$. Indeed in the stopped positive series of Section 4 of that estimate the terminal $Q$ terms are still bounded by the full exponentially summable kernel applied to $Q$. Only the stopped exit energy uses the larger factor $m^4$. Taking $R_1=C(1+\log k)$, $R_2=C k$, and the parameters as in (1)–(3), makes (10) smaller than the required inverse polynomial. The exponential tail and a union bound over the fixed cells prove (9). This argument works after a further conditioning on exterior values at radius $R_2$, integrating them out afterwards if desired.

After changing to these frames the noise in (5) may be generated anew by isotropy. Independently, with probability at least $3/4$ it satisfies
\[
                  \|\xi\|_3\le\eta
\]
on the initial spatial box, using counting measure and Euclidean length per link. Indeed $\mathbb E\|\xi\|_3^3\le C m^3/B^{3/2}$. Take $\eta$ small enough for all the estimates below. The resulting joint good set has probability at least $1/2$.

## 4. One penultimate link

In the level $K-1$ grid take the positive $y$ link based at $(1,1,0,0)$ in $(x,y,z,t)$ coordinates. It is free because it crosses a block boundary. Vary only its residual three-vector, in the chosen frame, translating it by
\[
       \frac{u}{\alpha_n\sqrt B},\qquad u\in\mathbb R^3,\qquad
             \alpha_n=\frac14\left(\frac{5n^2+1}{6n^2}\right)^3 .
 \tag{11}
\]
Write $T_u r$ for the translated free coordinates. The terminal links do not move. We prove, on (9) and the good noise event, for $|u|\le8\pi$,
\[
 \begin{split}
       A&=1\quad\text{throughout the variation},\\
       Y(T_u r,\xi)&=Y(r,\xi)+u+e,\qquad |e|\le 1/8,
               \qquad Y=\sqrt B\,\operatorname{Im}P_\square ,\\
       \mathcal S(T_u r)&\le\mathcal S(r)+b(r)\cdot u+C_5|u|^2 .
 \end{split}
 \tag{12}
\]
The vector $b$ is the derivative at zero in $u$. There is **no bound on its magnitude** in this assertion. The whole translated ball stays in the physical chart, since the coordinates on the affected cells are small by (7), (9), $\alpha_n\ge125/864$, and $B^{-1/2}\ll\eta$ with our choices. Unaffected chart coordinates are unchanged. It suffices to prove derivative estimates with twice the initial smallness.

### The flat response

For a unit color increment on that residual before the factor in (11), the flat variation on the bare grid has just the $y$ component
\[
         w_y(x,y,z,t)=\frac1M\,\tau(x/M-1)
               \mathbf1_{[M,2M)}(y)\,\tau(z/M)\tau(t/M),
                    \qquad \tau(a)=(1-|a|)_+ .
 \tag{13}
\]
This follows by repeated linear interpolation in the transverse directions and longitudinal duplication with the factor $1/2$ per step. The same formula holds at finer intermediate grids with $M$ replaced by the refinement from level $K-1$. At time zero the bare $xy$ curl is the forward difference in $x$ of (13).

On flat data the spatial face map sums the four translated small squares and averages over shifts. Connector derivatives cancel in the curl. At stride $n$ its row sum is $n^2$. The normalized row is a product of the following probability masks. Put $a_n(j)=(n-|j|)_+/n^2$, and let $b_n$ be its convolution with the uniform measure on $0,\ldots,n-1$. Use $b_n$ in each square direction and $a_n$ in the other spatial direction. This follows by adding independent dyadic digits for the two small-square offsets, and using that the shift at each step is the difference of two independent fair bits in each axis. The dyadic sum of the latter shifts is the difference of two independent uniforms.

The $x$ offsets are in $[1-n,2n-2]$, where the difference of $\tau(x/M-1)$ is $1/M$ on nonnegative offsets and zero elsewhere. With the observed base displaced by $M$ in $y$, the same nonnegative-offset restriction comes from the longitudinal interval. Each factor has probability
\[
         p_n=\sum_{j\ge0} b_n(j)
             =1-\frac{n^2-1}{6n^2}=\frac{5n^2+1}{6n^2}.
\]
Indeed the lost fraction is $\sum_{j=1}^{n-1} j(n-j)/n^3$. The $z$ factor is $\sum_j a_n(j)\tau(j/M)=p_n$ by the same sum. Consequently the derivative of the imaginary square is exactly $n^2 p_n^3/M^2=\alpha_n$ times the color increment. This verifies the normalization in (11).

### Stability on the spatial slice

All norms in this paragraph are unweighted $\ell^3$ on spatial arrays, with the color norm inside. On the retained time-zero plane the interpolation in (7) for a spatial component uses only coarse spatial vectors on that plane. The row and column sums of its positive scalar majorant are $1/2$ and $4$. Its third-norm operator bound is one. Each residual level on the fixed box has third norm at most its second norm, which is $O(\eta)$ by (9). Use nested patches with a bounded total enlargement in terminal units. Summing over the levels gives a third norm $O(k\eta)$ for the initial spatial log array. The reference logs add at most $C\max_{\rm loc} q(V)$ by their $O(h_0)$ size. All reference transports in one interpolation differ from identity by at most $C h_j\max q(V)$. Thus the derivative array for a unit residual displacement differs in third norm from (13) by at most $P_0(k)\eta$, telescoping the products with the preceding norm bound, taking the terminal chords at most $\eta$. These estimates also hold after the indicated translation. Taking logarithms of the initial normalized noisy links costs a smooth map near the identity. Its value at the trivial, noiseless array is zero and its derivative on the algebra increments there is identity. The small input and noise norms show that the initial spatial logs are bounded by $P_0(k)\eta$ and the derivative array is changed from the flat one by at most $P_0(k)\eta$ in third norm.

Here is the iteration bound needed for the full derivative, including gauge rotations of the observed square. In log coordinates the flat spatial link derivative is
\[
                         C_1=S+G H .
\]
Here $S$ averages the translated straight sums, $H$ is the mean of the initial connector increments and $G$ is the coarse vertex difference, with the initial minus final sign. This follows by differentiating the paths at identity. The map $S$ has third-norm operator bound one by row sum 2 and column sum $1/4$, and $H,G$ have bounded norms. Exact infinitesimal covariance gives $C_1 G=G\mathcal R$, with $\mathcal R$ restriction to the even vertices, a contraction. Expanding by the first occurrence of $G H$ yields
\[
                           \|C_1^j\|_{3\to3}\le C(1+j).
 \tag{14}
\]
Use full lifted grids with the initial spatial log data zero-extended outside the needed patch. Locality ensures equality on the desired cone. The nonlinear log map differs from $C_1 z$ by at most $C\|z\|_3^2$ in third norm, and its derivative differs by at most $C\|z\|_3$ in that operator norm, by smooth finite stencils, bounded overlap and $\|z\|_\infty\le\|z\|_3$. Iterating the telescoped differences against (14) gives at every step a log norm at most $P_0(k)\eta$. For example if the initial bound is $d_0$, bootstrap $2C k d_0$ using the error at most $C'k^2(2Ck d_0)^2$ and take $k^3 d_0$ small. For derivatives the same telescoping has error bounded by $C' k^2$ times the maximum log norm times the maximum derivative norm. Absorb it to bound the derivative and then use it to bound the difference from the flat derivative by $P_0(k)\eta$. All these polynomial estimates are fixed before choosing $\eta$.

All cutoffs are therefore one on the segments in (12) for sufficiently small inverse polynomial $\eta$. The final square is a smooth function of finitely many links, so its imaginary derivative differs from $\alpha_n I$ by at most $P_0(k)\eta$. After the normalizations, integrate this bound over $|u|\le8\pi$ and decrease $\eta$ to prove the first two assertions of (12). The use of the critical third norm on the spatial slice avoids a factor proportional to a power of $m$.

### The cost of the variation in four dimensions

For the last inequality in (12) we need a constant upper bound on the second derivative of $\mathcal E$ in the selected three directions. A polynomial bound alone would lose the constant variance. First at flat data take a unit color and write $R$ for the refinement from the level of the selected link to any finer grid. The interpolated perturbation has (13) with $M$ replaced by $R$. Its sup norm is at most $1/R$. Every linear face curl is bounded by $C/R^2$, since only transverse differences act on the nonzero component. There are $O(R^4)$ affected links. This bounds the total bare curl norm squared by a constant.

For the linearized transition on that grid, compare its centered derivative to the straight double sum, which gives exactly the prescribed coarser variation by interpolation. On every link the difference is at most $C/R^2$ by fillings in the flat linear curl. Except at $O(R^3)$ stencils meeting the finitely many planes where the piecewise multilinear formula changes, the bound improves to $C/R^3$. Indeed expand the link array in its spatial and temporal arguments to affine order on the stencil. The affine field has constant linear curl and the averaged difference vanishes by centered shift and the canceling expected connector areas. All second differences of the smooth polynomial pieces are bounded by $C/R^3$ on the stencil. Thus the squared loss summed over the grid is bounded by $C(R^{-1}+R^{-2})$. Sum over the dyadic $R\ge2$. At the last step into the fixed terminal field only finitely many links are influenced, with bounded coefficients. The flat Hessian on these three coordinates is therefore bounded by a constant, uniformly in $K$, by the upper precision ratio.

For the actual small data use the Hessian comparison along reference and residual logs in Section 3 of the action estimate. It bounds the change in operator norm on the fixed box by $P_0(k)\eta$. For clarity, the flat curl and straight discrepancies bound the first derivatives of the squared-defect lists. Interpolation on four-dimensional link fourth norms has norm at most one. Differentiating a transport along the small reference path inserts a reference log of fourth norm $O(\eta)$ times a varying link of fourth norm at most $P_0(k)$. Such products have second norm at most $P_0(k)\eta$, and each interpolation step adds only a polynomial loss in the resulting flat curl estimates. The local map of the link variables into the plaquette and transition defects is smooth on the small chart. Its nonlinear first-derivative difference has the same fourth-times-fourth bound, with second derivatives bounded by the same product estimate. This is the comparison following (11) there. The scalar terms in $\mathfrak p$ have bounded log-link derivatives up to second order near flat inputs by the polar formula and the Haar chart. There are $O(m^4)$ of these terms in the affected patch, each composed with linear rows of norm at most $P_0(k)$. Hence in (8) the Hessian after dividing by $B$ along the variation is bounded by
\[
                       C+P_0(k)\eta + P_0(k)m^4/B\le C'.
\]
This argument applies throughout the small translated balls, with the exterior and all remaining variables frozen. Taylor's formula with (11) proves the last assertion of (12).

## 5. Both signs in a favorable half-ball

We give a direct translation argument so that a critical point of the cosine, a large conditional slope of the energy, or a large central radius causes no loss in the variance.

At a good pair $(r,\xi)$ let $a$ be the unit vector in the direction of $b(r)$ in (12), using any fixed direction if $b=0$. On
\[
                 |u|\le8\pi,\qquad a\cdot u\le0
\]
the new density is at least $e^{-C_5(8\pi)^2}$ times the old one by (12). The same half-ball contains, for **each** sign $\sigma=\pm1$, a ball of radius $1/8$ on which
\[
                         \sigma O(T_u r,\xi)\ge3/4 .
 \tag{15}
\]
Here the notation for $O$ includes evaluation on the noisy initial spatial links in (5). Indeed take $z=Y(r,\xi)-4\pi a$ and $d'=z/|z|$, choosing a fixed unit vector at zero. The line $u=-4\pi a+t d'$ for $0\le t\le2\pi$ lies at distance at least $2\pi$ from both boundaries. The radius $|Y(r,\xi)+u|=|z|+t$ traverses a complete period. At a point giving the desired sign, changing $u$ within radius $1/8$ and using the error of (12) changes the cosine by at most $1/4$. The cutoffs are one by (12). This proves (15).

For each sign integrate over the joint good set and over $u$ in the fixed full ball of radius $8\pi$. A volume at least that of the $1/8$ ball at each good point gives the specified sign and the density lower bound. At each fixed $u$ change variables $r'=T_u r$ on that domain. It is a translation of free coordinates with Jacobian one. The noise remains fixed and its measure unchanged. The resulting integral is bounded above by the volume of the full $8\pi$ ball times the conditional probability of $\{\sigma O\ge3/4\}$. Consequently
\[
        \Pr_*(\sigma O\ge3/4)\ \ge\
         \frac{e^{-C_5(8\pi)^2}}{2}
                  \frac{{\rm Vol}_3(B_{1/8})}{{\rm Vol}_3(B_{8\pi})}>0
 \tag{16}
\]
for both signs, where the star denotes the prescribed data. The change of variables uses only fixed translations.

It follows by two independent copies that $\operatorname{Var}_*O\ge c_*>0$. By Gaussian Poincaré and (6),
\[
   \operatorname{Var}_*O=\operatorname{Var}_* f+
                  \mathbb E_* \operatorname{Var}_\xi O(X+\xi),
        \qquad
                \operatorname{Var}_\xi O(X+\xi)\le C/m .
\]
Raise the absolute lower cutoff $m_0$ so $C/m\le c_*/2$ to prove (4). The radial frame and prescribed tree gauges do not enter the observable after convolution. They were used to integrate its conditional variance.

## 6. Implications and remaining qualifications

On translation invariant periodic laws with the period assumptions for the pressure conclusion in the action bound, the probability of (3) tends to one in the window (1) as $k\to\infty$. More explicitly use separate exponents in the construction. First fix a chord threshold $(C k^{p_1})^{-1}$ and good radius $C(1+\log k)$ sufficient in Section 3. Then take the exponent $p_2$ of $B\ge C m^4 k^{p_2}$ large enough for all the small-set estimates. The expected terminal squared chord is $O(1/B)$ by the pressure comparison and terminal translation invariance. Thus the probability of failing (3) is at most $C(1+\log k)^4 k^{2p_1}/B$, which tends to zero, also with the common fixed exponent in (1) and (3) since $m=2^K$. The pressure comparison uses $\log B\le C L_{0,\rm term}$, or one may take the time vacuum limit first. This restriction is unnecessary for the conditional statement itself. By conditional variance the unconditional variance is then bounded below.

For the time vacuum, pass to the limit of periodic time lengths for these bounded local observables, with the large spatial periods as above. The one-bond Gaussian smoothing inequality of w-3e71, in the form used in Section 3 of [the slice estimate](slice.md), gives the mean squared increment of $f$ at most $\operatorname{Lip}(O)^2/B\le C/m$ on adjacent time slices. The assumptions are precisely the ambient smoothing of (5), the gauge invariance and the positive complementary Wilson transfer. Thus the vacuum vector $f\Omega$ has $\langle f\Omega,(1-T)f\Omega\rangle\le C/m$ for the normalized one-step transfer. Subtract the vacuum mean and use (4) averaged over the pins. The spectral theorem gives a neutral lattice gap upper bound $C'/m$ for sufficiently large $m$. This step uses the discrete transfer. The stronger $C/\sqrt B$ lattice bound of [the perimeter argument](perimeter.md) remains available for the unconditional gap.

In the order of choices, fix the support and the flat finite-cost direction first, then $\eta$ small enough for (12), with a fixed inverse polynomial sufficient by (14) and the local derivative comparisons. Choose the good neighborhood and exponents as in (10), the period margins, and finally the lower bound on $m$ for the convolution error. No prior conditional score estimate is required.

`pinning_checks.py` verifies the three factors in $\alpha_n$, compares the full 27-shift nonlinear derivative on perturbed arrays, and uses a separable tensor contraction for the four-dimensional cost, checked against the actual nonlinear 81-shift map. At refinement $16{,}384$ the squared bare curl of the prolonged single link is about $2.666667$ and the sum of the preterminal transition squared errors is about $0.631443$. With jumps in place of the transverse tents the bare squared curl is $6R$ at refinement $R$. The script checks resonance and cutoff-derivative counterexamples and both signs in the same descent half-ball, including central radii up to $10^6$. These finite computations do not establish uniform constants.

At the physical stride, the replacement of the local history by the small set (9) fails quantitatively by [the sharp conditional history calculation](fibre.md). Also the two-loop ratio $\kappa_j/B$ then leaves the compact interval. Thus the proof gives no physical mass bound and requires a different treatment of the typical fine fluctuations for continuation to fixed physical scale.

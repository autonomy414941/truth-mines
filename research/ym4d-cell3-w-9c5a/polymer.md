# A convergent nonlinear polymer expansion for a growing stack of centered kernels

30 December 2026, w-9c5a. Proof for review. We keep **all** the finer levels as integration variables in the normalized Wilson-to-terminal density. The method uses overlapping averages of local Taylor remainders and complex interpolation in the *Gaussian correlations*. No complex continuation of the compact-field Bessel denominator is needed. The computations in `polymer_checks.py` and `polymer_graph_checks.py` are stress tests.

## 1. Scope and conclusions

Use the notation and hypotheses of [the action sandwich](sandwich.md), increasing the period constant if needed. In particular $m=2^K$, $B$ is the bare inverse coupling, every $\kappa_j/B$ lies in a fixed compact subinterval of $(0,\infty)$, and all terminal periods exceed $C_*m^6$. Impose
\[
 B\ge B_0 m^{128},\qquad
                     \max_P |1-V_P|\le\epsilon m^{-90}.
 \tag{1}
\]
The conclusions below hold uniformly in the volume and in $K\ge1$ in this range for the centered 81-shift kernel. These powers are conservative.

* In the recursive tree gauge the classical cost $\mathcal E_V$ has a unique global minimizer $U^\star$. Use left exponential coordinates about it, and let $H$ be the Hessian there. There is an exact formula
\[
 \begin{split}
 I(V)&=e^{-B\mathcal E_V(U^\star)}
   \prod_{j,e}g(\kappa_j|M_e(U^{\star,j})|)\,
    (2\pi/B)^{dn/2}(2\pi^2)^{-dn/3}(\det H)^{-1/2}
                 \exp(\mathcal R(V)).
 \end{split}
 \tag{2}
\]
Here the product is over all output links of all transitions, $n$ is the number of terminal vertices and $d=147(m^4-1)/15$. The remaining logarithm has an absolutely convergent connected expansion.
* More precisely partition the terminal sites into blocks of side comparable to $m^6$. Call these **large blocks** to distinguish them from the elementary $2^4$ blocks used in the integration. In the large-block graph $\mathcal R$ is the logarithm of a gas with nonempty supports $A$ of large-block indices, incompatible when fixed-radius enlargements overlap. With $\tau(A)$ the minimum spanning tree length in the periodic sup metric, the activities obey
\[
 \sup_a\sum_{A\ni a} |w_A|
               e^{c\tau(A)+2|A|}\le C\,m^{102}/B .
 \tag{3}
\]
There is also an exponentially decaying bound on the effect of changing the exterior data, proved in Section 7. This matters because a grouping by integration sites alone would not imply locality as a function of $V$.
* For any one input level $0\le j<K$ and distinct designated plaquettes $\mathcal P$ there, in the **conditional law given this $V$**,
\[
 \Pr\{ |1-U^j_p|\ge u_p\ \text{for all }p\in\mathcal P\mid V\}
          \le \exp\left(C|\mathcal P|-c B\sum_{p\in\mathcal P}u_p^2\right)
              \qquad (u_p\ge m^{-6}).
 \tag{4}
\]
The same estimate holds for a list on $l$ distinct levels with $c/l$ in place of $c$. In particular no full price per repetition through arbitrarily many levels is claimed. The [rough star](star.md) precludes such an estimate.

The range of growing depths is logarithmic in $B$. The decay metric is in blocks of growing size, and the uniform conditional neighborhood in (1) shrinks with $m$. This is not a proof of convergence at arbitrary physical depths. For the unconditional pressure and all-threshold Peierls estimates the [sandwich](sandwich.md) gives a larger range, without a terminal-field restriction.

## 2. A stationary point with a global quadratic barrier

We use constants independent of $m$ and the volume, allowing them to change between inequalities. Write $z$ for the simple-section coordinates in the sandwich proof. A fixed range matrix on those variables with spectrum in $[c m^{-5},C]$ has inverse entries bounded by
\[
                   C m^5\exp(-c\,\operatorname{dist}/m^5)
 \tag{5}
\]
in **terminal cells**, by the geometric series after scaling by a constant above the spectral maximum. A term must have degree at least distance divided by the range to connect the two entries. Its inverse row sums in absolute value are at most $C m^{29}$, using $O(m^4)$ scalars per cell and the four-dimensional shell count. We use the same argument for the averaged Hessian on any very small coordinate segment.

By (7)–(9) of the sandwich proof, the Hessian at $z=0$ satisfies this condition. Each entry of the gradient there is $O(\epsilon m^{-90})$ by local fillings, since at flat data every local first derivative vanishes. Hessian row sums vary by at most $C\|z\|_\infty$ in the small chart by bounded incidence. The iteration map subtracting the gradient multiplied by the inverse Hessian **at zero** is a contraction on $\|z\|_\infty\le c_*m^{-50}$ for small $c_*$, then small $\epsilon$. Thus a stationary point $U^\star$ exists with
\[
              \|z^\star\|_\infty\le C\epsilon m^{-61}.
\]
In left exponential coordinates $x$ about $U^\star$ the Hessian $H$ satisfies the same two-sided spectral bounds by the small chart change. These assertions use only real differentiability near $|M|=1$.

Group classical terms by terminal cell $X$ as $e_X(x)$ in these new coordinates. Define the local Taylor remainders with their linear terms removed,
\[
             b_X(x)= e_X(x)-e_X(0)-de_X(0)[x].
\]
Their sum is the energy difference since the point is stationary. Globally for principal coordinates, $|b_X(x)|\le C\sum_{i\ {\rm near}\ X}|x_i|^2$, where the sum can use the actual local incidences of the terms. Indeed near zero the Hessian is bounded and at a fixed distance one can use the bounded term and derivative. In particular change of any term by truncating part of a field can be bounded by the sum of these two quadratic majorants. Denote by $\mathcal P$ any marked faces on $l\ge1$ input levels, and define
\[
      \mathcal M(x)=l^{-1}\sum_{p\in\mathcal P}
                 |1-U_p|^2\,\mathbf1_{\{|1-U_p|\ge m^{-6}\}} .
\]
Drop the mark for the unperturbed problem. Assign each summand to the cell of its base as $\mathcal M_X$. These terms have the same local quadratic bound by the small trial chords and bounded incidence. We claim
\[
       \sum_X b_X(x)\ge c m^{-5}\|x\|^2+c\,\mathcal M(x).
 \tag{6}
\]

To prove (6), set $r=c_1 m^{-6}$ with $c_1$ small. If all $|x_i|\le r$, the marks vanish and the Taylor bound with Hessian $H$ proves (6). Otherwise take $D$ to be the cells containing a coordinate of length $>r$. For $S_s$ the cells at distance at most $s$ from $D$, take $s\in[R,2R]$, $R=\lceil A m^6\rceil$ as in the sandwich proof. All nonzero marks and the backward neighborhoods needed for their classical lower bound fit in $S_s$. Indeed a marked plaquette must be within a fixed distance of $D$. The local version of Theorem 1 of [the classical comparison](classical.md), applied to the whole selected set on each one level, gives $\mathcal M(x)\le C\sum_{X\in S_s}e_X(x)$. Moreover (5) of the sandwich proof applied in the simple-section chart gives
\[
 \sum_{X\in S_s} b_X(x)
 \ \ge\ c m^{-5}\sum_{i\ {\rm in}\ S_{s-r_0}} |x_i|^2+c\,\mathcal M(x)
                      -C m^4 c_*m^{-50}|S_s|.
 \tag{7}
\]
Here $r_0$ is a sufficiently large fixed collar. In fact the squared angles about $U^\star$ are bounded by twice those about the section plus twice the squared trial displacement, by the sphere triangle inequality. Use $K^2\le C m$ and the $O(m^4)$ coordinates per cell as in (4)–(5) there. The subtracted constants and linear terms cost at most $C c_*m^{-50}$ per term because all $|x_i|\le\pi$.

On the complement of $S_s$ compare with the field zeroed on $S_s$. Its entire energy difference is bounded below by $c m^{-5}$ times its squared norm by the small chart estimate. The comparison of the two sums costs at most $C$ times the squared norm in a fixed-width collar of $\partial S_s$ by the local bound on $b_X$. Include the missing collar of (7) in this cost. Averaging over $s$ bounds it by $C\|x\|^2/R$. Also $|S_s|\le C m^{24}|D|\le C m^{24}r^{-2}\|x\|^2$. Choose $A$ large and $c_*$ sufficiently small. The losses in (7) and from the collar are absorbed, proving (6), including when the neighborhoods fill the torus. This proves global uniqueness up to the gauges already fixed.


## 3. Every partial selection must remain integrable

The next step prevents a failure of a direct expansion in individual local weights. On a scalar ring add
$4(f(x_{i+1})-f(x_i))$ to each local Gaussian energy $x_i^2/2$, with $f(x)=x^2(1-e^{-x^2})$. This changes neither the total energy nor any local Hessian at zero. Selecting just one of the extra terms gives a negative quadratic coefficient $-7/2$ at large amplitude in one variable. Its exponential is not integrable. The finite test over all $2^{16}$ subsets shows the change to a lower coefficient $1/6$ after averaging over 12 translates. In the present problem we do not posit termwise stability.

Set $y=\sqrt B x$ and write $Q(y)=y^{\mathsf T}H y/2=\sum_X Q_X(y)$ using the quadratic Taylor terms of $b_X$. Let
\[
       P_X(y)=B\left(b_X(y/\sqrt B)-\lambda\mathcal M_X(y/\sqrt B)\right)
\]
with $\lambda=0$ or a fixed small positive constant below the mark coefficient of (6). Extend outside the principal charts by radially clipping $x_i$ to length $\pi$ in these functions and adding to the owning cell $(|y_i|-\pi\sqrt B)_+^2$ per coordinate triple. This gives on the entire linear space
\[
   \sum_X P_X\ge c m^{-5}\|y\|^2,\qquad
   Q\ge c m^{-5}\|y\|^2,\qquad
   |P_X|+|Q_X|\le C\sum_{i\ {\rm near}\ X}|y_i|^2 .
 \tag{8}
\]
The extension has no effect inside the Haar integral, and the local majorants have bounded total incidence. The first bound outside follows from $a^2\le 2(\min(a,b)^2+(a-b)_+^2)$ for $a,b\ge0$.

Tile each terminal period by intervals of lengths in $[R,2R)$, absorbing any excess into the last interval. Denote the product blocks by $B_a$. For a translated cube $Q_z$ of $R^4$ cells starting at $z$ put
\[
       w_{aX}=R^{-4}\sum_{z\in B_a}\mathbf1_{X\in Q_z},\qquad
       V_a=\sum_X w_{aX}(P_X-Q_X).
\]
These weights sum to one over $a$, and their enlarged supports have bounded overlap. Each $V_a$ is supported in a fixed radius of $a$ in large blocks, on at most $C m^{28}$ real coordinates. Denote an enlarged support by $L_a$, including the local stencils and the whole owning block. For **arbitrary** $0\le t_a\le1$,
\[
                       Q+\sum_a t_a V_a\ge c' m^{-5}\|y\|^2 .
 \tag{9}
\]
Indeed rewrite the left side as the average over $Q_z$ of the sums of $(1-t_a)Q_X+t_a P_X$ for $X\in Q_z$, where $a$ owns $z$. Compare each sum separately with the **global** expression on $y$ zeroed off $Q_z$. Only the fixed-width collar contributes an error, bounded by $C$ times the squared norm in that collar by (8). The average error is at most $C\|y\|^2/R$, and the average restricted squared norm is $\|y\|^2$. Increase $A$ in $R=\lceil A m^6\rceil$ to prove (9). In particular the most negative possible partial choice is allowed.

For each transition term assign to its cell of origin the logarithm
\[
      \log\frac{g(\kappa_j |M_e(U^\star)|)}
                      {g(\kappa_j |M_e(U)|)} .
\]
Call the sums $p_X$ and let $\bar p_a=\sum_X w_{aX}p_X$. Use the clipped arrays outside the principal chart. Each term is bounded **below** by a fixed negative constant, since the numerator uses a near-unit mean. On the small chart the first two derivatives in $x$ are bounded uniformly. This follows from the cap integral for $g$ in the sandwich note. In particular the second derivative of $\log g$ in its scalar argument is minus the tilted variance of $1-\cos\theta$, of order $(1+t)^{-2}$. Put
\[
 \begin{split}
 J_a(y)&=\prod_{i\ {\rm in}\ B_a}
  \left(\frac{\sin(|y_i|/\sqrt B)}{|y_i|/\sqrt B}\right)^2
                \mathbf1_{|y_i|<\pi\sqrt B},\\
 F_a(y)&=J_a(y)\exp(-V_a(y)-\bar p_a(y))-1 .
 \end{split}
\]
The product in $J_a$ is over quaternion links. With the centered Gaussian of covariance $\mathcal C=H^{-1}$, the last factor in (2) is exactly
\[
             Z_\lambda=\mathbb E_{\mathcal C}\prod_a(1+F_a)
 \tag{10}
\]
at $\lambda=0$. At positive $\lambda$ the ratio $Z_\lambda/Z_0$ is the conditional exponential moment of $B\lambda\mathcal M$. All weights in the integral before expanding (10) are real. The absolute bounds below do not require differentiability at a vanishing mean or at an indicator.

## 4. Moment estimates without an exponential loss in the block dimension

Write
\[
                     u=m^{51}/\sqrt B .
\]
For every finite set $A_1$ of large blocks and $\eta\in[0,c m^{-30}]$, with small absolute $c$,
\[
        \mathbb E_{(1+\eta)\mathcal C}\prod_{a\in A_1}|F_a|
                        \le (C u)^{|A_1|},\qquad
        |\mathbb E_{\mathcal C} F_a|\le C u^2 .
 \tag{11}
\]
Only the Gaussian marginal on $\bigcup L_a$ is needed. It has dimension at most $C m^{28}|A_1|$.

Call $a$ regular if $|y_i|\le h\sqrt B$ throughout $L_a$, with $h=c_2 m^{-34}$ and small $c_2$. All marks there vanish. Bounded incidence, Taylor's theorem and the small-chart bounds on $p_X$ show that on a regular support, with $Y=\|y_{L_a}\|$,
\[
 |V_a|+|\bar p_a|+|1-J_a|
             \le C B^{-1/2}(Y^3+m^{14}Y+Y^2/\sqrt B).
\]
For the exponential use the sharper bound $|V_a|\le C h Y^2$ and $|\bar p_a|\le C B^{-1/2}m^{14}Y$. By Young's inequality the latter is at most $c_2 m^{-34}Y^2+C_{c_2}m^{62}/B$. Also $Y^3+m^{14}Y+Y^2/\sqrt B\le C_{c_2} m^{51}\exp(c_2 m^{-34}Y^2)$. Consequently
\[
                    |F_a|\le C_{c_2} u\exp(C c_2 m^{-34}Y^2)
 \tag{12}
\]
there. The odd leading term in $F_a$ is minus the cubic Taylor term of $V_a$ and the linear Taylor term of $\bar p_a$, including their common $B^{-1/2}$ scaling. Subtracting it leaves an absolute bound $C_{c_2}u^2\exp(C c_2 m^{-34}Y^2)$. Indeed the Taylor errors before exponentiation are bounded by $C B^{-1}(Y^4+Y^2)$, the sine error by $C Y^2/B$, and the square of the first-order bound is handled as in (12). The regular region is symmetric. Thus the odd piece integrates to zero.

Partition the product integral by the subset $D$ of irregular supports. The exponentials from (12) over the others multiply to at most
$\exp(C' c_2 m^{-34}\|y_{\cup L_a}\|^2)$ by bounded overlap. Multiplying the Gaussian density by this exponential can be bounded by $e^{C|A_1|}$ times the Gaussian with covariance inflated from $\mathcal C$ by $1+C''(c_2 m^{-29}+\eta)$. Indeed the covariance norm is $O(m^5)$, and the determinant cost in dimension $O(m^{28}|A_1|)$ is at most that factor. The inflation can be made an arbitrarily small fixed constant times $m^{-29}$. After this step forget the regular restrictions and compress the Gaussian further to the union $L_D$ of the irregular supports.

On $D$ the crude product bound is
\[
        \prod_{a\in D}|F_a|\le
               \exp(C m^{28}|D|-\sum_{a\in D}\min(V_a,0)).
\]
To use (9), minimize $Q$ over extensions of the coordinates on $L_D$. This is the quadratic form $Q_D$ of the inverse **compressed covariance**, by completing the square. All the displayed $V_a$ are unchanged by extension. Thus
\[
             Q_D+\sum_{a\in D}\min(V_a,0)
                        \ge c' m^{-5}\|y_{L_D}\|^2 .
\]
The small covariance inflation costs at most a small fraction of this lower bound since $\|Q_D\|$ as a form is bounded. Every irregular support has a coordinate above $h\sqrt B$, and any one coordinate is counted a bounded number of times. Retaining half the resulting exponential penalty and integrating the remaining Gaussian of precision $c''m^{-5}$ gives the bound
\[
             \exp\big(C m^{28}\log(2m)|D|-c''' B m^{-73}|D|\big).
 \tag{13}
\]
The product of the normalization factors is covered here because the original covariance is bounded below by a positive constant. Under (1), (13) is at most $(C u^2)^{|D|}$, even with any prescribed fixed additional polynomial in $B,m$ per irregular support after increasing $B_0$. Summing over $D$ and using oddness for the singleton proves (11). In particular we never pay a normalization proportional to a constant to the power $m^{28}$ on each regular support.


## 5. From moments to a connected expansion

Expand the finite product in (10). For a selected set $S$ of indices make components $S_1,\ldots,S_p$ by joining indices within distance $D_0$ in large blocks, where $D_0$ is a sufficiently large **fixed** constant. The sets $L_{S_i}=\bigcup_{a\in S_i}L_a$ are then mutually disjoint. In the compressed covariance on their union multiply both cross blocks between $L_{S_i},L_{S_j}$ by a single complex variable $z_{ij}$. Keep the diagonal blocks fixed. Let $d_{ij}$ be the minimum large-block distance between $S_i$ and $S_j$, and take
\[
                          |z_{ij}|\le e^{b d_{ij}}
 \tag{14}
\]
with a small constant $b>0$. The resulting complex symmetric covariance differs from the original compressed covariance in operator norm by at most $c_3 m^{-32}$ for an arbitrarily small $c_3$ by choosing $D_0$ large. In fact (5) gives entrywise decay at least $\exp(-c m(d_{ij}-C))$ across the separated supports. In each row sum over individual coordinates, using that the number in a large block is $O(m^{28})$, the polynomial shell count and disjointness. The factor $e^{b d_{ij}}$ can be paid with part of the decay. This estimate is independent of the sizes of the components.

The Gaussian density is analytic on a neighborhood of this polydisc with the square root chosen from the positive covariance. To check both branch and domination, conjugate the covariance by the real inverse square root of the original compression. The result is $I+\Delta$ with $\|\Delta\|\le C c_3 m^{-32}$, so the power series of the matrix logarithm fixes the branch. On real vectors the real part of the inverse quadratic form dominates the original one divided by $1+C'c_3 m^{-32}$. The absolute determinant and inflation cost is at most $e^{C|S|}$ by the dimension estimate. Thus the analytic Gaussian integral of $\prod_{a\in S} F_a$ is bounded by $(C u)^{|S|}$ on (14), using (11). The domination proves analyticity by integration. In particular fractional powers of a complex Bessel normalizer are absent.

Expand at $z=0$ and evaluate at all ones. For a pattern of nonnegative degrees $k_{ij}$ its coefficient has absolute value at most
\[
                     (C u)^{|S|}\prod_{i<j}e^{-b d_{ij} k_{ij}}.
\]
It factors over the connected components of the graph of nonzero degrees, since setting all other $z$ to zero makes those Gaussian blocks independent. The short edges of range $D_0$ defining each $S_i$ are already connected. Define $w_S$ to be the sum of the coefficients connecting all the $S_i$, including the constant term when $p=1$. It follows that (10) is exactly the sum of products of $w_A$ over pairwise separated supports, i.e. the **incompatibility rule is distance at most $D_0$**. Equivalently enlarge each support by its closed neighborhood of radius $D_0/2$, taking $D_0$ even, to use ordinary overlap as the incompatibility rule. The bounds on original and enlarged supports are equivalent up to fixed constants for the anchored sums and adjusted exponential weights.

For clarity, summing all positive degrees on a used edge costs at most $2 e^{-b d_{ij}}$. Bound the sum over connected graphs by marking a spanning tree and summing over all extra edges. The latter costs at most
\[
   \prod_{i<j}(1+2e^{-b d_{ij}})\le e^{C |S|},
\]
since $e^{-b d_{ij}}\le\sum_{x\in S_i,y\in S_j}e^{-b\,d(x,y)}$. Realize each tree edge by a minimizing pair, and inside every $S_i$ take a definite spanning tree of its short edges. After changing constants,
\[
 |w_S|\le (C u)^{|S|}\sum_{\mathcal T\text{ tree on } S}
                   \prod_{xy\in\mathcal T}e^{-b' d(x,y)}
                     \quad (|S|\ge2),\qquad
                |w_{\{a\}}|\le C u^2.
 \tag{15}
\]
Indeed the short components are determined by $S$, so the component tree is recovered by contraction. The singleton bound is (11).

Here and in (3) a change from original to enlarged supports costs at most a constant factor in cardinality and tree length plus a constant times cardinality. For sets of size $k\ge2$ through a prescribed vertex, sum the labeled trees in (15) using the counting factor $1/(k-1)!$. Root at the prescribed vertex. Each nonroot label costs at most $\sum_{x}e^{-b'd(x,0)/2}\le C$ on summing its displacement from its parent. There are $k^{k-2}$ labeled trees. The spare half of the exponent controls $\tau(S)$. This proves (3), with any fixed additional exponential weight in cardinality by enlarging $B_0$.

## 6. Taking the logarithm and inserting marks

We recall the convergence argument to specify the norm of the resulting expansion. On lists of polymers use the connected incompatibility graph coefficient
\[
   \frac1{k!}\sum_{\substack{\Gamma\ {\rm connected}\\
                     \Gamma\subseteq\text{incompatibility graph}}}
                              (-1)^{|E(\Gamma)|}.
\]
Repetitions are incompatible. This is the logarithm coefficient by expanding the products of the pairwise hard-core factors and grouping by components. Its absolute numerator is bounded by the number of spanning trees. Order all edges distinctly and group connected subgraphs by the increasing-order greedy spanning tree. For a fixed tree the allowed additions are exactly those edges later than every edge on their tree path, independently. Their signed sum vanishes unless there are no such additions.

With a sufficiently small additional exponential weight in tree length, (3) bounds the sum of the weighted absolute activities times $e^{|A|}$ over polymers incompatible with $S$ by $C u^2 |S|\le |S|$. Indeed sum over the bounded neighborhood of each vertex of $S$. Rooting a tree at $S$, its children branches exponentiate with the reciprocal factorial of the number of children. Induction on tree height bounds the absolute rooted sum by the weighted activity at $S$ times $e^{|S|}$. This is the usual tree proof of the Kotecký–Preiss bound. It also bounds the sum through any prescribed site by $C u^2$, including all rooted choices. Tree length for the union of supports is at most the sum of their tree lengths plus $D_0(k-1)$, covered by the spare cardinality weight. The argument holds with every activity multiplied by a common scalar of modulus at most $1+\eta$ for fixed small $\eta>0$, identifying the convergent series with the logarithm at one by its power series at zero. The real logarithm is obtained since the original integral is positive and the series real.

This proves (2)–(3). In particular $|\mathcal R|\le C (\#\text{large blocks})\,u^2$. For the conditional probability result compare the two logarithms in (10). A changed factor must have some $w_{aX}>0$ at a marked cell. The number of such indices is at most $C|\mathcal P|$. All activities not touching any of them are identical, because $U^\star,H$ and the grouping are unchanged. The anchored absolute bound gives
\[
          |\log Z_\lambda-\log Z_0|\le C u^2 |\mathcal P|.
\]
Apply exponential Markov to $B\lambda\mathcal M$ to prove (4), including the stated multiple-level loss. Bounded local fillings show that $|M_e|<1/2$ forces at least one input chord above a fixed constant in a bounded neighborhood. Thus (4) also gives exponential suppression of prescribed sets of these bad means at one level, by a union bound over witnesses and bounded overlap, decreasing $c_1$ in Section 2 and the mark cutoff by a fixed constant if needed. These are conditional probabilities in the ordinary positive law.


## 7. Dependence of the correction on distant terminal links

We give details for the unmarked expansion. Use the same tiling, periods and weights. Suppose two allowed data $V,V'$ agree on all links based within $s$ large-block steps of the selected set $S$, for $s$ above a fixed constant. The difference of the activities in (15) has the same bound times $C e^{-\sigma s}$, with possibly a larger constant inside $(C u)^{|S|}$ and a smaller $b'>0$. For the singleton it is bounded by $C u^2 e^{-\sigma s}$. Thus the connected log contributions obey the corresponding anchored estimates. We detail why neither the full field volume nor the growing integration dimension gives a prefactor in this statement.

First compare the two stationary equations in simple-section coordinates. The two small solutions lie in the same coordinate ball. Subtract using the Hessian averaged between them for the first background. It has the same range and gap as in (5). The inhomogeneous term is supported where the background data can differ, with uniformly bounded entries. Summing (5) shows that in the inner half of the agreement region the coordinate changes are bounded by $C m^{29}\exp(-c m s)$ for $s$ large enough. Here a large-block step has length at least $R$ except for fixed end effects. The same bound up to polynomial powers of $m$ applies to changes of local derivatives of the classical energy about the saddle through any fixed order in the small chart. It applies to the covariance entries on $\bigcup_{a\in S} L_a$ with an extra factor $\exp(-c\,\operatorname{dist}(i,j)/m^5)$ for their separation in terminal units. For the latter use the inverse difference identity and (5). For an intermediate entry outside the inner half, the two inverse kernels pay the distance out of the agreement region. Inside, the local derivative change pays it. Reserve a fixed fraction of both exponential rates for the $i,j$ separation and the sums over intermediate entries.

Consequently all these differences on the selected neighborhoods, including the **operator norm** difference of the complex covariances in (14), are at most
\[
                      \zeta=C_P m^{-P}e^{-\sigma s}
 \tag{16}
\]
for any prescribed fixed $P$, decreasing $\sigma>0$ and changing $C_P$. For (14) use the spare separation decay and the row sum argument there. Increase the constant lower threshold on $s$ after fixing $P$, so all changes are also as small as needed for the quadratic margins. Take for example $P=200$ below.

Interpolate linearly between the two complex covariance matrices on (14) and linearly between the local exponent functions $V_a+\bar p_a$ of the two real problems. This need not interpolate the terminal fields themselves. On regular supports the change of the exponent satisfies the small bound of Section 4 multiplied by $C\zeta$. Indeed the classical Taylor remainder starts at order three, and the log cap ratio vanishes at zero. Differentiate their Taylor formulas in the local saddle coordinates on the common stencil. The derivatives of $\log g(t)$ through order three are $O((1+t)^{-k})$ in order $k\ge1$ by the tilted moment bounds, so their compositions near a unit mean have uniform derivatives through these orders. On regular supports the derivative of a factor in the interpolation therefore satisfies (12) times $C\zeta$. After subtracting its odd leading term the derivative satisfies the corresponding second-order estimate times $C\zeta$.

On arbitrary supports the exponent difference is bounded by
$C\zeta(B m^{28}+\|y_{L_a}\|^2)$. This follows from bounded path lengths, the Lipschitz norm of the mean length, the global scalar derivative bound for $\log g$, and the quadratic term outside the clipped chart. The interpolation retains the irregular-support bound (13). In detail, the minimum with zero of the interpolated classical remainder is at least the interpolation of the two minima. Apply (9) after Gaussian compression at each endpoint. The two inverse marginal covariances differ in norm by $C\zeta$ by their lower bounds and (16). This is absorbed by the $c' m^{-5}$ margin in the irregular estimate. A derivative falling on an irregular factor costs at most the displayed polynomial times its exponential majorant and is absorbed by (13), retaining a factor $\zeta$. A derivative of the complex Gaussian density contributes at most
\[
               C\zeta(m^{28}|S|+\|y_{\cup L_a}\|^2)
\]
times its absolute density by the determinant and inverse formulas. The squared norm is bounded by $C m^{34}\exp(c_2 m^{-34}\|y_{\cup L_a}\|^2)$ with an adjusted constant, covered by the same inflation as in (11). The derivative of a centered Gaussian density is even, so the singleton odd cancellation continues to hold. All derivative estimates are integrable, justifying the interpolation. Polynomial losses in $m$ in these estimates are covered by (16), and factors polynomial in $|S|$ by $C^{|S|}$. Cauchy's bound on the differences and the identical graph summation now prove the claim.

In the logarithm, telescope any product of activities by marking one differing factor. The number of choices costs a cardinality weight available in Section 6. Changes outside distance $s$ from the union of a log cluster thus have the same exponential suppression. This also gives a representation by local functions on the allowed domain. For each real cluster contribution take its supremum over allowed completions of the data in successively larger integer halos about the cluster support, telescoping the differences until the full torus is seen. These functions depend only on the data in the indicated halos. The completion sets are nonempty for allowed restrictions and compact, and the unmarked contributions are continuous, so these suprema are measurable. Gauge invariance is preserved by extension of gauges and orthogonal change of the free coordinates. A halo increases the diameter by at most twice its radius, and the number of possible translated anchors covering a specified site grows only polynomially in the radius for each original anchor. Thus the sum of the absolute local functions through any site, weighted by an exponential of their **diameters** in large blocks, is still $O(u^2)$ at a reduced rate. We do not charge the whole volume of an added halo in that exponential.

## 8. Limitations and finite tests

The local dependence proved in Section 7 is for the connected *remainder* of (2). It says nothing about separate uniform decay of a bare multilevel classical minimum with running coefficients at much greater depths. The [axial pole calculation](classical.md) explains that difficulty. The terminal lattice rate just proved is of order $m^{-6}$ from the choice of blocks. For each $K$ we used a single Gaussian with a polynomially deteriorating spectral lower bound in the recursive tree coordinates. A scale-by-scale replacement of that bound and control of the marginal relevant couplings are still missing. The proof gives no two-loop running in the physical range.

`polymer_checks.py` computes the centered derivative directly on the 16-site Bloch cell with all connector terms, checks the 15 gauge directions and the reduced 49-link Hessian at the corners and 20 other momenta, and compares the result against the full nonlinear quaternion stencil. It also checks the unstable partial selection example, the distinction between compression and restriction of precision, a complex Gaussian interpolation, a first Laplace correction and the Bessel cusp. `polymer_graph_checks.py` checks all partial weights of unequal test tilings, the finite correlated Gaussian graph factorization by two independent sums over six sites, and the exponent balances. The proofs use no numerical eigenvalue lower bound.

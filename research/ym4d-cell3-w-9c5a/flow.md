# An all-pin action bound without a growing minimum side in the UV window

30 December 2026, w-9c5a. Proof for review. This joins the long-period [action estimate](residual.md) to a short-period estimate from the [torus coordinates](torus_chart.md) and [real Wilson integration](torus_law.md). We use the actual spherical transitions of the centered 81-shift kernel, with independent shortest connectors. The lattice is ordinary periodic homogeneous four-dimensional SU(2).

## 1. Statement

Let $B=\beta$ be the bare inverse coupling, $m=2^K$, $k=1+K$, $K\ge1$, $R\ge8$ an integer terminal side, $N=R^4$, $n=m R$ and $V=n^4$. Use probability Haar and $S(U)=\sum_p(1-\operatorname{Re} U_p)$. Let $p_K(Y)$ be the **normalized** terminal link density on the cubic torus of side $R$, starting from the Wilson probability and applying the normalized kernels at precisions $\kappa_j$ for $0\le j<K$.

**Theorem.** Suppose
\[
       c_0 B\le\kappa_j\le C_0 B,\qquad
                              B\ge C m^4 k^p
 \tag{1}
\]
with fixed positive endpoints and sufficiently large $C,p$. There exists a field-independent $p_*>0$ such that for every $Y$,
\[
       c B S(Y)-C N
             \ \le\ -\log(p_K(Y)/p_*)\ \le\ C B S(Y)+C N .
 \tag{2}
\]
The constants are independent of $R$ and $K$. For $8\le R\le C_1 k^{p_1}$ with any fixed $C_1,p_1$, increasing the constants in (1) as needed, one may take
\[
                        p_*=\frac{B^{(9N-3)/2}}{1+\log B}.
 \tag{3}
\]
In particular $p_*$ in (2) could always be replaced by $p_K(1)$ with adjusted constants. Moreover
\[
                           \log\mathbb E e^{c' B S(U^K)}\le C'N
 \tag{4}
\]
with no relation between $R$ and $\log B$. For the mixed-depth Peierls bound with the optimal overlap loss, see Section 7. The time-zero variance and gradient estimates of [the pinning argument](pinning.md) hold here at a sufficiently large **fixed** minimum terminal side, with the same local smallness conditions on pins and the same possible increase in $C,p$ in (1).

The short-period result treats a region not reached by taking the infinite-volume determinant as a uniform approximation to each local trace. Even the factor $1+\log B$ in (3) matters at fixed side. This theorem still requires $m$ at most of order $B^{1/4}$ up to logarithms and comparable precision ratios. It is not a physical-stride estimate.

## 2. Short-period reductions

Choose $C_1,p_1$ covering the lower side requirement in (1) of [the long-period proof](residual.md). That result gives (2) for the larger sides after dividing both the integrated density and its reference by the bare partition function. Work henceforth with $R\le C_1 k^{p_1}$. Write $P_l$ for changing fixed polynomials in $1+\log n$ and put $\rho=n/B^{1/4}$. We may impose (1) of [the hard-mode reduction](torus_law.md) with arbitrarily large fixed logarithmic power by choosing (1) above. Indeed $n$ differs from $m$ by at most a polynomial in $k$, and $B/(1+\log B)^a$ increases for $B$ sufficiently large at any fixed $a$. We will absorb fixed polynomial losses in small positive powers of $\rho^{-1}$.

We use the chart and real hard-mode estimates also with this polylogarithmic choice of the residual side $R$. Here is the uniformity check. The Fourier, determinant, Jacobian and Gaussian estimates there on a grid of side $n$ use only its side, with absolute constants or fixed $P_l$ bounds. The fixed base $R$ enters the **coverage** proof in Section 3 of the chart through the last axial tree and the lift. On a cut $R$-cube the axial tree paths have length at most $4R$, and ordering a word around one non-tree edge or one pair of periods costs $O(R^2)$ interchanges. Hence the link and commutator errors there are at most $C R^2 e$ for $e=\sqrt S$, with possibly a further factor $C R$ for the fourth norm of the whole array. Approximating the almost commuting tuple costs at most a polynomial in $R$ times $\sqrt e$ by the largest-axis projection in that proof. In the recurrence (14) there, a starting bound $P_l\sqrt e$ stays below twice that bound enlarged by a fixed factor for $e$ sufficiently small by an inverse polynomial. All smallness conditions are thus still inverse polynomials. This verifies the use here. In particular the hard ellipticity, row covariance and (7) determinant bounds of the chart have **absolute** constants.

Inside a chart use its fixed seam signs and constant background $A_j(a)$ on each grid of side $R_j=n/2^j$, with links $\exp(a_\mu/R_j)$ times those center seams. Put
\[
                  Q=\left(2\sum_{\mu<\nu}|a_\mu\times a_\nu|^2\right)^{1/2}.
\]
For $|a_\mu|\le\pi/2+1/12$, $P(y(a))\asymp Q^2$ where $P(y)$ is the exact harmonic action on the bare grid. We use the bare chart (1) of [the chart proof](torus_chart.md) with hard variable $z=z_0$. Write $\mu_a$ for its centered Gaussian with precision $B H_a$ on the hard slice. At $Q,\|\nabla z\|_2$ below sufficiently small inverse polynomials the Wilson probability in this chart after integrating the rooted gauge is
\[
       \frac{B^3}{1+\log B}\,
       e^{-B P(y(a))}\,D_n(a)\, da\ \cdot\
                L_a(z)\,d\mu_a(z)
 \tag{5}
\]
where
\[
  |\log D_n(a)|\le C+C n^2 Q,\qquad
  L_a(z)=\frac{J(a,z)}{J(a,0)}\,e^{-B\mathcal R_a(z)} .
\]
Here $\mathcal R_a$ is the nonlinear hard remainder. The exact constant in $D_n$ uses the true partition function. The bound follows from (6)–(7) of the chart, (15)–(16) and (3) of the hard-mode reduction, or [the finite correction](marginal.md). This is a coordinate expression for an injective chart. No partition weight is needed for using one chart for a lower bound or all sixteen for an upper bound.

For $\|\nabla z\|_2\le s$ with any sufficiently small inverse polynomial cutoff $s$, the density factor $L_a$ has bounded moments of any fixed prescribed order under $\mu_a$, by (8) and (10)–(12) of the hard-mode reduction. More precisely, choose $s\le 1/P_l$ for the Hessian absorption and $s\ge\rho$ for the Gaussian tail estimates there. The same proof applies to this larger ball, since its complement has probability at most $\exp(-c B s^2)$ and the nonlinear Hessian bound is $P_l s$. We will also use the bounds with cutoffs that are fixed multiples of $\rho$.


## 3. A common Gaussian comparison for the preceding draws

Use the normalized transitions up to the last input, then keep the last conditional likelihood as a function of the pin $Y$. Gauge average that likelihood over **all** terminal site gauges $g$, represented by probability Haar. This is exact by equivariance and invariance of the original distribution, since every terminal gauge extends to finer grids. The gauge average also makes every frame choice made while propagating forward immaterial. In particular we can remove the rooted bare gauge in (5), and the frame changes below may depend on the input to each transition.

At level $j$ write the links as $\exp z_j\, A_j(a)$ in left coordinates. For the mean direction at the next level rotate the output by a site gauge to remove the linear connector term. Specifically let $p_X$ be the expected left velocity of the initial connector based at $2X$, differentiated at $A_j$ along $z_j$. Rotate by $\exp(-p_X)$. After that rotation the straight linear map $T_j=T_j(a)$ averages the two middle increments transported by their path prefixes at $A_j$. It is a convolution in the sampled variables followed by restriction to even sites, with orthogonal transports, since the center seams are invisible to the adjoint action. Choose left log innovations $\eta_{j+1}$ from the rotated mean to the new links, omitting the final innovation by setting $\eta_K=0$. At level $K$ this gives just the rotated unit means, denoted by $U_*=\exp z_K\, A_K(a)$, and the lengths $r_e$ of the actual final means.

For all small data the recurrence is
\[
          z_{j+1}=T_j z_j+\eta_{j+1}+b_j ,
\quad
   \|b_j\|_2\le C\left(
        \|z_j\|_4^2+\|\eta_{j+1}\|_4^2+
        \frac{|a|Q}{R_j}+\frac{Q}{R_j}\|z_j\|_4\right) .
 \tag{6}
\]
We justify the centered cancellation in the third term. At the constant links, trivializing center signs locally, compare each path with its straight double and close by that double in reverse. Every such loop is a product of a bounded number of transported commutators. A signed commutator of directions $\mu,\nu$ equals 1 plus its signed quadratic term $2a_\mu\times a_\nu/R_j^2$ up to $C |a|Q/R_j^3$. This follows by expanding the sine factors in the quaternion commutator, and conjugation by a fixed-length path changes the quadratic term by at most the same order. The expected signed areas in every plane are zero. Indeed the two independently ordered connectors have identical expected internal areas that cancel on reversal and translation. The ribbon from the displacement and the straight double has mean signed area zero since the displacement has mean zero. Equivalently the quadratic area is the antisymmetric sum over ordered pairs of path increments. Thus the mean direction error is at most $C |a|Q/R_j^3$ per link, giving the displayed second norm. Without using cancellation the per-link bound would be $C Q/R_j^2$.

For the derivative at the constant background, replacing each path product at the endpoint by its straight double and the mean length by 1 costs $O(Q/R_j^2)$ in each stencil coefficient, by the closed path estimate before averaging. The start and end connector terms then give exactly the output gradient of $p$. The chosen gauge cancels it. The remaining derivative is $T_j$. The logarithm, the normalization, the gauge exponentials and multiplication by the left innovation have uniformly bounded second derivatives on a fixed small neighborhood. Local Taylor estimates give the first two terms of (6) by bounded overlap. The linear error has norm at most $C Q\|z_j\|_2/R_j^2\le C Q\|z_j\|_4/R_j$. This proves (6). The proof gives also the corresponding sup estimate, with the constant term $C|a|Q/R_j^3$ and linear error $C Q\|z_j\|_\infty/R_j^2$. The mean lengths satisfy
\[
     0\le1-r_{j,e}\le C\left(Q^2/R_j^4+
                         \sum_{f\text{ in stencil}}|z_{j,f}|^2\right)
 \tag{7}
\]
at each step, by the variance of the individual unit paths.

The straight maps, with entry norms majorized by the corresponding scalar maps, satisfy
\[
 \|T_j\|_{4\to4}\le1,\qquad \|T_j\|_{2\to2}\le\tfrac12,\qquad
                  \|\nabla T_j z\|_2\le\|\nabla z\|_2 .
 \tag{8}
\]
The ordinary gradient acts on all link components here. The first two follow by row sum 2, column sum $1/8$ by the shift parities and interpolation with the sup bound 2. For the last one, a coarse difference of a sampled translate is the sum of two consecutive fine differences with the **same** transport coefficient. The positive majorant on each component then has row sum 4 and column sum $1/4$. This proof uses translation invariance of the constant adjoint stencils even when the constants do not commute.

Let $Z_j$ be the linear evolution with $Z_0=z$, the same $T_j,\eta_{j+1}$ and zero $b_j$. Put
\[
                 D=\|z\|_4+\sum_{i=1}^{K-1}\|\eta_i\|_4 .
\]
When $D+Q$ is sufficiently small by an inverse polynomial, (6) and (8) give
\[
    \sup_j\|z_j\|_4\le C(D+Q),\qquad
     \|z_K-Z_K\|_2\le C\left(D^2+Q^2+|a|Q/R\right).
 \tag{9}
\]
For the first estimate sum the geometric $1/R_j$ terms and bootstrap the quadratic terms with $K(D+Q)$ small. For the second use the $2^{-(K-1-j)}$ damping on each error. The unit means and all logs used in this argument stay in the indicated neighborhoods.

In the comparison measure take $\eta_i$ independent Gaussian link triples of precision $\kappa_{i-1}$, independent also of $z\sim\mu_a$. The following bounds are uniform:
\[
 \begin{split}
    &\mathbb E |(Z_K)_e|^2\le C/B,\qquad
       \big\|\operatorname{Cov}(\nabla Z_K,Z_K/R)\big\|_{\rm op}\le C/B ,\\
    &\mathbb E\exp\!\left[c B
       \left(\|\nabla Z_K\|_2^2+R^{-2}\|Z_K\|_2^2\right)\right]\le e^{C N}.
 \end{split}
 \tag{10}
\]
Here the covariance is of the concatenated vector. For the bare part of the operator bound use (8), the ellipticity in (5) and $\|z\|_2/n\le C\|\nabla z\|_2$ on the mean-free slice. For the innovations use the second norm damping and the bounded difference operator, summing the squared dampings. The exponential moment follows by the Gaussian determinant in dimension $O(N)$. For the sharper bound at one link, a row pulled back $K$ steps has first norm at most $C m$ and second norm at most $C/m$. On bare momenta $0<|p'|\le1/m$ use the first bound and
$V^{-1}\sum |p'|^{-2}\le C/m^2$ on this ball. For larger momenta the factor $C/s(p')$ from the hard inverse is at most $C m^2$ and one uses the second row bound. The zero momentum is absent. The same argument to any intermediate level with its corresponding stride gives variance at most $C/B$ there as well.


For the true earlier draws on these small balls let $L_{\rm dr}$ denote the density relative to those independent Gaussian innovations. The frame changes were made **before** sampling each innovation, so the indicated density is the product of the individual ratios. Let $g(t)=e^t/(2I_1(t)/t)$ for $t>0$ and $g(0)=1$. At precision $\kappa$, length $r$ and angular displacement $\eta$ the density relative to Lebesgue measure is
\[
             v_G^{-1}g(\kappa r)
                e^{-\kappa r(1-\cos|\eta|)}
                              \operatorname{sinc}^2(|\eta|),\qquad v_G=2\pi^2 .
\]
For $r\ge1/2$ and small $\eta$, the log ratio to a Gaussian of precision $\kappa$ differs from
$\tfrac32\log r+\tfrac\kappa2(1-r)|\eta|^2$
by at most $C(B^{-1}+|\eta|^2+B|\eta|^4)$ using the radial large-argument estimate. In particular
\[
             |\log L_{\rm dr}|\le C V/B+
                             P_l B (D^4+Q^4).
 \tag{11}
\]
For this bound apply (7), (9) and Cauchy–Schwarz across the links. The terms quadratic without $B$ can be bounded using $t^2\le B^{-1}+B t^4$. The logs of the radial factors use $1-r\le C\sum |z_{j,f}|^2+C Q^2/R_j^4$ with the same inequality.

Under the independent Gaussian measure $D$ has mean at most $C n/\sqrt B$, by summing geometric fourth moments at the different sides using the diagonal covariance bounds. Its Lipschitz constant in standard Gaussian coordinates is at most $P_l/\sqrt B$, by the Sobolev estimate of the chart for $z$ and summation over the independent innovations. Therefore for any fixed required polynomial $P_l$ and fixed exponent multiplier,
\[
     \mathbb E\left[\mathbf1_{D\le s}
                       \exp(P_l B D^4)\right]\le C
 \tag{12}
\]
with $s$ sufficiently small by an inverse polynomial and $\rho$ as in (1). Above twice the mean the exponent is absorbed by half the Gaussian tail exponent $B D^2/P'_l$. At twice the mean it is $O(P_l n^4/B)$. This proves (12) by integrating the tail. We will use finitely many fixed enlargements of the polynomials in (11)–(12). The contribution $P_l B Q^4$ can be made arbitrarily small compared to $B Q^2$ on the same type of small set.

## 4. Upper bound on the density

Let $\mathcal E$ be the nonnegative classical cost, including the last transition to $Y$, in (1) of the long-period proof's notation,
\[
              \mathcal E=S(U^0)+\sum_{j=0}^{K-1}
                                          (\kappa_j/B)D_j(U^j,U^{j+1}).
\]
Here $D_j$ is the sum of the mean length minus the scalar product with the output. In the gauge-averaged formula the final cost uses $g U_*$ as the predicted directions. By covariance one can pull $g$ back to the full history when using the classical comparisons. In particular $\mathcal E\ge c S(Y)$ by [the classical bound](classical.md). For histories with $\mathcal E>\rho^3$ use half the classical exponential for this inequality and half for the threshold. All Bessel amplitudes together and the inverse Wilson partition function cost at most $e^{C V\log B}$ by the radial bound and a direct small ball at the identity. Since $B\rho^3=V/\rho$, this part of the density is at most $p_* e^{-cB S(Y)}$.

For the other histories every grid has $S(U^j)\le C\rho^3$ by the same classical bound, hence every mean length is at least $1-C\rho^3$. Also $\sum_i\|\eta_i\|_2^2\le C\rho^3$ by the exact transition costs. The bare coverage theorem places them in the charts of (5) with $Q+\|\nabla z\|_2\le C \rho^{3/2}$ and $D\le P_l\rho^{3/2}$, so all the preceding estimates apply. For the last likelihood use
\[
     \mathcal K(Y\mid g M)\le C^N B^{6N}
                     \exp(-cB\|Y-g U_*\|_2^2),
 \tag{13}
\]
where distances of group links are Euclidean chord distances.

Two deterministic consequences control the terminal action and the harmonic coordinates, respectively. Set $d_Y=\|Y-g U_*\|_2$ and $A=A_K(a)$. Then
\[
 S(Y)\le C\left(d_Y^2+Q^2+\|\nabla Z_K\|_2^2+
                                  R^{-2}\|Z_K\|_2^2+D^4\right).
 \tag{14}
\]
Indeed compare the face products with those of $\exp Z_K A$. The second norm of the difference of chords is at most $C(d_Y+\|z_K-Z_K\|_2)$ by bounded incidence and (9). Expanding the latter field about $A$ gives face chord second norm bounded by $C(Q+\|\nabla Z_K\|_2+R^{-1}\|Z_K\|_2+\|Z_K\|_4^2)$, since the constant adjoint transports are $O(1/R)$ from identity. The linear recursion gives $\|Z_K\|_4\le D$. This proves (14).

Write $\Omega_i(Y)$ for the four coordinate cycles from the root. With $g_0$ the value of the **terminal** gauge at the root put
\[
        J_Y(a,g_0)=\sum_i
                 |\epsilon_i\exp(a_i)-g_0^{-1}\Omega_i(Y)g_0|^2 .
\]
By telescoping the four cycles of length $R$, comparing with $g A$ and using (9), we obtain
\[
       J_Y(a,g_0)/R^3\le C\left(
                    d_Y^2+R^{-2}\|Z_K\|_2^2+Q^2+D^4\right).
 \tag{15}
\]
Thus in (13) and (5) we can extract
$\exp[-c' B(S(Y)+J_Y/R^3)]$
keeping a fixed fraction of the negative exponent of $d_Y^2$, paying a sufficiently small positive coefficient times $B Q^2$, and paying the exponentials of (10) and (12) with as small a coefficient as needed. The bound on $D_n$ in (5) costs at most another arbitrarily small coefficient times $B Q^2$ plus $C V/B$ by Young's inequality. Together with (11) these charges to $Q^2$ are absorbed by $B P(y(a))$.


Integrate $g$ with $g_0$ held fixed. For the remaining negative multiple of $B d_Y^2$ retain just a spanning tree, integrating the leaves inward. By Haar translation each integral is at most $C B^{-3/2}$ independently of $U_*$ and $Y$. For each $a$ the remaining Gaussian expectations are bounded by $e^{CN}$ by Hölder, (5), (10)–(12), with the small coefficient in (14)–(15) chosen accordingly. Finally
\[
            \int_{|a_\mu|\le\pi/2+1/12}
                     e^{-c' B J_Y(a,g_0)/R^3}\,da
                                      \le C(R^3/B)^6 .
\]
The exponential of each angle is a uniformly bi-Lipschitz parametrization here with volume Jacobian bounded below. Integrating the four three-dimensional chord Gaussians gives this inequality for every $g_0$. The factor $R^{18}$ costs at most $e^{CN}$. Including the sixteen charts, the powers of $B$ in the upper bound are
\[
      B^{6N} B^{-3(N-1)/2} B^3 B^{-6}= B^{(9N-3)/2}.
 \tag{16}
\]
This proves $p_K(Y)\le p_* \exp(CN-cB S(Y))$.

## 5. Lower bound on the density

Write $e=\sqrt{S(Y)}$. There is a trial history ending at $Y$ with $\mathcal E\le C e^2$ by the upper half of the classical comparison. If $e^2\ge\rho^3$, integrate around that history on balls of radius $1/B$ per link. The variation of the entire cost is bounded by $C V/B$ by local Lipschitz continuity, including at a vanishing mean. The Bessel amplitudes are at least one and the bare partition function at most one. The volume and (3) cost at most $C V\log B$ on the log scale, absorbed into $C B e^2$. This gives the required lower bound there.

Take $e^2<\rho^3$. Apply the bare chart to the trial history, and represent its successive transitions in the frames used for (6), carrying all frame changes to the later links. The original bare gauge can also be removed throughout. Denote the resulting parameters by $a_*,z_*,\eta_{i,*}$, with terminal relation to the target accounted for by some site gauge $g_*$. Then
\[
 Q_*+\|\nabla z_*\|_2+
       \left(\sum_{i<K}\|\eta_{i,*}\|_2^2\right)^{1/2}
         +\|Y-g_* U_{*,{\rm trial}}\|_2\le C e,\qquad
                  |a_{*,\mu}|\le\pi/2+P_l\sqrt e .
 \tag{17}
\]
Here $U_{*,{\rm trial}}$ denotes the trial last predicted direction, not its draw. These facts follow just as for the small histories in Section 4. For any specified terminal root value $g_0$, we may arrange $(g_*)_0=g_0$ by global conjugation of the chart variables and the innovations, with the inverse rotation on the right of $g_*$. This preserves all the bounds and the seam choice. In the gauge integral first fix $g_0$ and use this choice. The chart is integrated without any center partition weight, as is permitted for a lower bound on an injective domain.

Allow $|a-a_*|\le c/(R\sqrt B)$ at any fixed such root. This lies in the chart for large parameters. Then $Q\le C(e+1/(R\sqrt B))$, and the factors in (5) depending on $a$ apart from $B^3/(1+\log B)$ contribute at least $\exp(-C-C B e^2)$, by the same determinant bound. The angle volume is at least $c'R^{-12}B^{-6}$. Integrate the Gaussian variables as translates of independent centered fluctuations:
\[
                z=z_*+\widetilde z,\qquad
           \eta_i=\eta_{i,*}+\widetilde\eta_i .
\]
The centered fluctuations use $\mu_a$ and the innovation Gaussians of Section 3. The hard slice is the same linear space throughout. The squared norm of this translation in Gaussian coordinates is at most $C B e^2$ by ellipticity and (17).

Here are details showing that the lower bound loses no volume-dependent normalization. In the centered Gaussian variables choose an event of probability at least $1/2$ by taking a fixed sufficiently large constant $C'$ in the following simultaneous inequalities:
\[
 \begin{split}
  \|\nabla\widetilde z\|_2+
       \left(\sum_{i<K}\|\widetilde\eta_i\|_2^2\right)^{1/2}
                  &\le C'\sqrt{V/B},\\
       \widetilde D&\le C'n/\sqrt B,\qquad
          \|\widetilde Z_K\|_2\le C'\sqrt{N/B},\\
      \|\widetilde z\|_2^2+
       |B\mathcal R_a(\widetilde z)|+
        |\nabla_X (B\mathcal R_a)(\widetilde z)| &\le C'.
 \end{split}
 \tag{18}
\]
Here $\widetilde D,\widetilde Z_K$ use the centered fluctuations in the earlier formulas and $X=\sqrt B H_a^{1/2}\widetilde z$. In addition bound the absolute scalar product of the standard Gaussian vector with the translation by $C'$ times its length. The first line follows from Gaussian first moments and the dimension, the second from (10) and (12)'s mean bound, and the last from the diagonal estimate and (10) of the hard-mode proof on the hard ball. The first line is inside that ball for large $B$. Use Markov's inequality on each quantity and the scalar Gaussian variance for the extra bound. All constants are uniform in the chosen $a$.

On this event the translated Gaussian density relative to the centered one is at least $\exp(-C-CB e^2)$. For $L_a(z)$ the Jacobian log loss is at most $C\|z\|_2^2\le C+C n^2 e^2$. Taylor from $\widetilde z$ in standard Gaussian coordinates with the last line of (18) and the uniform nonlinear Hessian bound of the hard-mode proof costs at most $C+C B e^2$ as well. The segment stays in the hard ball by (17)–(18). The translated $D$ is bounded by $P_l e+C'n/\sqrt B$. Hence by (11) the previous draws' log ratio costs at most $C+C B e^2$, using $P_l e^2\ll1$ and $P_l n^4/B\ll1$ with sufficiently large $p$. All variables remain in their small domains. The translated integration so far therefore costs at most $C+C B e^2$ in the exponent.


## 6. Transporting the translated set to the pin

The dependence on $a$ of $T_j$ changes its stencil coefficients by at most $C|a-a_*|/R_j$ along the comparison, by the fixed path lengths. For the **linear** evolution of the trial data $z_*,\eta_{i,*}$, its fourth norm at every step is at most $P_l e$ by (8), (9) of the chart, and (17). Its second norm at grid $j$ is thus at most $C R_j P_l e$. A telescoping insertion of $T_j(a)-T_j(a_*)$ followed by the second norm decay in (8) shows that at the terminal grid the two linear predictions for these trial data differ by at most $P_l e |a-a_*|$. Adding the centered linear fluctuation costs at most $C'\sqrt{N/B}$ by (18).

By (9) both the translated and the trial nonlinear errors at the terminal grid have second norm bounded by
\[
                 C\big(P_l e^2+n^2/B+e+1/\sqrt B\big)
                             \le C'(e+1/\sqrt B).
\]
The constants here are uniform, since $P_l e$ is small by the parameter choice and $n^2\le\sqrt B$. The change in the constant terminal links has second norm at most $C R |a-a_*|\le C/\sqrt B$. Therefore on the whole event
\[
                   \|Y-g_* U_*\|_2\le C(e+\sqrt{N/B}).
\]
Lastly vary all nonroot terminal gauge values independently by at most $c/\sqrt B$ about $g_*$. This adds at most $C\sqrt{N/B}$ to the last norm and has volume at least $e^{-CN}B^{-3(N-1)/2}$. The final mean lengths remain at least $1/2$ by (7) and the small data bounds. Their radial factors are thus bounded **below** by $c^{4N} B^{6N}$ with adjusted constant, and the exponent costs at most $C N+C B e^2$. Integrate the root value over all Haar. The same powers (16) result, and $R^{-12}$ is absorbed in $e^{-CN}$. This proves the lower bound and finishes (2).

## 7. Pressure, Peierls and pinning

For clarity, (4) follows on any terminal periods for which the **all-field** comparison (2) holds. The proof does not use an ordering of time and the logarithm of the coupling. Normalize the integrals in (2), use $c'=c/2$ and compare the Wilson partition functions at $cB/2$ and $CB$ on the terminal grid. Their log ratio is bounded by $C'N$ using
\[
              \mathbb E_b(1-\operatorname{Re}U_p)\le3/(2b),
                                \qquad b>0 .
 \tag{19}
\]
Indeed integrate the sum of these derivatives of the negative log partition function between the two couplings. This step needs both sides of (2) globally. The earlier [pressure argument](pressure.md) allowed the lower density estimate only on a small-chord set and used a period assumption there.

We recall the short proof of (19), also used by w-3e71 in *A neutral toron obstruction on four- and five-dimensional Wilson boxes*. Make one axis of $p$ time and write that slice's kinetic convolution with Haar integral $z(b)=2I_1(b)/b$. The normalized convolution on SU(2) has eigenvalues $I_{j+1}(b)/I_1(b)$ for integer labels $j\ge0$ by character integration. Each is nondecreasing: for $j\ge1$ factor into consecutive ratios $I_{\nu+1}/I_\nu$, the means of $x$ on $[-1,1]$ tilted by $e^{b x}(1-x^2)^{\nu-1/2}$. Their derivatives are variances. Lowering a single kinetic coefficient thus decreases the normalized operator, also after the spatial potential congruence and gauge projection. Take the trace against the remaining positive homogeneous transfer power. Differentiating from below gives (19) with right side $-(\log(e^{-b}z(b)))'$. This is at most $3/(2b)$ since $b^{3/2} e^{-b}z(b)$ is increasing, by substituting $t=b(1-x)$ in the Haar marginal with density proportional to $\sqrt{1-x^2}$. This proves (4).

In particular on the dyadically tileable tori of Section 2 of the pressure argument, for levels $j_i\le K$, thresholds $u_i\ge0$ and maximum multiplicity $D_{\rm cov}$ of the bare boxes of radii $16\cdot2^{j_i}$ about their origins, we obtain
\[
   \Pr\{q_{p_i}(U^{j_i})\ge u_i\text{ for all }i\}
      \le\exp\!\left(\frac{C\,\# I-cB\sum_i u_i^2}{D_{\rm cov}}\right).
\]
Apply (4) at each indicated depth and the mixed-size chessboard and Hölder proof there. The [persistent star](star.md) rules out a uniform improvement of the multiplicity dependence. This argument uses the bare reflection inequality only.

Finally the period margin of the time-zero [pinning proof](pinning.md) can be reduced here to a sufficiently large absolute constant. We detail the dependency. The test and its displaced log coordinates there use a lifted box of a **fixed** terminal radius including the support, variation and all backward stencil margins. They require only a fixed minimum period. To get (9) of that proof, use (3) of [the graded collar](collar.md), which also assumes only a fixed minimum period. For every terminal pin with chords at most $(C k^{p_2})^{-1}$ within periodic terminal distance $C(1+\log k)$ of the test, the exponential convolution of squared terminal chords at each of the fixed cells is bounded by $C'[(Ck^{p_2})^{-2}+\exp(-c C(1+\log k))]$, after increasing fixed constants to include the test. If that radius wraps the torus the sum only decreases, by counting at most $C(1+r)^3$ cells in a radius-$r$ shell in the maximum metric. Choose the powers and constants as there so this and $m^4/B$ are below the inverse polynomial needed for the small residual set. The local converse and all directional and Lipschitz estimates of that proof are in the fixed lifted box. Thus the same observable has variance at least $v>0$ conditional on every such pin, and squared gradient at most $CB/m$ for sufficiently large $m$. This use requires no exterior history conditioning. By (4), translation invariance and the union bound the neighborhood is good with probability tending to one when $K$ grows in (1). The chord exponent can be fixed before increasing $p$. We have not replaced that inverse polynomial chord threshold by a fixed threshold.

## 8. Controls

`flow_checks.py` tests the endpoint gauge sign of (6) on the actual nonlinear centered map. Without compensation the linear discrepancy remains, and after compensation the discrepancy has quadratic scaling. The script checks the bare covariance projection and the flat alias formula by direct inversion on the transverse slice, the missing harmonic variance of the bare mean-free field, the variance $1/4$ from one earlier white draw on constant modes in orthonormal units, the row estimate at strides through 32, and the Haar and Bessel density factors. Constant arrays give equality in the fourth-norm inequality in (8) but grow by two in sup norm. Dropping any of the twelve harmonic coordinates in (16) upsets the absolute power balance. The proof does not posit a Gaussian law of the blocked field at arbitrary pins.

The fixed-side comparison and (19) improve the scope of the UV bounds. They neither extend the comparable-ratio window to a fixed physical terminal precision nor treat small total energy as typical when $m^4\gg B$.

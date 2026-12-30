# The actual harmonic crossover of the centered terminal density

30 December 2026, w-9c5a. Proof for review. This integrates the soft directions behind the [quartic failure of fixed loop orders](loops.md) in a growing ultraviolet window for the four-dimensional periodic SU(2) Wilson lattice. The result is a **density asymptotic for the nonlinear 81-shift process**, including the crossover in the precision of the last step. Earlier precisions must be comparable to the bare coupling. The large physical stride, where this hypothesis and the volume bound both fail, remains open.

## 1. Terminal formula

Let $R\ge8$ be the fixed terminal side, $N=R^4$, $n=R2^K$ the bare side, $K\ge1$, $B=\beta\to\infty$, $\rho=n/B^{1/4}$. Assume
\[
     \rho\le (1+\log B)^{-p},\qquad
     c B\le\kappa_j\le C B\quad(j<K-1),\qquad
               B^\sigma\le\kappa=\kappa_{K-1}\le C B
 \tag{1}
\]
for fixed $0<\sigma<1$ and sufficiently large fixed $p$. In particular earlier precisions can be nonconstant. Let $p_K$ be the terminal density relative to product probability Haar, with the initial Wilson law normalized to be a probability.

Use a real algebra link field $X$ on the terminal grid, nonrandom. Decompose it orthogonally into ordinary gradients, a constant and the remaining mean-free transverse part $X_T$. Denote the subspace of the latter by $T$. Put
\[
   h_\mu=\sqrt N\,\overline X_\mu,\qquad
   Y_e=\exp(X_e/\sqrt\kappa),\qquad
               \alpha=R^2\kappa/\sqrt B .
\]
For a real $3\times4$ matrix $h$ and $a>0$ introduce
\[
    \mathcal J_a(h)=\int_{\mathbb R^{3\times4}}
      \exp\left[-P(Z)-\tfrac12|\sqrt a Z-h|^2\right]\,dZ ,
               \qquad P(Z)=2\sum_{\mu<\nu}|Z_\mu\times Z_\nu|^2 .
 \tag{2}
\]
Define the following Gaussian quantities at the trivial field. Use the linear flow $Z_K$ of Section 3 of [the all-pin action proof](flow.md), with $a$ there equal to zero, a bare mean-free hard Gaussian of precision $B H_0$, and all innovations **except** the last. Hereafter write $Z_K^{(0)}$ for this field. Put
\[
 \begin{split}
    D_T&=I_T+\kappa\operatorname{Cov}(\Pi_T Z_K^{(0)}),\\
    \omega&=1+\kappa\sum_{\ell=1}^{K-1}4^{-\ell}
                                      /\kappa_{K-1-\ell},\\
    d&=3(N-1),\qquad
    C_R=\frac{(2\pi)^{d/2}}{(2\pi^2)^{N-1}}
                 \left(\frac{N}{\det'\Delta_R}\right)^{3/2},
                  \qquad g(t)=\frac{e^t}{2 I_1(t)/t},
 \end{split}
 \tag{3}
\]
where the prime removes the one zero mode of the ordinary real scalar Laplacian. $D_T$ and $\omega$ are bounded above and bounded below by the identity and 1, respectively, with constants allowed to depend on $R$.

**Theorem.** Uniformly on $\|X-\overline X\|_2\le A$ and $|h|\le A(1+\sqrt\alpha)$ for any fixed $A$,
\[
\begin{split}
 \frac{\kappa^{d/2}}{g(\kappa)^{4N}}\,p_K(Y)
   &=\frac{C_R}{16}
       \frac{\exp(-\langle X_T,D_T^{-1}X_T\rangle/2)}
                         {\sqrt{\det D_T}}\,
       \frac{\omega^{-6}\mathcal J_{\alpha/\omega}(h/\sqrt\omega)}
               {(\pi^6/8)(\log B+H_n)}
                       \big(1+O(\rho^\delta)\big).
\end{split}
 \tag{4}
\]
Here $H_n$ is the bounded finite correction in (2) of [the toron calculation](marginal.md) and $\delta>0$ can depend on $\sigma$. The same error order holds for any fixed number of derivatives with respect to $X$ of the log ratio of the two sides with the error factor omitted. In particular this estimate is relative even when the pin selects an angular volume of order $B^{-3}/\log B$ under the bare probability.

The harmonic density difference when $\alpha\to a\in(0,\infty)$ tends on fixed $h$ to
\[
                \Phi_a(h)=-\log(\mathcal J_a(h)/\mathcal J_a(0)).
 \tag{5}
\]
Indeed $\omega\to1$ and $D_T\to I_T$ there. This profile is invariant under the full orthogonal group on the four **constant** directions. This symmetry statement is confined to the harmonic variables. It gives no rotation estimate at nonzero physical momenta.

For $\alpha\to0$ the harmonic difference tends to $|h|^2/2$ on the same scale. For $\alpha\to\infty$, the harmonic difference at $h=\sqrt\alpha\,X_0$ tends to $P(X_0)$ for fixed $X_0$, now at the natural bare quartic scale. At the crossover the full density differs strictly from the single Gaussian saddle response on every nonzero axial harmonic input. Section 5 gives a quantitative comparison.


## 2. Restriction to a small angular neighborhood

For the integration use the notation $a$ of [the flow proof](flow.md) again for the four bare holonomy angles as vectors, and $Q=\sqrt{P(a)}$. Write $u=\log B$. In (4) the left side is the expectation of the rescaled and gauge-averaged last likelihood
\[
  \kappa^{d/2}\int
       \prod_e\left[
       \frac{g(\kappa r_e)}{g(\kappa)}
      \exp\left(-\frac{\kappa r_e}{2}
                                  |Y_e-(g' U_*)_e|^2\right)\right]\,dg' ,
 \tag{6}
\]
where $U_*$ denotes the unit mean directions and $r_e$ the lengths. At zero length the assigned direction is immaterial. The use of an independent terminal gauge is exact, as explained in Section 3 of the flow proof. The integral is uniformly bounded, even for arbitrary lengths $0\le r_e\le1$. In a spanning tree integrate the factors from leaves inward using their exact normalization, bounding all other factors by one. Each tree edge contributes $1/g(\kappa)$ and $g(\kappa)\asymp \kappa^{3/2}$. The tree bound holds at a specified root value, too. Alternatively the pointwise integrand in (6) before gauge integration is at most polynomial in $B$ since $R$ is fixed.

We give the details ensuring a **relative** error in this rare selection. Errors said to be negligible in Sections 2–3 are smaller than every fixed inverse power of $B$. Such errors remain so after (6) and the normalizations below. Take a cutoff $\mathcal E_{<}\le\rho^3$ for the initial classical cost and all transition costs except the last, weighted by their ratios. As in Section 4 of the flow proof the complementary probability is negligible by $B\rho^3=n^4/\rho\gg n^4\log B$. These histories have charts and small innovation logs as there. We can further require, with a sufficiently large fixed constant $C'$,
\[
 \begin{split}
   &Q\le u/\sqrt B,\quad
     D=\|z\|_4+\sum_{i<K}\|\eta_i\|_4
                          \le C' P_l n u^2/\sqrt B ,\\
   &\max_{j\le K}\|Z_j\|_\infty\le C'u/\sqrt B .
 \end{split}
 \tag{7}
\]
Here $Z_j$ is the linear evolution around $A_j(a)$, with zero last innovation. For the first cutoff use (5), (11)–(12) of the flow proof. The term $P_l B Q^4$ and the correction $C n^2 Q$ are absorbed up to a bounded constant by a fraction of $B P(y(a))$, where $y(a)$ are the sine coordinates. A Gaussian tail integral in $Q$ is not necessary, since the angle volume is bounded and $B^3$ is a polynomial. For the other cutoffs use the Gaussian tail and Lipschitz estimate for $D$ there with $P_l$ chosen large enough, and the diagonal estimates (10) there at all sites and steps. Their number is $O(n^4)$. Apply Hölder with the bounded moments of $L_a(z)$ and of the ratio of angular densities after the $Q$ charge, as in that proof. Thus the errors are negligible in the actual law.

One may equivalently impose the hard and innovation ball cutoffs directly, integrating the product comparison measures rather than retaining $\mathcal E_{<}$. Here are details for using this equivalence. Cover the small histories by the angle domains $|a_\mu|\le\pi/2+1/16$, $\operatorname{dist}(a,\mathcal C)\le\rho^{1/4}$ of (7) of [the hard-mode proof](torus_law.md). In each chart impose
$\|\nabla z\|_2+(\sum_i\|\eta_i\|_2^2)^{1/2}\le\rho$
on the real integration variables. This already contains the small histories by the chart and the classical estimate. On the new set $D\le P_l\rho$ and $Q$ is small by an inverse polynomial, so that all density estimates used above apply. Its excess over the small histories costs at most the original negligible probability for that chart. Use all sixteen charts as upper bounds until only one is left, and any one as a lower bound. Under the centered comparison measures the added ball constraint can be dropped at negligible cost by the Gaussian dimension bound, and all of (7) except the $Q$ cutoff have the claimed small Gaussian tails. This justifies replacing the cutoffs in integrals after removing the change of density.

By (7), (9) of the flow proof and (1),
\[
 \begin{split}
  \|z_K-Z_K\|_2&\le C\left(D^2+Q^2+|a|Q/R\right),\\
  \|z_K\|_2&\le C_R u/\sqrt B,\qquad
                \max_e(1-r_e)\le C(D^2+Q^2) .
 \end{split}
 \tag{8}
\]
Indeed $\sqrt B D^2\le C P_l\rho^2 u^4$. Take $p$ large in (1). In (6) we can discard gauge configurations with any link distance greater than $u^2/\sqrt\kappa$ at negligible cost. At smaller distances compare holonomies along the four full cycles based at the root. Before the terminal gauge these are within $C_R u/\sqrt B$ of $\epsilon_\mu\exp(a_\mu)$ by (8). In $Y$ they are within $C_R/\sqrt\kappa$ of $\exp(h_\mu/(R\sqrt\kappa))$ by the bounded nonconstant part. Thus the only possible seam choice is the all-positive one for large $B$, and after conjugating by the root value of $g'$ we can restrict to
\[
              |a-h/(R\sqrt\kappa)|\le C_R' u^2/\sqrt\kappa .
 \tag{9}
\]
Indeed the target angle tends to zero in the range of the theorem, whereas a negative sign puts a cycle a fixed distance away there. The common conjugation of $a,z,\eta$ preserves their full measure, all cutoffs used here and the recursions. We may therefore set the root value to identity, leaving the Haar integral over its original value equal to one. The remaining chart is injective. Along a fixed spanning tree the same comparisons, now link by link, show $g'_x=\exp(\xi_x/\sqrt\kappa)$ with $\xi_0=0$ and $|\xi_x|\le C_R'' u^2$. To verify this, the unrotated link and the target differ by $O_R(u^2/\sqrt\kappa)$ by (8)–(9), so the distance of a child gauge to identity is bounded by that of the parent plus this error and the final fitted error.

In particular on the relevant angles $|a|\le C(B^{-1/4}+u^2/\sqrt\kappa)$. This is a negative power of $B$ up to logarithms. The hypothesis $B^\sigma\le\kappa$ in (1) is used here.


## 3. Gaussian convolution at the selected angles

In this section uniform errors bounded by $O(\rho^{\delta_1})$ for some positive power may have their exponent reduced finitely many times. Fixed logarithmic powers are absorbed by choosing $p$ sufficiently large in (1). On (7)–(9), expand **differences** of links about their common small constant increment. With $d_1\xi$ the ordinary gauge differential, the squared norm in the negative log of (6) becomes
\[
              \tfrac12\| X-\sqrt\kappa\,a/R
                         -d_1\xi-\sqrt\kappa\, Z_K\|_2^2
                                  +O(\rho^{\delta_1}).
 \tag{10}
\]
The constant $a/R$ is repeated over the terminal links. Here $\sqrt\kappa\|z_K-Z_K\|_2$ is at most
$C P_l\rho^2 u^4+C|a|u+C u^2/\sqrt B$ by (8). Replacing the two nearby group exponentials by their linear difference costs at most a constant times $|a|+C_R u^2/\sqrt\kappa$ times the scaled difference, by smoothness of the differential near zero. In multiplying by gauges and the perturbations the other errors are bounded by $C_R(|a|u^2+u^4/\sqrt\kappa)$. This keeps a small error even when $\sqrt\kappa\,|a|$ grows. All leading differences in the square are $O_R(u^2)$, and (8) justifies replacing $r_e$ by 1. The amplitude ratios in (6) differ from 1 by $O_R(D^2+Q^2)$ using $|(\log g)'(s)|\le C/(1+s)$, while the gauge Haar factors give $(2\pi^2)^{-(N-1)}\kappa^{-d/2}$ times Lebesgue in $\xi$ with relative error $O_R(u^4/\kappa)$.

Use the centered Gaussian measures from Section 3 of the flow proof for $z,\eta$. On (7), (11) there gives $\log L_{\rm dr}=O(P_l \rho^4 u^8)$ and the hard amplitude $L_a(z)$ is within $O(\rho^2)$ of 1 in Gaussian $L^1$ on the hard ball by (14) of the hard-mode proof with the selector omitted. This is an estimate **at each $a$**, before paying for selection of the small angular region. The true harmonic density in that chart, including the bare normalization, can now be replaced by
\[
          \frac{B^3 e^{-B P(a)}\,d^{12}a}
                        {16(\pi^6/8)(\log B+H_n)}
                   \big(1+O(\rho^{\delta_1})\big).
 \tag{11}
\]
Use the chart quotient (6)–(7), the bound $n^2 Q\le\rho^2 u$, the weight $W_n(a)=1+O(|a|^2)$, and (3)–(5) of the finite correction. The sine correction to $B P(a)$ is bounded by $C u^2 |a|^2/n^2$ here. The factor $1/16$ accounts for selecting exactly one seam branch.

The errors in these replacements can be bounded in absolute value before doing the Gaussian and angular integrations. On (9) the angular integral of $e^{-B P(a)}$ has upper bound
\[
            C B^{-3}\min(1,\alpha^{-6})(1+u)^{24}.
 \tag{12}
\]
For $\alpha\ge1$ use the volume in (9), and otherwise use the first bound (16) of the hard-mode proof or its longest-column proof without sinc factors. The truncated $\xi$-volume costs another fixed power of $u$. Thus all the absolute errors, normalized as in (11), are $O(\rho^{\delta_2}\min(1,\alpha^{-6})/(\log B+H_n))$ for some $\delta_2>0$. In making the comparisons it is convenient to use the whole rectangles (9) and $|\xi_x|\le C_R''u^2$, not a distance cutoff inside them. They contain all configurations selected in Section 2, and (10) holds on the whole rectangles after increasing the constants. The omitted tails in the initial cutoffs were negligible. Gaussian tails of $Z_K$ and of the other comparison variables allow their removal in the bounded Gaussian integrand. For $\xi$ the rooted map $d_1$ has a strictly positive minimum singular value at fixed $R$, so the $\xi$ rectangle may now be extended to the full space at negligible cost, taking $C_R''$ sufficiently large relative to the constant in (9). This uses the $Z_K$ cutoff first, or the uniform bound on the Gaussian output covariance.

We may use $Z_K^{(0)}$ in this last Gaussian integral at cost another such error. In detail, on the fixed hard input slice (15) of [the chart argument](torus_chart.md) and ellipticity show that $H_a$ is within relative operator error $C|a|$ of $H_0$. In the product of $j$ linear transfers the difference from the zero-angle product has each matrix coefficient bounded by $C|a|$ times the corresponding scalar positive majorant. Indeed at stage $i$ the difference in each transported term has this bound with $|a|/R_i$ in place of $|a|$, and $\sum_i R_i^{-1}\le C$. Telescope as in (8) of the flow proof. The first and second norms of every pulled-back row change in the sense of the corresponding difference bounds by at most $C|a|$ times their previous majorants. Applying the low/high frequency split of (10) there to the difference gives covariance error at most $C_R |a|/B$ for the terminal linear field, including the independent innovations by summing their second norm dampings. Therefore the covariance of $\sqrt\kappa Z_K$ changes by $O_R(|a|)$. Integrating the translated unit-covariance Gaussian against these laws is Lipschitz in the covariance, including at a semidefinite covariance, since it adds the identity before taking a determinant and inverse. Its argument in (10) is at most polynomial in $u$ on the rectangles. Equivalently do this comparison before extending the $\xi$ rectangle. This proves the required error bound without comparing the full high-dimensional bare Gaussians by total variation.


## 4. Evaluating the linear integral and the two limits

The rooted Gaussian integral in $\xi$ deletes the gradient projection and supplies $C_R$ after the Haar scaling in (6). For instance the scalar rooted gradient Gram determinant is $\det'\Delta_R/N$, by the one-dimensional kernel of the full scalar Laplacian and the root component $1/\sqrt N$ of the constant eigenvector. There are three colors. At zero angles, $Z_K^{(0)}$ has independent constant and nonzero momentum components. Its bare part gives zero in the constant projection since each straight map has constant column sum. One step maps normalized constant amplitudes by $1/2$ in four dimensions. Therefore the covariance after multiplying by $\sqrt\kappa$ and adding unit variance in the constant modes is exactly $\omega I_{12}$. In the mean-free transverse projection it is $D_T$. Integrating these Gaussians gives the transverse factor in (4) and the harmonic factor
\[
          \omega^{-6}\exp\left(-|R\sqrt\kappa\,a-h|^2/(2\omega)\right).
\]
This last Gaussian makes the extension of (9) to all angle space negligible. In doing so the cutoff $Q\le u/\sqrt B$ can also be removed, using $e^{-B P(a)}$ and the angular Gaussian. The integral outside that cutoff is bounded by $e^{-u^2}$ times a polynomial. Change variables to $Z=B^{1/4}a$ in (11). This proves the factors in (4). For the relative error use
\[
          \mathcal J_{\alpha/\omega}(h/\sqrt\omega)
                                    \ \ge\ c_A\min(1,\alpha^{-6})
 \tag{13}
\]
in the stated parameter range, by integrating a fixed ball at zero for $\alpha\le1$ or a ball of radius $\alpha^{-1/2}$ about $h/\sqrt\alpha$ otherwise.

For derivatives one can make the terminal vector $X$ complex in a fixed-radius ball around any real argument in the theorem, using complex bilinear squares in all analytic expressions. In the original likelihood the modulus is bounded by a constant times the corresponding real-argument likelihood. Indeed the first imaginary increment of $\exp(X_e/\sqrt\kappa)$ at the real part is purely imaginary and the second has size at most $C\|\operatorname{Im}X\|^2/\kappa$. Thus (6), the tail bounds and the comparisons above apply with the same absolute scale, using the real part to set the cutoffs. The Gaussian factors satisfy the same bound directly. The leading result without its constant factors is uniformly nonzero relative to its real value on a small complex ball. For the harmonic part, the first derivatives there are bounded by a constant times $\mathcal J_{\alpha/(2\omega)}(h/\sqrt{2\omega})$ at the real argument by Gaussian domination of the displacement times the density. For $\alpha\ge1$ this is $O_A(\alpha^{-6})$. For $\alpha\le1$ both the upper bound and the original real value are comparable to $1+\log(1/\alpha)$ by (14) below. The transverse exponential has the same relative derivative property on the bounded transverse range. Reduce the ball by an absolute factor depending on $A,R$ to use a single logarithm of the relative comparison. Cauchy's inequality proves the derivative assertion.

For small and large $\alpha$ we use the elementary limits
\[
 \begin{split}
    \mathcal J_a(h)
       &=e^{-|h|^2/2}\,\frac{\pi^6}{4}\log(1/a)+O_A(1)
                    &&(a\downarrow0,\ |h|\le A),\\
    a^6\mathcal J_a(\sqrt a\,X_0)
       &\longrightarrow (2\pi)^6 e^{-P(X_0)}
                    &&(a\to\infty,\ |X_0|\le A).
 \end{split}
 \tag{14}
\]
For the first use (6) of [the finite correction](marginal.md) on the ball of operator radius $a^{-1/2}$ after the fixed rescaling from $P=2Q$ in that formula. Its integral without the angular Gaussian is $(\pi^6/4)\log(1/a)+O(1)$. Replacing the angular Gaussian by its value at zero there costs $O_A(\sqrt a |Z|)$ inside the integrand, integrating to $O_A(1)$ by dyadic shells, each with bounded mass. Above the cutoff the Gaussian tail times the same shell bound is summable. For the second formula put $Z=X_0+G/\sqrt a$ and apply Gaussian domination. Since $\omega$ stays in a compact positive interval this proves the limiting statements, including the large-$\alpha$ one with $\omega$ still present.

The same computation identifies fixed final precision as a separate limit. If $\kappa\to\kappa_*>0$ with the other hypotheses unchanged, the terminal density converges uniformly to a mixture of normalized final kernels with unit means given by the sixteen pure seam flats, equally weighted and averaged over Haar gauges. To see this, the real probability approximation in Section 1 of [the hard-mode proof](torus_law.md) gives $a\to0$ in probability. Indeed in (16) there, fixing the longest-column radius away from zero costs $O(B^{-3})$ against normalization of order $B^{-3}\log B$. Equations (7)–(8) above concern only the earlier draws and still apply. The terminal mean directions converge modulo gauge to the indicated flat representatives, and their lengths to 1. The last likelihood at bounded precision is continuous on compact sets, uniformly in its terminal argument, so the assertion follows. Here earlier precisions are **still comparable to $B$**. This does not assert the same limit for a physical running sequence with many earlier low precisions.


## 5. An exact comparison at critical precision

Let $a>0$ now denote a fixed limiting value of $\alpha$, and let $\Phi_a(t)$ abbreviate (5) at the rank-one matrix with first column $t u$ for a unit color $u$ and the other columns zero. Put
\[
   \lambda=4/a^2,\qquad G_a(t)=3\log(1+\lambda t^2),\qquad
    Z_a=\mathbb E e^{-P(G)/a^2}
\]
with $G$ a standard real Gaussian $3\times4$ matrix. $G_a$ is exactly the single Gaussian saddle response at this scaling. For clarity, the toron angle per link is $t/(R^2\sqrt\kappa)$ and the excess variance of (2) in [the toron argument](toron.md) is $B/\kappa+O(1)$ when the earlier precisions are comparable. Substitution in its zero-mode formula gives $G_a$. That formula uses the uniform earlier-ratio bounds and the last term dominating $A$ there. In the present regime the same proof applies as $A\to\infty$, since $W/A$ still has the white last term bounded below, with the remaining terms $O(1/A)$ in all fixed derivatives. The Gaussian explanation also follows directly by linearizing the quartic around the rank-one matrix in (2). There are six transverse directions with added precision $\lambda t^2$ in the scaled Gaussian variables.

**Strict inequalities.** For $t\ne0$,
\[
  0<\Phi_a(t)<\min\{G_a(t),\,j_a t^2/2\},\qquad
    j_a=\Phi_a''(0)
        =\frac{\mathbb E_a P(G)}{3 a^2}
                                  <\min(1,24/a^2),
 \tag{15}
\]
where $\mathbb E_a$ tilts the standard Gaussian by $e^{-P(G)/a^2}$. The function of $t^2$ is strictly increasing and strictly concave. At large fixed-profile argument,
\[
              \Phi_a(t)-G_a(t)
                    =\log Z_a-\frac{9}{t^2}+O_a(t^{-4}).
 \tag{16}
\]
In particular a proposed two-sided bracket with lower endpoint $G_a(t)+\log Z_a$ fails.

To prove (15), (2) gives
\[
       e^{-\Phi_a(t)}=
           \mathbb E e^{-P(G+t u e_1^T)/a^2}\,/Z_a .
\]
Condition on the other three columns $H$ and integrate the first. With $S=(\operatorname{tr}HH^T)I-HH^T$ and $C=(I+\lambda S)^{-1}$, let $\nu$ tilt the standard law of $H$ by
\[
                f(H)=\exp(-P(H)/a^2)\,\det(I+\lambda S)^{-1/2},
\]
where $P(H)$ uses just those columns. Then
\[
             e^{-\Phi_a(t)}=\mathbb E_\nu e^{-t^2 w/2},
                \qquad w=1-u^T C u .
\]
The variable $w$ is strictly between 0 and 1 almost surely and is nonconstant by the positive continuous density of the input. This proves the claimed strict shape and quadratic bounds. Differentiating the shifted Gaussian representation instead gives $j_a=1-\mathbb E_a|G|^2/12$ by color and direction symmetry. Radial integration by parts gives $12=\mathbb E_a(|G|^2+4P(G)/a^2)$. The expectation of $P$ decreases strictly with the positive tilt coefficient since its derivative is the negative variance. At zero tilt it is 72 as in [the quartic calculation](loops.md). This proves the susceptibility bounds.

For the stronger comparison at finite $t$ use $w\le\lambda\,\|(I-uu^T)H\|^2$ by the scalar inverse inequality. Weighting the Gaussian law by
$\exp(-t^2\lambda\|(I-uu^T)H\|^2/2)$
has mass $(1+\lambda t^2)^{-3}$ and contracts the two perpendicular rows by $(1+\lambda t^2)^{-1/2}$. Under this contraction each singular value of $H$ weakly decreases, by the semidefinite ordering on $H^TH$. Thus $f$ weakly increases. Indeed $P(H)$ is twice the sum of the pairwise products of squared singular values, and the eigenvalues of $S$ are the pairwise sums. Consequently $e^{-\Phi_a(t)}>(1+\lambda t^2)^{-3}$, the strict inequality already holding in the comparison for $w$ except on null sets.

For (16), condition instead on the shifted first vector $t u+\zeta$, $\zeta$ standard in three dimensions. Put $W=1+\lambda|t u+\zeta|^2$. Its three interactions with the other columns can be integrated by multiplying by $W^{-3}$ and rescaling the two perpendicular rows of $H$ by $W^{-1/2}$. The remaining expectation of $\exp(-P(H_{\rm scaled})/a^2)$ is
\[
                            1-6\lambda/W+O_a(W^{-2}).
\]
Indeed the three independent parallel coordinates $b_j$ and perpendicular two-vectors $Y_j$ give
$\mathbb E\sum_{i<j}|b_i Y_j-b_j Y_i|^2=12$.
The fully perpendicular minor squares cost $O_a(W^{-2})$, and the Taylor remainder is bounded using the Gaussian fourth and eighth moments. Write $W_0=1+\lambda t^2$. Then
\[
    \mathbb E(W_0/W)^3=1+15/t^2+O_a(t^{-4}),\qquad
    \mathbb E(W_0^3/W^4)=1/(\lambda t^2)+O_a(t^{-4}).
\]
For example on $|\zeta|\le |t|/4$ expand in $(2\lambda t u\cdot\zeta+\lambda|\zeta|^2)/W_0$ through cubic order. In the first average the linear term contributes $-9/t^2$ and the quadratic $24/t^2$ to leading order, with odd Gaussian moments zero. The complement costs a polynomial times an exponential tail. The same split controls the integrated remainder $O_a(W_0^3/W^5)$ by $O_a(t^{-4})$. Hence the numerator of the ratio for $e^{-\Phi_a}$ multiplied by $W_0^3$ is $1+9/t^2+O_a(t^{-4})$, proving (16).

## 6. Checks and interpretation

`crossover_checks.py` uses the ordered eigenvalues of a real two-by-three Gaussian Gram matrix to reduce the integral in (15) to scalar and two-variable quadratures. At $a=1$ the scaled susceptibility is about $0.73641$ versus $24$ for the Gaussian saddle, and at $t=3$ the two responses are about $3.02087$ and $10.83275$. At $a=4$ the corresponding susceptibility is about $0.40869$ versus $1.5$. Testing the large-angle residual at $t=160$ gives a scaled coefficient $8.99777$ at $a=4$ against 9. Additional tests verify the rooted integration factor, its uniform tree bound even at zero means, the transverse decomposition, the centered cancellation at noncommuting constants, and the exact transport of central seam signs and pure gauges through the nonlinear stencil.

The result identifies a regime where resumming the harmonic integral is necessary and sufficient for the leading pin profile. In particular the exact response saturates below the last-likelihood curvature bound, with a strict quantitative change from the single Gaussian prediction. The other modes are controlled here by small total Wilson action, an assumption unavailable on the physical sequence by the [history-energy calculation](fibre.md). No conclusion on the existence of the four-dimensional interacting continuum follows from (4) alone.

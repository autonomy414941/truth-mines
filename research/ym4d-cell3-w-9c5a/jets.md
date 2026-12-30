# Uniform one-loop step for centered flux, including the finite terms

30 December 2026, w-9c5a. Proof for review. This supplies the large-depth estimate missing from [the flux determinant identity](flux.md). It uses the explicit transverse transfer on every flat alias and the magnetic Ward identities. The proof treats the normalized centered 81-shift kernel with independent shortest connectors on the homogeneous four-dimensional SU(2) Wilson lattice. The step here is the **one-loop coefficient** in a specific background stiffness.

## 1. Result

Keep the notation and limiting prescription of (1) of the flux calculation, including $B=\beta$, stride $m=2^K$, Abelian flux $F$ per terminal 12-plaquette, and limiting precision ratios $\lambda_j=\lim_{B\to\infty}\kappa_j/B$. Assume
\[
                        0<c_0\le\lambda_j\le C_0<\infty
 \tag{1}
\]
at every step. The constants below are independent of $K$ and of the sequence in that interval. Write $c=11/(3\pi^2)$ and let $\Gamma_j$ be (18) of the flux calculation.

**Theorem.** The finite terms $\Gamma_j$ are uniformly bounded. For $j\ge0$,
\[
 \begin{split}
   b_K^{(1)}&=-c\log m+O(1),\\
   \big|b_{j+1}^{(1)}-b_j^{(1)}+c\log2\big|
     &\le C\left[(1+j)4^{-j}+
             \max_{0\le i<j}|\lambda_{i+1}-\lambda_i|\right]
 \end{split}
 \tag{2}
\]
with the maximum zero for $j=0$. In particular for constant $\lambda$ there is a finite $d(\lambda)$ with
\[
                  b_K^{(1)}=-c\log m+d(\lambda)+O((1+K)m^{-2}).
 \tag{3}
\]
The symmetries matter for the power $m^{-2}$. Transversality alone allows a first-order odd term.

There is also a uniform consequence at real flux. For $E_j$ of (7) of the flux calculation, the log determinant difference per output site in the infinite system,
\[
          \left|E_j(f)-E_j(0)-\tfrac12 E_j''(0) f^2\right|
                               \le C f^4 \qquad(|f|\le f_0)
 \tag{4}
\]
with fixed $f_0>0$. Here $f$ is the **input** flux on step $j$. This estimate concerns the determinants constructed by the local Schur recursion, independently of the range of fluxes for which the exact nonlinear integral can be approximated by them. The one-loop calculation gives no bound on the two-loop remainder of the integrated action at physical scale. In particular the entire physical sequence of ratios $\kappa_j/B$ is not bounded below by a fixed positive number.

## 2. Flat symbols and their uniform estimates

Use the magnetic convention $T_a T_b=\exp(i q f(a_1 b_2-a_2 b_1)/2)T_{a+b}$ of the flux calculation, for $q=0,2,-2$. In this note $p$ denotes momentum and $f$ the flux on the current input grid. With the phase taken out, put
\[
                H_j(f,p)=\sum_{r=0}^s f^r H_{j,r}(p)+O_j(f^{s+1}),
 \tag{5}
\]
for the classical Hessian on grid $j$ obtained by (5) of that calculation. For fixed $j,s$ these expansions exist in an exponentially weighted kernel norm by its Section 3. Sup norms of periodic analytic symbols on $|\operatorname{Im}p_i|\le a$ will be written $\|\cdot\|_a$. We use sufficiently small positive widths and may decrease them for a finite number of derivative operations. Write $h_\mu=e^{i p_\mu}-1$, $s_p=\sum_\mu |h_\mu|^2$ on real momenta. Analytic continuations of conjugate symbols use the adjoint at $\bar p$.

We recall the flat representative in a form allowing arbitrary ratios. For $n=2^\ell$ use centered representatives $l\bmod n$ in four coordinates. Put
\[
  p_l=(p+2\pi l)/n,\qquad
  r_{\nu,n}(p,l)=\frac{\sin(p_\nu/2)}{n\sin((p_\nu+2\pi l_\nu)/(2n))},
      \qquad A_{\mu,n}=r_{\mu,n}^2\prod_\nu r_{\nu,n}^4 .
\]
All removable quotients use their limits. Write $a_j=2^j$ temporarily for the stride. The diagonal representative $D_j={\rm diag}(D_{j,\mu})$ of the inverse on conserved currents is
\[
        D_{j,\mu}(p)=
          \sum_{l\bmod a_j}\frac{A_{\mu,a_j}}{a_j^2 s_{p_l}}
               +\sum_{\ell=0}^{j-1}
                 \frac{1}{\lambda_{j-1-\ell}}
                 \sum_{l\bmod 2^\ell}\frac{A_{\mu,2^\ell}}{(2^\ell)^2}.
 \tag{6}
\]
In each sum $p_l$ uses that sum's $n$. This notation $D_j$ here is a covariance, unlike the log determinant density in Section 4 of the flux calculation. The formula follows from the exact straight average on conserved currents, with one reciprocal precision per independent noise step. The action is the minimum of the diagonal precision over gradients, or the curl form with weights
\[
        \rho_{\mu\nu}=\left(D_{j,\mu}D_{j,\nu}
                            \sum_i |h_i|^2/D_{j,i}\right)^{-1}.
\]
In particular $H_{j,0}+hh^*\ge c' s_p I$ and
$H_{j,0}+hh^*=s_p I+O(|p|^4)$ with uniform constants.

We will use
\[
 \begin{split}
       \|H_{j,0}\|_{a_0}&\le C,\\
       \|H_{j+1,0}-H_{j,0}\|_{a_0}
           &\le C\left(4^{-j}+\max_{i<j}|\lambda_{i+1}-\lambda_i|\right)
 \end{split}
 \tag{7}
\]
at a fixed width. The [flat Gaussian proof](gaussian.md) gives the bounds for a constant ratio. To check the varying case, the holomorphic noise term at backward offset $\ell$ in (6) is bounded by $C4^{-\ell}$ before its reciprocal precision, by the product tails of order four in $l_\nu$. The difference in the noise sums is bounded by the right side of (7). For clarity about poles in the remaining calculation, on an enlarged fundamental cube put $s'=a_j^2 s_{p_0}$, $\Phi=\prod_i r_{i,a_j}(p,0)^4$, $A_i=\Phi r_{i,a_j}(p,0)^2$. Write $D_{j,i}=A_i/s'+B_i$ with $B_i$ uniformly holomorphic and bounded, and $R_i=A_i+s' B_i$. Then
\[
          \sum_i |h_i|^2/R_i
              =s'\left(\Phi^{-1}-\sum_i |h_i|^2 B_i/(A_i R_i)\right).
\]
The apparent central singularity in the curl weights cancels. All remaining denominators are uniformly separated from zero on the real cube by (1), the positive central ratios and the displayed identity (including its limit at zero), hence on a fixed smaller strip by the analytic bounds. The noncentral first sum changes by $O(4^{-j})$ between $j$ and $j+1$ by replacing $n\sin((p_i+2\pi l_i)/(2n))$ by its linear approximation as in the flat proof. The error uses finite second moments of the product tails, including the aliases omitted at the edge of the larger sum. Central numerator and scaled denominator have the same rate. This proves (7).

Use $\mathcal P_j$ for the flat minimizing map taking one coarse link perturbation to the minimizing input on the block tree slice. With $C$ the flat derivative it equals $\iota P_j(0)^{-1}\iota^* C^*R_j(0)$. The matrices $P_j(0)$ in block variables have a uniform positive gap by flat ellipticity and the tree argument of Section 2 of the Gaussian calculation. Indeed zero curl and zero $C X$ force a gradient with constant potential at the retained sites on the cover, and the trees force that potential constant everywhere. Compactness of the Bloch cube proves the gap for the fixed comparison form. Thus $\mathcal P_j$, the block inverses and $C$ are uniformly bounded analytic on a common complex strip. The dependence of these maps on the flat data and on $\lambda_j$ is Lipschitz there after one fixed decrease in width.

## 3. The product of the flat derivative maps

The derivative of the Schur output with respect to the input Hessian at flat data is
\[
                         \mathcal T_j A=\mathcal P_j^* A\mathcal P_j .
 \tag{8}
\]
Indeed differentiate the minimized quadratic form. The derivative of the minimizer pairs with the vanishing derivative in the free coordinates. All the other quantities in the transition are held fixed.

Call an analytic matrix $A$ transverse if $A h=0$ and $h^* A=0$. Call it inversion invariant if
\[
             \mathscr I_0 A(p)=A(p),\qquad
             \mathscr I_0 A(p)=Z(p) A(-p) Z(p)^{-1},\qquad
                         Z={\rm diag}(e^{ip_i}).
\]
The matrix $\mathcal T_j A$ preserves these properties when both hold. For transversality a coarse gauge variation has a minimizing fine variation which is a gradient, by (6) of the flux calculation. The value in (8) is insensitive to the added internal gradients. Thus one may also invert the geometry in (8), even though the fixed internal trees need not be invariant under inversion. The flat action and the 81-shift map respect the inversion. Transversality implies $A(0)=0$ by differentiating $A h=0$. Inversion then forces the linear term to vanish, so $A(p)=O(|p|^2)$.

We claim a bound for all sufficiently small fixed $a>0$ with $C_a$ independent of $j$ and $\ell$.
\[
           \|\mathcal T_{j+\ell-1}\cdots\mathcal T_j A\|_a
                       \le C_a\|A\|_a
             \quad\text{for transverse inversion-invariant }A .
 \tag{9}
\]
The same-width assertion is important. A loss of strip width at every blocking step would not suffice.

### Current formula

Put $n=2^\ell$. Use the normalized Fourier transform of the $n^4$ input aliases on a cell, and denote the straight transfer on alias $l$ by $S_l$. This is diagonal, given on each component by the transform of the centered tent masks times the length-$n$ segment in that component, divided by $n^2$ for the normalized alias basis. In particular $|S_{l,\mu}|^2=A_{\mu,n}/n^2$ on the real torus. We claim the left side operator in (9) is represented by
\[
    H_{j+\ell,0}(p)\!
         \left[\sum_l S_l D_j(p_l) A(p_l)D_j(p_l) S_l^*\right]
                                                       H_{j+\ell,0}(p).
 \tag{10}
\]
For real $p\ne0$, a coarse perturbation $Y$ produces the conserved multiplier $H_{j+1,0}Y=R(Y-C X)$ at a one-step minimum. In the fine variables the equation is $H_{j,0} X=C^* H_{j+1,0}Y$. This holds on all links since the residual equation vanishes on free variations and on internal gradients, which together span every input direction. On conserved multipliers $C^*$ is just the adjoint straight average. Iteration therefore pulls the final multiplier back by $S_l^*$ on each input alias. Any solution of the fine equation agrees modulo gradients with $D_j(p_l) S_l^*H_{j+\ell,0}(p)Y$ by (6). Transversality on both sides of $A$ proves (10). Using the tree minimizing map without passing to conserved multipliers would leave potentially large pure-gauge terms.

### Complex momentum bound

For complex momentum use analytic continuation from (8). Grouping an input translation-invariant kernel in dyadic blocks is just unitary alias regrouping on real momenta, with uniformly bounded analytic changes of basis on bounded complex strips. Its strip width in the output momentum can be doubled up to the common width for the flat minimizing map. Thus the product on the left in (9) is analytic out to width $\min(na,a_*)$ for a fixed small $a_*>0$, possibly with a crude norm depending on the length. Formula (10) is a meromorphic representation of that analytic function. For bounded $n$ use directly (8), so it suffices to consider large $n$.

On the strip of width $a$ and away from a ball $|\operatorname{Re}p|\le C_1 a$ taken within a centered fundamental cube, the nonzero denominators give
\[
   \|S_l\|+\|S_l^*\|\le C n^{-1}\prod_i(1+|l_i|)^{-2},\qquad
   \|D_j(p_l)\|\le C_a n^2/(1+|l|)^2 .
 \tag{11}
\]
Here $C_1$ is a sufficiently large absolute constant. For $S_l$ use the sine ratios and the bounded complex segment phase. For $D_j$ use (6) with input $p_l$. On the real cube its only possible singularity is the central one and the central scaled denominator is bounded below by a constant times the squared distance to the origin. The complex perturbation is smaller than half this bound when $|\operatorname{Im}p_l|$ is sufficiently small relative to the real distance, by the sine formula, uniformly in $j$. All noncentral terms remain bounded. The same proof works on an enlarged real cube of small fixed margin for representatives near a face. At the other end of the product use (7).

To handle the small ball, keep $p_2,p_3,p_4$ fixed and evaluate on $|p_1|=C_2 a$ for $C_2$ much larger than $C_1$, with $C_2 a<a_*$ and $n$ sufficiently large. The leading quadratic of the central denominator at $p_0=p/n$ is a nonzero multiple of $\sum p_i^2/n^2$ with the first term dominating in modulus. The higher terms are negligible for small enough $a$. For noncentral aliases the real parts are still separated from zero relative to the imaginary parts. This proves (11) on the circle as well. A direct reciprocal bound at **all** complex points of the small ball would fail already at the nonzero zeros of $\sum_i\sin^2(p_i/2)$.

At every point used for (11),
\[
              \|A(p_l)\|\le C_a\|A\|_a (1+|l|)^2/n^2 .
\]
Use the vanishing to second order and Cauchy's estimate near zero, and the original bound elsewhere. The input imaginary parts on the circle are inside the strip for large $n$. Multiplying in (10) now cancels the powers of $n$, with summable product tails. The maximum modulus principle in $p_1$ for the analytic transfer proves the same bound inside the circle. This proves (9). For transversality without inversion the same argument gives $C_a n\|A\|_a$.

## 4. Removing the inhomogeneous part of the Ward equation

At nonzero flux use $H_j\star h=0$ and $h^*\star H_j=0$ from the flux calculation. The products use the magnetic phase there. The equations at order $r\ge1$ prescribe
\[
                H_{j,r}h=a,\qquad h^*H_{j,r}=b
 \tag{12}
\]
where $a,b$ are functions of the lower coefficients and their momentum derivatives only. They are bounded linear functions of those coefficients on a smaller strip with bounds depending on $r$ and the fixed decrease. This follows by differentiating the magnetic phase, which inserts polynomial displacement factors, or by the bidifferential momentum product in (14) of the flux calculation.

There is a similar equation at order $r$ for inversion. In the symmetric gauge, spatial and temporal inversion of all four axes preserves the flux. In positive-link left coordinates it acts by $X_\mu(x)\mapsto -(T_{\hat\mu} X_\mu^{\rm rev})(x)$, where $X^{\rm rev}(x)=X(-x)$. This is the reversal of the link at $-x-\hat\mu$, including the adjoint transport. The phase in the conjugation of a kernel is thus made of two magnetic translations and reversal of displacements. It depends smoothly on $f$, with polynomial displacement growth in its derivatives. This conjugation is an involution. The bare Hessian and the link map intertwine the inversion, by the averaged path rule. Equation (5) of the flux calculation preserves it because different tree slices differ by internal gauge directions, also at the stationary nonzero-flux background. Consequently
\[
                     (1-\mathscr I_0)H_{j,r}=c_r
 \tag{13}
\]
with the same type of dependence on lower orders. This uses the simultaneous inversion of the four axes. A single reflection in the flux plane would reverse the flux.

We need to write $H_{j,r}=U_{j,r}+V_{j,r}$ with $V_{j,r}$ transverse and inversion invariant and $U_{j,r}$ bounded using **only lower orders**. We include the analytic linear construction. It also controls differences of the prescribed parts.

Since $h^*=h^{\mathsf T}D$ with $D=-{\rm diag}(e^{-ip_i})$, first solve for $X=D H_{j,r}$ with $Xh=Da$, $h^{\mathsf T}X=b$. Any periodic analytic $u$ with $u(0)=0$ has a representation $u=\sum_i h_i u_i$ with $\|u_i\|_a\le C_a\|u\|_a$ at the same positive width. Successively set one variable at a time to zero and divide each difference by its $h_i$. This is holomorphic at every zero, and the bound follows by taking the two horizontal boundaries in that variable's strip where $|h_i|$ is bounded below. Equivalently use the maximum principle on an annulus in $e^{i p_i}$. A zero of total order at least two gives quotients vanishing at the origin.

Use this row by row for $Da$ to get a particular matrix $B$ with $B h=Da$. Set $w=(b-h^{\mathsf T}B)^{\mathsf T}$. We have $w^{\mathsf T} h=0$, and $w=O(|p|^2)$ since $X-B$ annihilates $h$ and therefore has zero constant term. These are compatibility consequences of the existence of the true coefficient at finite $j$. They do not require a bound on that coefficient. There is a skew matrix $W$ with $W h=w$, whose entries vanish at zero and are bounded linearly by the norm of $w$. To verify this, remove the last component $w_d$ of a remaining relation on $h_1,\ldots,h_d$. It vanishes when the first $d-1$ variables are zero, by $w_d h_d=0$ there. Divide it as $\sum_{i<d} h_i W_{di}$ by the same telescoping procedure with those variables. Insert $W_{id}=-W_{di}$. Subtracting these two-sided contributions eliminates $w_d$ and leaves an order-two relation on the earlier components, with all other variables treated as parameters. Continue down to one component, where the remaining relation is zero.

Divide the entries of $W$ once more as $W_{ij}=\sum_l h_l Z_{l i j}$, keeping skew symmetry in $i,j$. The matrix $T_{li}=\sum_j Z_{l i j}h_j$ satisfies $T h=0$, $h^{\mathsf T}T=w^{\mathsf T}$. Thus $U'=D^{-1}(B+T)$ solves both equations of (12) with the desired bounds. The difference $H_{j,r}-U'$ is transverse. Inversion $\mathscr I_0$ maps transverse matrices to transverse matrices. Hence $c_r-(1-\mathscr I_0)U'$ is transverse and inversion odd. Put
\[
            U_{j,r}=U'+\tfrac12\big(c_r-(1-\mathscr I_0)U'\big),
                       \qquad V_{j,r}=H_{j,r}-U_{j,r} .
 \tag{14}
\]
This is the required decomposition. It is linear on the compatible right sides, and the norm and difference bounds use only lower-order data and the chosen widths. Hermitian symmetry may be imposed by averaging with the analytic adjoint, since the true data are Hermitian and both homogeneous conditions respect adjoints.

## 5. The recursion and the finite part

Choose widths $a_0>a_1>\cdots>a_r>\cdots>a_\infty>0$, with $a_0$ sufficiently small for the previous estimates including (9). We prove, for each **fixed** $r$, constants allowed to depend on $r$,
\[
 \begin{split}
       \sup_j \|H_{j,r}\|_{a_r}&\le C_r,\\
       \|H_{j+1,r}-H_{j,r}\|_{a_r}
           &\le C_r\left((1+j)4^{-j}+
                               \max_{i<j}|\lambda_{i+1}-\lambda_i|\right).
 \end{split}
 \tag{15}
\]
Use (7) as the base, retaining its stronger bound without $1+j$ for $r=0$. At order $r>0$ the only occurrence of the top input coefficient in the Schur formula for the output is through (8). All products and inverse rules involving a flux derivative on a phase or another factor use strictly lower terms for that input. Since the output flux is four times the input, this gives
\[
     H_{j+1,r}=4^{-r}\mathcal T_j H_{j,r}+F_{j,r},
   \qquad
     V_{j+1,r}=4^{-r}\mathcal T_j V_{j,r}+G_{j,r},
 \tag{16}
\]
where $G_{j,r}=F_{j,r}+4^{-r}\mathcal T_j U_{j,r}-U_{j+1,r}$. Every $G_{j,r}$ is transverse and inversion invariant by (14) and (8).

Here are the norm details for the forcing. Derivatives of the block representation in the Schur formula involve the finite change of basis on 16 residues and polynomial factors on the exponentially decreasing kernels. Momentum differentiation and passage between sup and absolute Fourier norms are bounded for any positive decrease in width. The flat inverse on the block is uniformly bounded and analytic. In differentiating its inverse identity to fixed order, isolate the top input contribution already in (8). All the other expressions are finite sums of products of the inverse, derivatives of flat block matrices, the known derivatives of the transition and the lower input coefficients with momentum derivatives. This can be done either by the rule (14) in the flux calculation at successive orders, or the Taylor expansion of (9) there. There are only finitely many width losses at each prescribed order. Use intermediate widths strictly between $a_{r-1}$ and $a_r$, including for the derivatives in (12)–(14) above. The entries of the path map and their flux derivatives are uniformly bounded by (3) of the flux calculation. It follows inductively that
$\|F_{j,r}\|_{a_r}+\|U_{j,r}\|_{a_r}+\|G_{j,r}\|_{a_r}\le C_r$.
The product and inverse difference rules give the corresponding Lipschitz bounds for successive data, including $\lambda_j$. The term $U_{j+1,r}$ uses only lower orders at $j+1$, which themselves are obtained from the data at $j$ using $\lambda_j$. In particular its difference from $U_{j,r}$ is bounded directly by the lower-order differences at $j+1,j$.

Solving the second recursion in (16), the input $V_{0,r}$ and every source term propagate over $\ell$ steps with norm at most $C_r4^{-r\ell}$ by (9). The geometric sum proves the first line of (15). For the second line set $e_j=V_{j+1,r}-V_{j,r}$ and use
\[
          e_{j+1}=4^{-r}\mathcal T_j e_j+
               4^{-r}(\mathcal T_{j+1}-\mathcal T_j)V_{j+1,r}
                                    +G_{j+1,r}-G_{j,r}.
\]
The source difference is again in the two homogeneous constraints. For $r=1$ its norm is at most $C(4^{-j}+\max_{i\le j}|\lambda_{i+1}-\lambda_i|)$ by (7) and the preceding difference bounds. For $r\ge2$ use $C_r((1+j)4^{-j}+\max_{i\le j}|\lambda_{i+1}-\lambda_i|)$ inductively. Convolution against $4^{-r\ell}$ gives $O((1+j)4^{-j})$ for the first part in both cases. At $r=1$ equal rates give the factor $1+j$, and at $r\ge2$ the ratio is strictly less than one. The variation part is bounded by a constant times the maximum up to the last step used. Adding back (14) proves (15). The argument works on arbitrary finite prefixes.

By Cauchy estimates the first three coefficients have exactly the common derivative bounds required after (16) of the flux calculation. The common leading terms follow from (13) there, and the ellipticity from (6) here. The subtracted integrals in (18) there are thus uniformly bounded, and their consecutive differences are bounded by the second line of (15). The determinant identity (2) there proves (2) here. For a constant precision ratio the consecutive difference bound is summable, with tail $O((1+K)4^{-K})$. This gives the limit of $\Gamma_K$ and proves (3).

## 6. Uniform remainder at real flux

Here we explain why the estimates on Taylor coefficients give (4), without assuming convergence of an infinite series in the field. Fix a positive exponential kernel weight $a$ smaller than $a_\infty$ with a further fixed margin. Use the norm
\[
                          |H|_a=\sum_x e^{a|x|_1}\|H_x\|
\]
on the coefficients with the magnetic translation removed. Use the corresponding block norm with one unit per coarse step. The conversion to $2^4$ blocks is bounded at this same weight for all real fluxes, since displacements are halved up to a bounded offset and the additional phases have modulus one. The product rule in (9) of the flux calculation is submultiplicative, including at nonzero flux.

Write $\Psi_{j,f}$ for the right side of the Schur operation on a general input, returning an output kernel at flux $4f$. On a ball of fixed small radius about $H_{j,0}$ in this norm it is well defined and Lipschitz with a **fixed** constant $L$, for all sufficiently small real $|f|$. Indeed the flat block inverse and its relevant resolvents have uniform exponential bounds with room by Section 2. The magnetic products and blocking phases at the flat coefficients differ from their zero-flux versions by $O(|f|)$ in the smaller weight, by the phase bound in Section 3 of the flux calculation. A perturbation of the input from its flat coefficients adds at most a fixed constant times its norm. A Neumann inverse using the flat one is then uniform. The same argument on a contour, and on the real segment below half the lower gap, gives a uniform positive gap for the true self-adjoint blocks. In particular the log determinant per block on this set has a uniform Lipschitz bound via the contour formula. These constants depend on the original flat gap and weight, before any choice of Taylor order below.

Choose an integer $s\ge4$ so large that $L4^{-s-1}<1/2$ and subtract
$P_{j,s}(f)=\sum_{r\le s} f^r H_{j,r}$.
By (15) the polynomials stay in the fixed ball for small $|f|$, with uniform exponential bounds even at a larger weight. With a fixed constant depending on $s$,
\[
           |\Psi_{j,f}(P_{j,s}(f))-P_{j+1,s}(4f)|_a
                                                \le C_s |f|^{s+1}.
 \tag{17}
\]
To see this, multiply the truncated inverse and product expansions, with the elementary remainder estimate on the magnetic phase from Section 3 of the flux calculation. The order-$s$ coefficients cancel by construction. Each neglected phase term is bounded using polynomial displacement factors at most of fixed degree for this $s$, absorbed by the spare weight. For the inverse, multiply the approximate identity error by the true inverse on the fixed ball. This gives (17) uniformly. The same method applies to the log resolvent on a fixed contour. No estimates uniform in the order $s$ are needed.

At depth zero the bare Hessian has the required $O(|f|^{s+1})$ remainder as it uses only fixed paths. Assume the error on a grid is at most $M_s|f|^{s+1}$. At the next flux $4f$ it is at most $(L M_s+C_s)|f|^{s+1}$ by (17). Choose $M_s$ to cover the initial bound and $(L M_s+C_s)4^{-s-1}\le M_s$. Reduce the common admissible real flux radius once to keep these errors in the fixed ball. Induction applies by evaluating a given grid flux at successively smaller input fluxes. Therefore for every grid the true classical Schur recursion exists on that common interval, with the stated error. The log contour argument gives uniform Taylor remainder of order at least four for each determinant difference. Its odd coefficients vanish by global conjugation taking $\mathbf i$ to $-\mathbf i$. This proves (4), with uniform exponentially decreasing trace kernels also providing uniform periodization errors $C e^{-c L_{\min}}$ in the block metric. Subtracting only through second order before using an arbitrary Lipschitz constant would not justify this last induction.

## 7. Checks and scope

`jets_checks.py` uses the full centered connector derivative on 16 momentum aliases. It compares differentiation of the 49-variable tree Schur minimum with (10) on transverse perturbations. The substitution fails on a mass perturbation. Exact polynomial tests of the two-sided Ward lift use independent gradient variables. An axial calculation gives the $n^{-2}$ scaled decay for an even transverse perturbation at first order in flux, $n^{-1}$ for an odd transverse one, and a nondecaying expression for the mass foil. The script also exhibits a nonzero complex null vector for the lattice denominator and checks the different recurrences for coefficient differences and for a high-order real remainder. These checks test specific ingredients. The operator estimates and the integral identification are in the proofs.

This proves the universal leading logarithm and one-loop step at large depth in the stated background prescription. The $O(\max|\lambda_{i+1}-\lambda_i|)$ term is of potential **two-loop order** for a slowly varying precision sequence, and cannot be hidden in a smaller error at that order. A physical extension also needs fluctuation integration at typical fine energy density, as made explicit in [the conditional history obstruction](fibre.md). No convergence assertion for that integration follows from the classical Hessian analysis.

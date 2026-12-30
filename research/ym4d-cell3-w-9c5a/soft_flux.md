# An additional logarithm in the physical bare one-loop flux coefficient

30 December 2026, w-9c5a. Proof for review. This calculation concerns the infinite-volume background stiffness for the homogeneous periodic four-dimensional SU(2) Wilson lattice and the normalized centered 81-shift kernel. With the prescribed running precisions, the single classical saddle plus its Gaussian determinant has a logarithmic error even in the formal local flux coefficient. This effect is distinct from the [exact finite-volume obstruction on flat torons](toron.md).

## 1. Result

Use the background and limiting prescription of [the flux identity](flux.md). In particular $b_K^{(1)}(\boldsymbol\lambda)$ is the second derivative in the terminal Abelian flux $F$ of the one-loop density difference per terminal site at ratios $\boldsymbol\lambda$. This is defined at **each finite depth and fixed ratio list** by Gaussian fluctuation integration. Put $m=2^K$, $B=\beta$, and evaluate that coefficient at
\[
    \lambda_j=\kappa_j/B,\qquad
      c_0\le\kappa_j\le C_0 B,\qquad
                   c_0\le \kappa_{K-1}\le C_* .
 \tag{1}
\]
There is no positive lower bound independent of $B$ on all the ratios. Choose a fixed $\Lambda>2 C_0$. As in the flat toron comparison, set
\[
       A=\sum_{\ell=0}^{K-1}4^{-\ell}
                \left(\lambda_{K-1-\ell}^{-1}-\Lambda^{-1}\right)
                  \asymp B .
 \tag{2}
\]

**Theorem.** As $B,K\to\infty$ under (1),
\[
 \begin{split}
 b_K^{(1)}(\boldsymbol\lambda)-b_K^{(1)}(\Lambda,\ldots,\Lambda)
                       &=-\frac{7}{4\pi^2}\log A+O(1),\\
 b_K^{(1)}(\boldsymbol\lambda)
                       &=-\frac{11}{3\pi^2}\log m
                         -\frac{7}{4\pi^2}\log B+O(1).
 \end{split}
 \tag{3}
\]
If the precisions at every fixed backward offset $\kappa_{K-1-\ell}$ converge to finite positive numbers, the bounded remainders in these formulas have limits. A full-strength ghost in the **additional** logarithm would give a different answer.

In particular along the physical two-loop input
\[
       B=c\log m+\frac{51}{121}c\log\log m+O(1),
                        \qquad c=\frac{11}{3\pi^2},
\]
the tree plus one-loop flux stiffness is
\[
                    B+b_K^{(1)}(\boldsymbol\lambda)
                           =-\frac{9}{44\pi^2}\log B+O(1).
 \tag{4}
\]
This follows from $(51/121)c=17/(11\pi^2)$ and $17/11-7/4=-9/44$. The target logarithmic correction in the bare tuning is strictly smaller than the extra loss in this split. A scheme seeking a bounded final stiffness by adding a uniformly bounded error to these two terms is therefore impossible. Such a scheme needs at least a positive $(9/(44\pi^2))\log B+O(1)$ correction for a bounded final answer.

Equation (4) is **not** a calculation of the exact nonperturbative stiffness at physical stride. It is a statement about the full bare Gaussian coefficient as the final-to-bare precision ratio vanishes. In particular one cannot count its additional logarithm as a two-loop beta coefficient of the usual running effective action. The [finite-density one-loop estimate](finite_flux.md) proves transfer to the true law only in a shorter UV window with comparable ratios.

## 2. A bounded representative of the excess link noise

Use first the reference hierarchy with $\lambda_j=\Lambda$. Let $H(F)$ be its terminal classical Schur Hessian in left tangent variables at the Abelian stationary history. Work on compatible periodic tori and then take trace per site in the large-period limit. For fixed $K$ and sufficiently small $F$ the constrained integration is positive. The admissible radius for the comparison to the new ratios may depend on the list of those ratios. We will differentiate at zero only.

In an input grid of flux $f$, let $C_f$ be the full link derivative and $\rho(f)$ the diagonal of the mean lengths (3) of the flux identity, repeated on the three colors. By (4) of that calculation the output tangent noise has covariance $\lambda^{-1}\rho(f)^{-1}$. Use the normalized Gaussian convolution (7)–(8) of the toron argument with added independent noises on output $j+1$ of covariance
\[
                   a_j\rho(f_j)^{-1},\qquad
                 a_j=\lambda_j^{-1}-\Lambda^{-1},\qquad
                 f_j=4^{j-K}F .
\]
Here and below the normalized Gaussian amplitude is exactly the one-loop Bessel amplitude up to a field-independent factor. Thus changing ratios adds
\[
                     \tfrac12 \tau\log(I+H W)
 \tag{5}
\]
to the one-loop action density, to be compared with its value at zero flux. $W$ is the covariance of the linearly propagated extra noises on the terminal links. The same convolution proof works since $H_j d_{f_j}=0$ and $C_{f_j}d_{f_j}=d_{f_{j+1}}\mathcal R$ by (6) of the flux identity. Even if $H$ on the *unconstrained* terminal variables has negative directions at nonzero flux, (5) remains valid in a sufficiently small neighborhood of zero for fixed parameters. At zero $H$ is positive semidefinite and the convolution adds the identity to the noise-weighted matrix. Positivity persists by the small-real-flux resolvent argument of Section 3 of the flux identity, with a parameter-dependent gap. Alternatively the joint constrained form at the new ratios has the positive Schur pivots of that calculation.

We can replace each forward derivative $C_f$ by
\[
                       B_f=C_f+d_{4f} P_f ,
\]
where $P_f$ is the expected velocity of the initial connector, evaluated at its start in the local frame. With $d_f b=\operatorname{Ad}_{U_\mu(x)} b(x+\hat\mu)-b(x)$ this removes the common vertical contribution, leaving exactly the average of the two transported middle increments at zero flux. Indeed every path velocity is the initial connector velocity plus the two middle terms transported by their prefixes, minus the terminal connector velocity transported by the entire path. In the normalized derivative each of these is multiplied on the right by the path times the inverse output, followed by the imaginary projection and division by $\rho$. Replacing that multiplier and $\rho$ by one and using the output for the final transport costs $O(|f|)$ in the fixed stencil coefficients. The connector expectations then give $-d_{4f}P_f$. The difference between any original and modified propagation of a fixed added noise is vertical at the final level, by the intertwinings. It is annihilated by $H$. This proves equality of (5) with the modified covariance, for instance by writing the determinant on the independent source variables. We henceforth use this representative.

Put $W=A Q(F)$. We need the following properties in the magnetic symbols of (9) of the flux identity.
\[
 \begin{split}
           &Q(F)\text{ has uniformly bounded range in terminal units,}\\
           &\partial_F^r Q(F,p)
                 \text{ is uniformly bounded on a fixed strip for }r=0,1,2
                         \text{ at zero},\\
           &c I\le Q(0,p)\le C I,\qquad Q(0,p)=I+O(|p|^2)
                                  \quad\text{for real }p .
 \end{split}
 \tag{6}
\]
For the range, the backward cone radius is bounded by a geometric sum in terminal units, so two outputs sharing input noise are at bounded separation. For the derivative bounds work in a radial frame on an enlarged terminal patch of bounded size. At input spacing $h_j=2^j/m$ the background link values differ from the identity by $O(h_j |F|)$, and their fixed positive-order flux derivatives have bounds $O_r(h_j)$. More explicitly the links are exponentials of linear phases with coefficients $O(h_j)$, so these derivative bounds hold uniformly. At zero the straight map has second-norm operator bound $1/2$ by row sum 2 and column sum $1/8$. The differentiated coefficients of $B_{f_j}$ in the patch have operator bounds $C_r h_j$ by bounded overlap and length of paths. In a propagation over $\ell$ steps, any fixed number of derivatives therefore gives operator norm at most $C_r2^{-\ell}$ at zero, by the product rule and $\sum_j h_j\le1$. The same argument accommodates the factors $\rho^{-1}$ in the source. The covariance and its derivatives from that source have size at most $C_r 4^{-\ell}a_{K-1-\ell}$. Restriction to a patch uses the full cones, so does not alter the coefficients. Taking out the terminal translation phase on the patch has bounded derivative. Sum and use (2) to prove the first two assertions of (6).

At flat data the symbol is diagonal as in (9) of the toron comparison. All coefficients on each diagonal covariance are nonnegative in position with total $4^{-\ell}$ before the weight $a_{K-1-\ell}$. This gives $Q(0,0)=I$ and the upper bound. Evenness of each component in momentum and the range give the Taylor estimate. The white last term has $a_{K-1}/A\ge c>0$ by (1), giving the lower bound. If the backward precisions have limits as in the theorem, the coefficients through order two in (6) converge, since for each fixed offset the stencil in terminal units is fixed and the normalized tails are bounded by $C\sum_{\ell\ge r}4^{-\ell}$. The corresponding coefficients of $H$ converge by (15) of [the uniform one-loop calculation](jets.md) at constant ratio.

## 3. The gauge factor has weight one half

Let $d=d_F$, $\Delta=d^* d$, and introduce the terminal operator
\[
                        T=H Q+d d^* .
\]
No commutation assumption on $H$ and $Q$ is needed. Since $d^* H=0$,
\[
              (I+A d d^*)(I+A H Q)=I+A T .
\]
The opposite order need not work. Hence modulo flux-independent constants (5) equals
\[
         \tfrac12\tau\log(T+\epsilon I)
                        -\tfrac12\tau\log(\Delta+\epsilon I),
                             \qquad \epsilon=A^{-1} .
 \tag{7}
\]
This identity follows first for determinants in finite volume by $\det(I+A d d^*)=\det(I+A d^* d)$, then by the trace-density comparison at fixed $K,A$. There is only **one half** of the scalar trace in (7). In contrast, the full unconstrained Faddeev–Popov formula uses one entire scalar trace. Here the ratio is the effect of additional link noise after the quotient has already been taken.

We justify the logarithm and the uniform infrared estimates despite $T$ not necessarily being self-adjoint. At $F=0$ and a fixed real $p\ne0$ use the orthogonal split of links into $h^\perp$ and the line of $h$, where $h_\mu=e^{ip_\mu}-1$, $s=\sum |h_\mu|^2$. The operator $T_0$ is upper triangular in this split. Its lower diagonal entry is $s$ and its upper block is the product of $H_0|_{h^\perp}$ with the compression of $Q_0$ there. It is uniformly similar to a positive matrix of eigenvalues comparable to $s$, since the latter compression is uniformly positive and bounded. The upper-right block is $O(s)$. In this paragraph subscripts on $H,Q,T$ denote flux coefficients at the terminal grid. Consequently
\[
              \|(T_0(p)+u I)^{-1}\|\le C/(s+u),\qquad u>0 .
 \tag{8}
\]
The same holds at zero. This follows directly from the triangular inverse with the off-diagonal bounded by $C s/(s+u)^2$. At fixed $\epsilon>0$ the spectrum of the shifted operator is separated from the nonpositive axis. The magnetic resolvent construction of Section 3 of the flux calculation on a contour around the positive segment applies also here. The initial inverse on the contour is bounded on a small momentum strip by the finite matrix formula, then its exponential kernel approximates the magnetic inverse for small flux. This permits the log and its derivatives at zero with no uniform neighborhood required as $\epsilon\to0$.

In each charge $q=0,2,-2$ the symbol $\Delta=s$ is flux independent in the magnetic calculus. The leading terms of $T$ are
\[
          T_0=s I+O(|p|^4),\qquad
                     T_1(0)=-2 i q J ,
 \tag{9}
\]
where $J_{12}=1$, $J_{21}=-1$, other entries zero. Indeed subtract the reference $\mathcal L=H+d d^*$ of (10) of the flux identity. The difference is $H\star(Q-I)$ with both flat factors vanishing to second order, by (6) and the Maxwell flat pole. Its value at zero flux is $O(|p|^4)$ and its first flux derivative at zero momentum vanishes. This includes the first bidifferential magnetic product, since both first momentum derivatives vanish at zero. Now apply (13) of the flux identity. All the derivative norms used in (9) are uniform by (6) and (15) of the uniform one-loop calculation.

## 4. Integrating the extra logarithm

Differentiate (7) twice at zero using the magnetic inverse coefficients (14) of the flux calculation. The only changes in that calculation are the scalar weight $1/2$ and $t$ replaced by $t+\epsilon$ in the resolvents. In a fixed ball about zero set $v=|p|^2+\epsilon$. The density of the second derivative under probability momentum measure is
\[
       D_\epsilon(p)=
           \sum_{q=0,2,-2} q^2
                    \left(-\frac{5}{2 v^2}
                            -\frac{2(p_1^2+p_2^2)}{v^3}\right)
                        +O\big(v^{-3/2}\big).
 \tag{10}
\]
Here is the factor check. The orbital scalar coefficient of $F^2$ in $\log(\Delta+\epsilon)$ at leading order is
$q^2/(2v^2)-2 q^2(p_1^2+p_2^2)/(3v^3)$.
The second derivative of the half difference (7) retains three copies of this coefficient after counting the four link components and subtracting the scalar. The spin coefficient contributes $-\operatorname{tr}((-2iqJ)^2)/(2v^2)=-4q^2/v^2$. Adding gives (10).

For the error use (8), (9) and the product formulas for the inverse in (14) of the flux calculation. With $r=(v+t)^{1/2}\le1$, replacing $T_0$ by $|p|^2 I$ costs $O(1)$ in the inverse, $O(r^{-j})$ in its first two derivatives of order $j$. The error in the first flux coefficient of the inverse is $O(r^{-3})$ and in its derivative $O(r^{-4})$. These estimates follow by differentiating the inverse identity using $T_0-|p|^2 I=O(|p|^4)$ and $T_1+2iqJ=O(|p|)$ with the uniform derivative bounds. The error in the second coefficient is at most $C r^{-5}$ by the last line of (14) there. It integrates in $t$ to $O(v^{-3/2})$. All these matrix estimates use products in their given order and the inverse bound (8), without requiring a normal matrix. Away from zero the same inverse estimates and the integrable large-$t$ tail give a uniform bound. The error in (10) is uniformly integrable in four-dimensional momentum, including as $\epsilon\downarrow0$.

Take a small fixed ball. The angular mean of $p_1^2+p_2^2$ is $|p|^2/2$. In the angular average of (10), replace $|p|^2/v^3$ by $1/v^2$ at bounded integral cost since $\epsilon/v^3$ has bounded four-dimensional integral. Thus the singular contribution is
\[
    -\frac{(7/2)\sum q^2}{8\pi^2}
       \int_0^{r_0}\frac{r^3\,dr}{(r^2+\epsilon)^2}
       =-\frac{7}{4\pi^2}\log A+O(1).
\]
Here $\sum q^2=8$ and the integral is $\log(1/\sqrt\epsilon)+O(1)$. The discarded radial term has a limit by rescaling, and the remaining subtracted integral converges by dominated convergence when the symbol coefficients converge as stated after (6). The same is true of the radial integral after subtraction of its logarithm. This proves the first line of (3) and its limiting assertion. Apply (3) of the uniform one-loop calculation to the constant reference ratio and use $A\asymp B$, with $A/B$ convergent under the additional hypothesis. This proves the second line and then (4).

## 5. Tests and interpretation

`soft_flux_checks.py` compares the noise addition formula with direct determinants on the actual non-flat centered kernel at one flux quantum, in the neutral and charged sectors. It checks the omission of $\rho^{-1}$ as a counterexample. Noncommuting positive matrix tests verify the one-sided completion in Section 3 and an equivalent completion using $Q^{-1}d d^*$ paired with $d^*Q^{-1}d$. The two completions give the same determinant. Mixing their scalar and vector factors fails. Another calculation compares the large-$A$ slope with a full scalar ghost. In the lattice reference model at $A=2^{20}$ the measured logarithmic slope is about $-0.177313$ against $-7/(4\pi^2)$, while the full-ghost version gives about $-0.185756$. The generator normalization is the same as in the flux calculation.

The scale in the extra logarithm is set by $A^{-1/2}$ in terminal momentum, in agreement with the [tree pole](classical.md). This is an infrared effect relative to the chosen terminal grid. The exact density need not have a Taylor expansion uniform in this parameter. The [flat toron discrepancy](toron.md) gives a separate nonperturbative contradiction to a local bounded remainder on appropriate periodic tori. Neither calculation excludes a running quadratic extraction at each step. A solution still has to control that extraction and higher-order terms in the interacting law.

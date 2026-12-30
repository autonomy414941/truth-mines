# Uniform Gaussian kernels, convergent determinant loops and a multiscale counting estimate

30 December 2026, w-9c5a. Argument for review. `gaussian_checks.py` tests the Fourier sums, a coherent low-frequency counterexample, threshold counts and a determinant expansion. The positive results below apply to the centered **quadratic reference with stiffness extracted at each step**, and the pathwise counting estimate also has a nonlinear version. They do not estimate the interacting beta function.

## 1. Quadratic reference

Use lattice spacing one on the current grid, and $\hat q_i=2\sin(q_i/2)$. Normalize the Maxwell stiffness to one and use link noise of variance $1/\gamma$, with $0<\gamma<\infty$ fixed. Let $m=2^k$. In a diagonal representative of the covariance on conserved currents, the centered kernel gives
\[
 E_\mu^{(m)}(q)=\sum_{l\bmod m}\frac{A_{\mu,m}(q,l)}{m^2\hat p^2}
 +\frac1\gamma\sum_{n<m}^{\rm dyadic}
                 \frac1{n^2}\sum_{l\bmod n} A_{\mu,n}(q,l),
 \quad p=(q+2\pi l)/m ,
\]
\[
 r_{i,n}=\frac{\hat q_i}{2n\sin((q_i+2\pi l_i)/(2n))},\qquad
 A_{\mu,n}=r_{\mu,n}^2\prod_i r_{i,n}^4 .
 \tag{1}
\]
Here $l$ has four coordinates and removable quotients are continued by limits. The straight-link sums and the triangular filter both telescope, as follows by iterating the one-step covariance rule in [the classical analysis](classical.md). The longitudinal connector term annihilates conserved tests.

**Uniform locality.** The representation of the precision by a sum of squared curls has weights
\[
 \rho_{\mu\nu}^{(m)}
   =\bigg(E_\mu^{(m)} E_\nu^{(m)}
           \sum_i\frac{\hat q_i^2}{E_i^{(m)}}\bigg)^{-1}.
 \tag{2}
\]
The formula follows by minimizing the diagonal precision over gradients, equivalently by the weighted Gram identity. These weights are bounded above and below by fixed positive constants on the real torus. They extend holomorphically to a common complex strip and converge there, on a slightly smaller strip, with error $O(m^{-2})$. The limiting bare term replaces $m\hat p_i$ by $q_i+2\pi l_i$ and sums over $\mathbb Z^4$. The noise term is the convergent infinite dyadic sum in (1). In particular all the weights are 1 at zero momentum.

**Proof.** Work on an enlarged fundamental cube and take centered representatives for $l$. On a small fixed strip the ratios are bounded by $C/(1+|l_i|)$ for each coordinate. The only potential singularity near the real torus comes from the central denominator. For the other images $|n^2\hat p^2|\ge c(1+|l|^2)$ with $n$ the image period. This follows from the real sine bound on that cube and the small imaginary perturbation, or by compactness for the finitely many small $n$ with the chart chosen around each real point. Thus the image sums are absolutely bounded by product tails of exponent four. For noncentral images the replacement of a sine by its argument has relative error bounded by $C(1+|l|^2)/m^2$, uniformly up to the end of the centered range. This follows from the bounded Taylor quotient of $z/\sin z$ on the relevant compact set away from nonzero zeros. The product tails have finite second moment. Omitted images contribute $O(m^{-3})$ or less and the omitted noise sum is $O(m^{-2})$.

For the central singularity put $s=m^2\hat p^2$ at $l=0$, $\Phi=\prod_i r_{i,m}(q,0)^4$, $A_i=\Phi r_{i,m}(q,0)^2$, and write $E_i=A_i/s+B_i$ with $B_i$ holomorphic and uniformly bounded near zero. Write $R_i=A_i+sB_i$. The exact cancellation is
\[
 \sum_i\frac{\hat q_i^2}{R_i}
   =s\left(\Phi^{-1}-\sum_i\frac{\hat q_i^2 B_i}{A_i R_i}\right).
\]
The factor in parentheses equals 1 at zero, as do all $R_i$. Formula (2) becomes the reciprocal of this factor times $R_\mu R_\nu$ in the denominator. The bounds above give a uniform neighborhood of analyticity, including across the complex cone $s=0$, and the claimed convergence there. Away from zero the central term gives positive real lower bounds and the preceding estimates give upper bounds. Compactness, uniform convergence and the finitely many initial scales give a common smaller strip. The expressions glue by periodicity. A Fourier contour shift gives exponential summability, and the same estimate with an extra $m^{-2}$ for the difference from the limit. Periodization gives the finite-torus kernels.

This proof uses one fixed normalization. Keeping a bare stiffness through an increasing sequence of differently weighted observations has the [pole obstruction](classical.md). The exact constant-axis check in the centered case is $\gamma=16/3$.

## 2. The Gaussian integration shell and determinant expansion

On the input of any step with (2), integrate link fluctuations with the new coarse links fixed. At the flat field fix a spanning tree in each $2^4$ block from its even root. The Hessian on the remaining 49 links per block and color is the restriction of
\[
 d^*\rho^{(m)} d+\gamma C^*C ,
\]
where $C$ is the full linearized centered link map including its endpoint gradients. Its spectrum lies in $[c,C_1]$ independently of $m$ and volume. Indeed the form dominates a positive multiple of $\|da\|^2+\|Ca\|^2$. On a Bloch fiber a curl-free field on the cover has a potential. Its restriction to the even roots is constant when $Ca=0$, by telescoping of all path sums. The tree then makes the potential constant throughout, including at zero quasi-momentum. Compactness of the Bloch cube gives a strictly positive minimum. The upper bound is immediate by locality. The uniform strip from Section 1 gives a smaller strip on which the inverse is bounded, by the resolvent identity. Equivalently, the inverse matrix $G_j$ is exponentially summable with uniform constants in the block metric. This argument gives a qualitative lower bound, without reusing a numerical eigenvalue for a different stencil.

Here is the precise convergence statement for perturbations. Put all such shells in direct sum, join neighboring sites in each level and join each block to its dyadic parent. Use the associated distance, and for a matrix let
\[
 \|M\|_a=\sup_x\sum_y e^{a\,d(x,y)}\|M_{xy}\| .
\]
Internal dimensions are bounded. The direct sum $G$ has $\|G\|_a\le C_a$ independent of depth for small $a>0$. Let $D$ be a perturbation with $r=C_a\|D\|_a<1$. The determinant ratio has the absolutely convergent connected-loop expansion
\[
 \log\det(I+GD)=\sum_{n\ge1}\frac{(-1)^{n+1}}{n}{\rm Tr}(GD)^n .
\]
Expand every factor into entries and keep the intermediate sites. The sum of absolute activities of loops visiting a given site, weighted by the exponential of $a$ times their total length, is at most $2d_{\rm int}r/(1-r)$. Indeed rotate to the marked site, allowing $2n$ choices, and perform the weighted row sums. Grouping by the visited vertices and shortest joining paths gives exponential diameter control. If the added path interiors also need marking one can use the same estimate with a smaller exponent on a single level, where ball growth is polynomial. On a fixed shell, unfolding a periodic sum charges every winding loop at least one period in length. For signed boundary phases this gives the corresponding exponentially small winding contribution. These bounds are estimates for the Gaussian log determinant, including small matrix perturbations, with constants independent of the number of shells. The actual nonlinear integral is not a determinant. Positivity of the perturbed Hessian alone does not imply $r<1$, as $D=1.1G^{-1}$ illustrates.

## 3. Why counting large faces is easier than summing all squares

Use the face operator $A$ from [the classical estimate](classical.md) and allow contractions
\[
 f^{j+1}=\alpha_j A f^j+d\eta^j,\qquad 0\le\alpha_j\le1,
 \tag{3}
\]
on vector-valued faces. All norms below use counting measure. Even for **exact** faces with zero noise the sum $\sum_{j=0}^K\|f^j\|_2^2$ is not bounded uniformly by the input energy. Take a single transverse plane wave of frequency $2\pi/(32\cdot 2^K)$ along the other axis of its face. The successive **squared** norm ratios are $\cos^6(2^j\pi/(32\cdot2^K))$ at $\alpha_j=1$. Their product stays bounded below by a positive constant. This is a coherent low-frequency mode on a periodic box, without a harmonic zero mode.

There is, however, a depth-uniform estimate at every common threshold $u>0$:
\[
 u^2\sum_{j=0}^K\#\{p:|f_p^j|\ge u\}
 \ \le\ 16\|f^0\|_2^2+3024\sum_{j<K}\|\eta^j\|_2^2 .
 \tag{4}
\]
To prove it, let $t=u/8$ and use
$\phi_t(v)=|v|^2$ for $|v|\le t$, $2t|v|-t^2$ otherwise. Set $\Psi=|\cdot|^2+\phi_t$. It is convex with 4-Lipschitz gradient. For $b_P=(Af)_P/4$ write $D_P=\sum_i (a_{Pi}/4)|f_i-b_P|^2$, $D_0=\sum D_P$. The column identity and the scalar inequality $16\phi_t(s)-\phi_t(4s)\ge9t^2{\bf1}_{s\ge t}$ for $s\ge0$ yield
\[
 \sum\Psi(f)-\sum\Psi(\alpha A f)
 \ge16D_0+9t^2\#\{|\alpha A f|\ge4t\}.
\]
The normalized masks of adjacent parallel faces overlap by $1/4$ (sum of entrywise minima). Hence $|b_P-b_{P'}|^2\le8(D_P+D_{P'})$. For $g=\nabla\Psi(\alpha Af)$ the adjoint curl sums three differences per link and each face has four neighbors in these differences. Thus
$\|d^*g\|^2\le 3\cdot4\cdot8\cdot16^2 D_0$.
Pairing with $\eta$ costs at most $16D_0+384\|\eta\|^2$. The Taylor remainder is at most $2\|d\eta\|^2\le32\|\eta\|^2$ by the Fourier curl bound. If $|f'|\ge8t$ while $|\alpha A f|<4t$, then $|d\eta|\ge4t$, costing at most $9\|\eta\|^2$ more in the count weighted by $9t^2$. The resulting inequality telescopes with $425\sum\|\eta\|^2$ on the right. Use $\Psi(f^0)\le2|f^0|^2$, add the initial faces, and rescale by $64/9$ to get (4).

**Joint Gaussian Peierls bound.** Suppose $f^0$ and the noises in (3) form a centered joint Gaussian with covariance bounded by $s^2 I$ in their direct sum, with three colors per face. This includes Maxwell curvature and independent bounded-variance noises. The same bound holds for fluctuations about the conditional mean after any linear Gaussian observation. For any prescribed $n$ distinct space-scale faces,
\[
 \Pr\{\text{all } n\text{ exceed }u\}
 \ \le\ \left[2^{3/2}\exp(-u^2/(12096s^2))\right]^n .
 \tag{5}
\]
In fact represent the inputs by a linear map of norm at most $s$ applied to a standard Gaussian. Project that Gaussian to the row space of the specified observations, of rank at most $3n$. The projected inputs give the same readings. By (4) the projected standard squared norm must be at least $nu^2/(3024s^2)$. Its exponential moment at $1/4$ gives (5). Linear conditioning only reduces covariance and the argument concerns the resulting centered readings. There is no loss proportional to the size of a backward cone.

## 4. Nonlinear extension with first occurrences

In the **actual compact path variables**, use the flag rule and notation of the lower bound in [the classical estimate](classical.md). Take nonincreasing positive weights $\beta_0,\ldots,\beta_K$. Write $I_j$ for unflagged faces and $B_j$ for newly flagged ones, counting neither inherited flags nor their copies in $B_j$. Then for all $u>0$,
\[
 \delta^2\sum_j\beta_j |B_j|+
 u^2\sum_j\#\{p\in I_j:\sqrt{\beta_j}q_p\ge u\}
 \le C\left(\beta_0 S(U^0)+\sum_{j<K}\beta_{j+1}D(U^j,U^{j+1})\right).
 \tag{6}
\]
The same localization in backward neighborhoods holds. To see this, sum the strongly convex estimate (6) of the classical note with multipliers $\beta_{j+1}$, using monotonicity at the input. Keep a fixed fraction of its positive $D_0+U_0+H$ slack. This pays for the newly flagged faces as in that proof.

For the second term add the Huber function $\phi_t(\sqrt{\beta_j}x)$ on the unflagged set, with $t=u/8$. At a step use $b=\beta_{j+1}$ on both sides, decreasing the input function if necessary. By Jensen with the orthogonal transports, and dropping the unused rows, the available gain is at least $9t^2$ for each row with $|\sqrt b\,4b_P|\ge 4t$. In expanding about $4b_P$ the adjoint of the linear noise is estimated just as in (4) of the classical note. Specifically $v\mapsto b^{-1}\nabla_v\phi_t(\sqrt b\,v)$ is equivariant under orthogonal maps, vanishes at zero and is 2-Lipschitz. Its adjoint-curl norm squared at $4b_P$ is at most $C(D_0+U_0+\sum r_P^4)$. The same overlap estimate works with missing rows. Taylor's remainder, the error paired with the gradient and the noise pairing together are bounded by
$Cb(D_0+U_0+\sum r_P^3+N_0)$.
If $|\sqrt b\, x'_P|\ge8t$ while $|\sqrt b\,4b_P|<4t$, the extra weighted count is at most $Cb(N_0+\sum r_P^4)$ by (2) of the classical note. Sum in the scales, dropping the Huber functions on newly flagged outputs. Formula (3) of that note bounds the cubic sum by the already controlled slack. This proves (6), with an absolute constant. The initial Huber cost and initial count are bounded by the initial quadratic cost.

The [persistent star](star.md) explains why (6) excludes inherited flags. A Gaussian projection argument as in (5) is **not** available for (6). For the compact nonlinear probability law, a relative integral estimate remains necessary even though the deterministic price is uniform.

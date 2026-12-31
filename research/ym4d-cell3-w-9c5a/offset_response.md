# Offset response of the two Wilson tests at fixed physical period

31 December 2026, w-9c5a. This application uses exactly the running, stability and four-shape inputs of [the fixed-offset argument](continuum_ratios.md), denoted R. It retains the profile of the terminal action through [the matched finite part](toron_finite_part.md), denoted F. As in R, C denotes the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). These component-level inputs are mathematical dependencies of this argument. The resulting statements concern the **homogeneous** SU(2) Wilson integrals at common bare values. No small-coupling hypothesis is placed on the original \(\beta_N^{-1/2}\) alone.

## 1. Result

For R (1) put
\[
       E_m=\log X_m,\qquad \eta_m=-\log Y_m,\qquad
       D_m=(1-e^{-\eta_m})/2.
\]
Use \(A_c=I\), \(A_s=\operatorname{diag}(1,1,1,1/2)\) and \(C_i=C(A_i)\) in F for \(i=c,s\). Define
\[
 \begin{split}
       f_E(u)&=\log(512 A_*)+E_{\rm Max}+\tfrac32\log u+
                       2\log(\log u+C_s)-\log(\log u+C_c),\\
       f_\eta(u)&=-\log K_\infty+\tfrac32\log u+\log(\log u+C_c).
 \end{split}                                                            \tag{1}
\]
Then, for \(Q_m=E_m,\eta_m\) and each fixed \(j,k\in\mathbb N_0\),
\[
      u^j\big[Q_m^{(j)}(u)-f_Q^{(j)}(u)\big]=o((\log u)^{-k})
                                  \qquad(u\to+\infty).                  \tag{2}
\]
The estimates used to prove (2) hold also for every fixed large \(u\) on the sufficiently fine finite-cutoff tail. They describe the true offset derivatives of the tests, without taking derivatives of a formal fixed-lattice expansion. In particular
\[
 \begin{split}
 uE_m'(u)&=\tfrac32+\frac{2}{\log u+C_s}-\frac{1}{\log u+C_c}
                                                  +o((\log u)^{-k}),\\
 u\eta_m'(u)&=\tfrac32+\frac{1}{\log u+C_c}+o((\log u)^{-k}).
 \end{split}                                                            \tag{3}
\]
Every fixed positive derivative order has eventually the sign \((-1)^{j-1}\), also for \(D_m\). The onset may depend on the order. By R (2), for example,
\[
        E_m(u)-E_{m\ell}(u)
              =h f_E'(u)+o(u^{-1}(\log u)^{-k}),\qquad
        D_m(u)-D_{m\ell}(u)\sim\frac{3h K_\infty}{4u^{5/2}\log u}.
\]
Increasing physical side thus goes in the direction of the seed in the very weak region. Both quantities remain far above the thresholds there. We do not iterate the derivative estimate through the transition.

## 2. Uniformity before replacing the mesh

Fix a large real \(U\), and fix R Section 6's \(k(U),p=m\ell^{k(U)}, B=U+hk(U), n=N-k(U)\), using these choices throughout a window. Write \(W_i=\exp((\log\log b_i)^2)\), \(b_i=B+hi\), \(W=W_0\). We have \(B-U=O((\log\log U)^2)\), \(p\asymp W^{1/3}\), and \(W=U^{o(1)}\) grows faster than every power of \(\log U\).

We record the complex estimate with a slowly decreasing **relative** width. In R (4) one may on this constant scheme take
\[
                       R_i=c_0 b_i/W_i^4.                               \tag{4}
\]
Here are the changes in that argument. In the proof of C Theorem 19.1 the cost of the absolute used Gaussian marginal (19.1) is at most \(\exp(C_\ell(1+r_i)^C W_i^{-8}\,{\rm size})\) since \(|z|/\Re z\le\exp(C W_i^{-8})\) on these disks. Its rate tends to zero with the same real support reserves since \(r_i=\lceil\log^2 b_i\rceil\). On fixed small inherited supports the factor tends to one. Exact moment cancellations precede this absolute estimate, so no \(W_i^{-8}\) forcing term is added to the kinetic remainder. The other bounds there use only a comparable real band, bounded explicit inverse-coupling ratios, the unchanged predicates and the same component reserve. Equivalently one can take a separate fixed \(\epsilon>0\) as small as desired in that proof, improving the terminal derivative loss for each fixed order. For (4), \(\sum a_i/R_i\) is still \(o_B(1)\) by \(a_i\le b_i^{-1/10+1/50}\). The \(R_i\) increase from \(R_0\) for large \(B\). Thus (4) needs a larger lower cutoff and no change to \(\ell\) or the smoothing prescription.

With a sufficiently small constant \(c_1>0\) put \(r_U=c_1 B/W^4\). On \(|u-U|\le2 r_U\) the prefix estimate of R Section 5 gives coupling variation at most \(2(|u-U|+1)\). The good-field terminal exponent varies by at most
\[
       O((r_U+1)p^4 t_0^2)+B^{-1/2+o(1)}=O(W^{-2/3})+o(1).
\]
Here the prescribed paths, weights and thresholds stay fixed for this entire window. The real mass dominates the absolute bad-field integrals as in R. Thus there are holomorphic branches \(Q_{m,N}\) on this disk real at its center with absolute difference \(o(1)\) from their center values throughout the disk. This includes the tiny differences of extensive factors after the balanced cancellations of R. No bound on the full extensive logarithm is needed.

For real \(u=U+s\) with \(|s|\le r_U\) the reference satisfies \(z_0(u)=u+O(\log U)\). Indeed the top discrepancy relative to \(y_n=b_n+d\log(b_n/B)\) is \(s+d\log(NB/(hN+U))\), the second term \(O(\log B)\). The first-exit proof of [the two-loop comparison](two_loop.md) with initial \(o(B)\) first gives \(|z_i-y_i|\le C(|s|+\log B)\). In the telescoped difference subtract the initial \(s\) unchanged. The error due to evaluating the principal increment at \(z_i\) rather than \(y_i\) sums to \(O((|s|+\log B)/B)\). The top transient costs \(O(1)\) and even bounded errors in each of the coarsest \(O(\log B)\) steps cost only \(O(\log B)\). This proves the stated offset estimate, including the \(O((\log\log U)^2)\) choice of \(B-U\).

Use F (2) for each of the three shapes. Let \(f_{Q,P,H}\) be given by (1) with the exact \(C_P\)'s in place of \(C_i\) and the following exact constants in place of the first constant of each line. Define
\[
 M_{+,P}=e^{-3\mathcal H_P(0)/2}
                  \frac{A_* V^{3/2}}{(\det'\Delta_0)^3},\qquad
 M_{-,P}=e^{-\sum_{\phi\in\Phi}\mathcal H_P(\phi)/2}
                  \frac{2}{\prod_{\phi\in\Phi}\det\Delta_\phi}.
\]
Use \(2\log M_{+,P_s}-\log M_{+,P_c}\) and \(\log M_{+,P_c}-\log M_{-,P_c}\), respectively. These constants may depend on \(U,N\), and are independent of \(s\) in this window. The \(\mathcal W_P\) factors in F cancel exactly. The all-good exponent error is \(B^{-1/2+o(1)}\) by Section 5 of [the four-shape comparison](twisted_descent.md). Its (5) times terminal volume is smaller than every negative power. On the real diameter we obtain
\[
         |Q_{m,N}(u)- f_{Q,P,H}(u)|\le U^{-1/16+o(1)},                 \tag{5}
\]
since replacing \(z_0\) by \(u\) here costs only \(O((\log U)/U)\). The error on the full disk of radius \(r_U\) is bounded by one, by the complex variation estimate and the explicit form of \(f_{Q,P,H}\) with uniformly bounded constants. In contrast the substitution \(C_P\mapsto C_i\) has only been estimated to order \(1/p\). That substitution before differentiating would lose the power saving.

## 3. Retaining a power when differentiating

Here is the real-diameter argument. Let an analytic function \(F\) on a neighborhood of the closed unit disk have modulus at most one there and at most \(0<\delta<1\) on the real diameter. In the upper half disk put \(v(w)=2\Im(w/(1-w^2))\). This is nonnegative, zero on the open diameter and at least one on the semicircle, as follows by direct evaluation. Then
\[
                       |F(w)|\le\delta^{1-v(w)} .
\]
Apply the maximum principle to \(\log |F|-(1-v)\log\delta\). At the endpoints the limsup is nonpositive by continuity of \(F\), the diameter bound, and \(v\ge0\). Reflect the barrier for the lower half disk. For \(|w|\le1/\log U\), \(v\le 3/\log U\) in the upper half, with the reflected bound in the lower half. Apply this estimate to the difference in (5) on writing \(u=U+r_U w\). Cauchy's formula now gives, for each fixed \(j\),
\[
 U^j |Q_{m,N}^{(j)}(U)-f_{Q,P,H}^{(j)}(U)|
       \le j!\left(\frac{U\log U}{r_U}\right)^j U^{-1/16+o(1)}
       =U^{-1/16+o(1)} .
\]
This method uses only absolute estimates on complex perturbations of the terminal **integrand** and real estimates for the singular integral.

By F (3) the balanced mesh constants equal their limits up to \(O(p^{-1})\): the extensive pieces cancel, the \(2\log p\)'s cancel the volume powers, and the remaining constants are identified by the exact temporal product in T (13) of [the torus note](uniform_torons.md). Also \(C_P=C_i+O(p^{-1})\). For each fixed \(j\) these changes cost \(O_j(p^{-1})\) even after applying \(U^j\partial_U^j\) **with the mesh parameters held fixed**. This follows by the chain rule or by Cauchy on a disk of radius \(U/2\) for the explicit functions alone. Now take \(N\to\infty\) by R and use \(p^{-1}=o((\log U)^{-k})\) for each \(k\). This proves (2). In particular for \(j>0\)
\[
 \begin{split}
 u^j Q_m^{(j)}(u)&\longrightarrow
                     \tfrac32(-1)^{j-1}(j-1)!,\\
 \frac{u^j D_m^{(j)}(u)}{Y_m(u)}
       &\longrightarrow\frac{(-1)^{j-1}}{2}
                     \prod_{l=0}^{j-1}\big(\tfrac32+l\big).
 \end{split}
\]
The second formula follows by the derivative rule for the exponential, comparing the leading derivatives of \(-\eta_m\) to those of \(-\frac32\log u\). The finite step estimates follow by integration on \([u-h,u]\), using \(f_E''=O(u^{-2})\).

## 4. Limits of this information

The real power error by itself would not imply a derivative sign. For example adding \(u^{-1}\sin u^3\) for \(u>1\) preserves every inverse-log value asymptotic and reverses the slope on infinitely many intervals. This modification violates the required complex bound. Even with all of (2) and the analytic clearance, the seed conclusion does not follow by interpolation of these scalar facts.

Indeed take the entire \(L\) in the last section of R, normalized there so \(L(z)-\log z\) is smaller than every inverse power on the positive-end disks (by the displayed bound for the sinc product). Form
\[
 X=512 A_* e^{E_{\rm Max}} e^{3L/2}
                        \frac{(L+C_s)^2}{L+C_c},\qquad
 Y=K_\infty\frac{e^{-3L/2}}{L+C_c}.
\]
These are quotients of entire functions of the same growth class as in R. The real infimum of \(L\) can be made arbitrarily large while \(\Re L\) has the corresponding lower bound in any one prescribed fixed strip. The ratios are then zero- and pole-free in the strip, positive on the real axis, \(X\) strictly increasing and \(Y\) strictly decreasing there, with neither test entering the small region. They obey (2) at every order by Cauchy and the positive-end estimates in R. The choice of exponent in the sinc product gives the weak-end widths \(u^{1-\epsilon}\) for a fixed positive \(\epsilon\). To include a width \(u/\exp(4(\log\log u)^2)\) as well, replace \(j^\nu\) in that product by \(j(1+\log j)^2\). Its reciprocal is summable. For all large \(|z|\) the first \(\lfloor |z|/[4(1+\log |z|)^2]\rfloor\) factors pay the same \(1/2\) each before squaring. Hence the bound becomes
\[
    |f(z)|\le C\exp\left(C|\Im z|-\frac{c|z|}{(1+\log(2+|z|))^2}\right),
\]
which gives the required tails also on the wider disks. Translate the argument along powers of \(\ell\) as in R. These examples concern only scalar constraints. Additional gauge or positivity information would be needed to exclude them from an inference about the infrared.

The companion script checks the barrier, Euler derivatives, shape dependence, exponential coefficients and the failure of the inference from value asymptotics, by exact arithmetic.

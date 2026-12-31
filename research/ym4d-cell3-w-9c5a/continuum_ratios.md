# Fixed bare offset and cutoff limits of physical torus ratios

31 December 2026, w-9c5a. Argument for review. This note uses the local-input estimates identified in [the four-shape descent](twisted_descent.md), [the real two-loop comparison](two_loop.md), and C Sections 17–19, where C is the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). I state the additional stability inputs below. The object whose convergence is in question is an **unnormalized** partition ratio at a common exact bare value. Fixing the effective coupling separately on each torus would not give this.

## 1. Statement and physical units

Use SU(2) fundamental, \(c=11/(3\pi^2)\), \(d=51c/121\), a sufficiently large fixed odd power-of-three block factor \(\ell\), \(h=c\log\ell\), and one fixed smoothing index meeting the finite demands of the preceding notes. Fix an integer \(m\) divisible by eight. For \(N\ge1\) and offset \(u\) put
\[
             L_N=m\ell^N,\quad \beta_N(u)=hN+d\log N+u .
\]
Let \(Z_N^0,Z_N^1,Z_N^-,Z_N^{1,-}\) be the ordinary cube, half-time ordinary, cube with a single \(14\) twist and half-time with that twist respectively, at this common coupling. With the stated inputs the following functions have limits locally uniformly in a complex neighborhood of each compact real interval:
\[
              X_{m,N}=(Z_N^1)^2/Z_N^0,\quad
              Y_{m,N}=Z_N^-/Z_N^0,\quad
              Y^1_{m,N}=Z_N^{1,-}/Z_N^1 .                              \tag{1}
\]
The limits are positive on the real line, real analytic there and meromorphic on the complex plane. This claim of meromorphic extension permits poles away from the real axis and makes no common zero-free strip assertion as \(\Re u\to-\infty\). Derivatives converge at real \(u\). The same result holds for finite lists with fixed comparable side multipliers obeying the period rules and the same permitted twists, for ratios whose numerator and denominator volumes balance. The real result does not need a complex version of the whole target comparison, only the ordinary real comparison and the stability bounds on the reference maps.

Denote any limit in (1) by \(F_m(u)\). We have
\[
 F_{m\ell}(u)=F_m(u-h),\qquad
 X_m(u)\sim 2^9 A_* e^{E_{\rm Max}} u^{3/2}\log u,\quad
 Y_m(u)\sim K_\infty u^{-3/2}/\log u\quad(u\to+\infty),                 \tag{2}
\]
with \(A_*, E_{\rm Max}\) and \(K_\infty\) from (13) of [the uniform torus integral](uniform_torons.md). The index \(m\) need not be taken to infinity for (2). For \(a_N=r/L_N\) and the exact bare formula \(c\log(1/a_N)+d\log\log(1/a_N)-C_*\) use
\[
                  u=c\log(m/r)+d\log\log\ell-C_*                       \tag{3}
\]
since the discrepancy tends to zero. Thus both the step-scale identity and the meaning of fixed physical scale are literal. The argument does not identify arbitrary arithmetic choices of \(m\) or establish all-scheme universality.

## 2. Moving the reference level

Take a compact offset disk \(|u|\le U\). Choose a **fixed** large integer \(k\), put \(B=hk\), and in the calculation discard the last \(k\) possible blocking steps by taking a terminal side \(p=m\ell^k\), depth \(n=N-k\) and scales \(b_i=B+hi\), \(0\le i\le n\). We use \(N>k\) throughout. The bare value is now
\[
       \beta_N(u)= b_n+d\log(b_n/B)+u+d\log k.
\]
For real offsets the initial discrepancy \(U+|d|\log k=o(B)\) is allowed in the real comparison. The chosen \(p\) may be enormous but fixed. The lower period bound \(p/2\ge q(B)\) holds. In the four-shape comparison take **the actual** \(p\) here and \(n_i=p\ell^i/2\) in its support cut and \(T_i\). The proof through (5) of that note only uses a lower period bound. The extra upper restriction \(p^4\log B=o(W_0^2)\) for the sharp Laplace theorem is deliberately not used for the convergence argument. For this part, constants at the last fixed volume can depend arbitrarily on \(p,B\).

## 3. Ordinary fixed-level convergence without shooting

Here is the stability input used in addition to the cited real comparison. It is the fixed-demand part of C Assumptions 17.3, Proposition 18.2, Lemma 18.4 and the proof of Theorem 19.1. Use
\[
 x_{i-1}=F_i^n(z_i,x_i),\qquad
 z_{i-1}=z_i+\alpha_i^n+e_i^n(z_i,x_i)
\]
on the **ordinary cube** with \(x_i\) the pair of normalized regular and forced lists. The \(\alpha_i^n\) do not depend on the state arguments. At fixed \(i\) the prescribed kernels converge with their working reserves, the scalar \(\alpha_i^n\) converges and the maps converge on fixed real band inputs in the common-list norms. On the normalized complex input unit ball and complex coupling disks of radius \(R_i=c_0 b_i^{1-\epsilon}\), \(0<\epsilon<1/10\), about interior band values, one has
\[
      \|F_i^n\|\le1/4,\qquad |e_i^n|\le a_i,\qquad
                  \sum_{i\ge1} a_i/R_i<1/10 .                          \tag{4}
\]
Here \(a_i\) denotes an estimate in this display, unrelated to the bare spacing in (3). The stated choices require only the fixed level types being used: the bound in C Remark 17.5 is summable at fixed \(\ell\) with \(\epsilon+\eta<1/10\). The coefficient convergence at a fixed order on a constant chain is by the same-history contraction of the linear and stationary inputs, with common width reserves. In the fixed-input argument of C Lemma 18.4 the only time the top is involved is through these converging kernels. In particular no assumption about convergence of a terminal scalar is included. The full-sequence conclusion of C Theorem 17.4 itself prescribes a common value at level zero; we need a different boundary condition.

For real \(u\), the comparison through order four gives more than boundedness. Let
\[
 y_i=b_i+d\log(b_i/B),\qquad
 A_j \text{ the order-zero inverse-coupling increment at age }j .
\]
Then \(A_j+h=O(e^{-\delta j})\) and the inverse-coupling increment at order \(1/z_i\) differs from \(-hd\) by \(O(e^{-\delta j})\), by the same constant-chain estimates as in the two-loop note. Put \(C_{\rm top}=\sum_{j\ge0}(A_j+h)\). For each sufficiently large \(i\), uniformly in \(n\ge i\),
\[
 z_i^n-y_i=u+d\log k+C_{\rm top}
                   +O_{B,U}(b_i^{-\delta'}+ e^{-\delta'(n-i)})          \tag{5}
\]
for some \(\delta'>0\). In fact, sum the increment differences from \(n\) to \(i\). The top transient is the partial sum of \(A_j+h\). Its missing tail has the stated exponential bound; the transient in the next coefficient costs \(O(1/b_i)\). By the real comparison \(z_l^n-y_l=O_{B,U}(1)\), so replacing \(1/z_l^n\) by \(1/b_l\) costs at most \(C_{B,U}(1+\log b_l)/b_l^2\). The remaining errors are \(O(b_l^{-1-\delta})\). This proves (5), using only levels above the finite-period calibration cutoff. The constant in the bare offset therefore cannot in general be read by setting the transient to zero.

Extract from any subsequence a further subsequence on which every fixed-level \(z_i^n\) converges, by the bands. On this extraction \(x_i^n\) converges strongly. Indeed Cauchy's estimate in \(x\) gives Lipschitz constant \(1/3\) on the \(1/4\)-ball. Holding the couplings fixed and starting at \(i+l\) with zero changes the output by at most \(3^{-l}/4\). Each such finite composition converges by fixed-input convergence, Cauchy estimates in both arguments and the converging couplings. Now send \(l\to\infty\). This part agrees with the compactness argument of C Theorem 17.4.

Compare any two resulting solutions on the infinite chain, and let \(D=\sup_i |z_i-z'_i|\). It is finite and the difference tends to zero at infinity by (5). Cauchy as before gives
\[
 \|x_i-x'_i\|\le \sum_{l>i}3^{-(l-i-1)}D/(4R_l)
                      \le 3D/(8R_i).
\]
Now telescope the kinetic difference **from infinity**. The inhomogeneous \(\alpha_i\)'s cancel. The Lipschitz constants on \(e_i\) are \(4a_i/3\) and \(a_i/R_i\) in the two arguments. Therefore
\[
                D\le \frac32 D\sum_{i\ge1} a_i/R_i < \tfrac3{20}D
                     \quad\text{if }D>0.
\]
This proves uniqueness and full convergence at every fixed level, for the actual imposed bare offsets. Convergence of the ordinary scalar-free integral \(I_i^{\rm ref}\) at each such level follows from convergence in the fixed-list norms: at fixed period the absolute total of the weights is bounded by the hit bound times the number of sites, and the gas sum and its differences are bounded by the corresponding exponential series. The base and prescribed path terms converge in the same manner with the hard predicates fixed. These positive real integrals have positive lower bounds independent of \(N\) at fixed level: restrict to a sufficiently small Haar patch near identity, with no flags. The same lower-bound argument uses a flat signed field at a twist.

## 4. Fixed-level substitutes for the other tori

Use the error representation (1) of [the four-shape descent](twisted_descent.md). For a target shape \(s\) let \(V_s\) be its terminal site count, and put
\[
                 G^s_N=Z_N^s e^{-V_s v_0^{\rm ref}}.
\]
The exponent \(v_0^{\rm ref}\) need not converge. For a fixed intermediate level \(j\) take the reference short lists there, lifted as in that note, with their prescribed data and coupling. Denote the integral of those data **without** the extensive factor on the target by \(\widetilde I_j^s\). It is a finite-volume integral, potentially with a very large number of variables. Then for real offsets
\[
 \left|G^s_N-
     \left(\frac{I_0^{\rm ref}}{I_j^{\rm ref}}\right)^{V_s/V_{\rm ref}}
                \widetilde I_j^s\right|
       \le C_{B,p} e^{-c T_j},\qquad j\le n.                            \tag{6}
\]
Here \(V_{\rm ref}=p^4\); constants may depend on the compact real interval. This estimate holds also for the reference itself by the same short truncation.

To prove (6), replace at \(j\) the true extra lists by zero and the scalar by the reference scalar at \(j\). The change in the log scalar at the full target volume there costs
\[
     V_s\sum_{i>j}\ell^{4(i-1)} e^{-c' T_{i-1}}
                   \le C_p e^{-c''T_j}
\]
by the same geometric estimate as in the four-shape comparison. Propagate the two representations with the same normalized Markov kernels through the remaining steps. In (4) of that comparison the Lipschitz estimate **for the difference between these two copies** has no new inhomogeneous term. To see this, always use the same short reference raw list and the same reference reset, leaving the entire change of the perturbed raw list as extra terms. The new additions, determinant, short affine subtractions and imported scalar are identical. Only the changes of the pre-normalization input terms and the subsequent forced mergers remain. Their disk and absolute rescaling estimates apply about either tiny list, with union labels chosen before taking the difference. Thus only a factor at most \(\exp(C A_i)\) is paid at step \(i\). Both copies stay in the admitted comparison domain by (4) there. The remaining cost is at most
\[
                  \exp\left(-c'T_j+C\sum_{i=1}^j A_i\right)
                         \le C_B e^{-cT_j},
\]
since \(T_j\) grows geometrically and \(A_i\) subpolynomially in \(b_i\). At the **fixed terminal period** the scalar-free integral is Lipschitz in the extra lists with a finite \(C_{B,p}\), by the absolute gas estimate just used. Multiplying by the bounded relative scalar gives the claimed error. Finally the scalar in the substitute is exact because
\[
     \exp\left(V_{\rm ref}(\ell^{4j}v_j^{\rm ref}-v_0^{\rm ref})\right)
                       =I_0^{\rm ref}/I_j^{\rm ref}.
\]
One cannot use the Lipschitz bound on the full integral directly at \(j\): a loss \(\exp(C V_s\ell^{4j})\) there could overwhelm the small list error.

At fixed \(j\) all factors in the substitute converge by Section 3 and the common lifts at a fixed cutoff, even in the presence of winding paths in the prescribed data. The reference masses in the denominator are bounded away from zero. Sending \(j\to\infty\) in (6) proves real convergence of each \(G^s_N\). Real terminal lower bounds at each fixed \(p,B\), together with (5) of the four-shape comparison, make these limiting values positive. This proves real convergence of (1) without assuming convergence of any twisted trajectory or the unnormalized extensive free energy.

## 5. Complex offsets and meromorphic continuation

Here one uses also the contour bounds in the proof of C Theorem 19.1, with the raw comparison of the four-shape note. Increase \(k\) for the disk \(|u|\le U\). On the ordinary reference the whole trajectory then stays in the disks of **half** radius around the real trajectory at \(u=0\). We give the argument since the disks are local to each step.

At startup the dependence on the bare offset is holomorphic with the thresholds fixed. Indeed in C Lemma 16.1 the compulsory positive lower cost on a large plaquette is used inside its exponential; take the real part of the coupling there. The other changes are finite powers of the coupling in the bounds for (16.4) and the small attachment exponentials, with absolute estimates on every label as in the real proof. Thus the stronger regular and forced estimates preceding the real startup conclusion in C Section 19 still give the \(1/4\)-ball throughout the offset disk. No derivatives of a hard test are taken. The same reasoning applies to the signed startup on the local lifts of the other tori.

Let \(D\) be the maximum coupling difference on a computed prefix compared with \(u=0\). The startup interaction difference is at most \(1/2\). On the half disks Cauchy's bounds are \(1/3,1/(2R_i)\) for \(F_i^n\), \(4a_i/3,2a_i/R_i\) for \(e_i^n\), in interaction and coupling variables respectively. Consequently on that prefix
\[
 \Delta x_i\le \tfrac12 3^{-(n-i)}+\tfrac{3D}{4R_i},\qquad
 D\le U+\sup_i a_i+3D\sum_i a_i/R_i .
\]
For the last inequality take the largest difference including the last output; only earlier inputs need the disk bound. Thus \(D\le2(U+\sup a_i)\). In C Section 19 one can take \(a_i\le b_i^{-1/10+\nu}\) with \(\nu=1/50\). Taking \(R_1\) and \(R_0\) larger than \(5(U+1)\) rules out a first exit. This works simultaneously for every \(u\) in the disk.

The extensive scalar is taken holomorphically on this disk. The one-link normalizer, the scale powers, and the fixed Gaussian determinant in C (11.3) are nonzero: for the one-link integral use the uniform one-chart expansion at the start of C Section 19. The other terms in the scalar are additive analytic extractions on the fixed lists. This does not require a logarithm of \(Z_N^s\). In the target raw comparison integrate Gaussian marginals on real coordinates as in C (19.1). The absolute-value loss is \((|z|/\Re z)^{d'/2}\) **on the used marginal of dimension \(d'\)**, paid by the fixed constituent support reserves, also for the twisted orthogonal frames. All hard tests, charts and transition matrices are fixed and the real-part seed bound is the same. The other operations of Sections 3–4 of the four-shape note use the same absolute estimates, complex-linear algebraic subtractions and Cauchy in the optional perturbation parameter. Thus (4)–(5) of that note hold with the same type of bound, also on this disk. The integrated representation agrees with the analytic continuation of the original integral, either by its step identities or by equality for real offsets. It follows that the finitely many \(G_N^s\) are holomorphic with a bound \(C_{B,p,U}\) independent of \(N\). Indeed the remaining scalar difference is bounded and the fixed-volume terminal integrals have bounded absolute exponent and gas sums.

Apply the bounded holomorphic normal-family theorem to \(G_N^s\). Every subsequential limit is the same by Section 4 on the real interval and the identity theorem. Thus these functions converge locally uniformly in the disk. Their limits are positive at real points and are not identically zero. Balanced ratios of these limits agree on the overlaps of different disk choices, by matching the same original ratios at real offsets. Hence (1) extends meromorphically to the plane. On any compact real interval the finitely many limiting denominators have a strictly positive minimum. They and the sufficiently late normalized denominators have no zeros on a common complex neighborhood of that interval. Cauchy's formula gives the convergence of all fixed derivatives there on smaller neighborhoods. This argument does not assert convergence of the original unbalanced extensive factors or convergence of a quotient at a common complex zero of numerator and denominator.

For example a fixed real interval in \(u\) has a fixed Fisher-zero clearance in these coordinates for each of the four original integrals and all sufficiently large \(N\). This is only a statement about the moving window \(hN+d\log N+O(1)\). It supplies no fixed-width passage from strong coupling to the window.

## 6. Scale identity, weak end and the seed test

Replacing \(m\) by \(m\ell\) at depth \(N\) is the original lattice at depth \(N+1\) with offset \(u-h+d\log(N/(N+1))\). Local uniform convergence proves the first identity in (2). For (3), the exact offset error is \(d\log(1+\log(m/r)/(N\log\ell))\), which vanishes. The same conclusion holds for any vanishing additive error in the bare coupling.

To prove the asymptotics in (2), take \(u\) large positive and make a different choice of terminal level. Take \(k=k(u)\) the least nonnegative integer with \(p=m\ell^k\ge 4\exp((\log\log u)^2/3)\), and now take \(B=u+hk\). Then \(p\asymp W_0^{1/3}\), \(p^4\log B=o(W_0^2)\), and \(p/2\ge q(B)\) for \(u\) large. The discrepancy at the start of the comparison with \(b_n+d\log(b_n/B)\) is
\[
                       d\log\frac{NB}{hN+u}.
\]
At fixed \(u\) this tends to \(d\log(B/h)\). It is \(O(1+\log B)\) for \(N\) sufficiently large, which gives \(z_0=B+O(1+\log B)\sim u\). Equations (5) of the four-shape comparison and (13) of the torus calculation now give (2), since for each such fixed \(u\) the limiting ratios are those of the same bare sequence. The order of limits is \(N\to\infty\), then \(u\to+\infty\). No convergence rate in \(N\) uniform in all \(u\) is required here.

In fact the weak end has a growing zero-free neighborhood for (1). At this last choice of levels allow a complex change \(v\) of the offset with \(|v|\le c_2 B^{1-\epsilon}\), for small enough fixed \(c_2\). The same prefix bounds about the real path give \(|z_0(u+v)-z_0(u)|\le 2(|v|+1)\). On the terminal all-good set the change of the principal exponent is at most \(C(|v|+1)p^4 t_0^2=o(1)\), since the metric and rows are independent of the offset for fixed levels. The total correction exponent is \(B^{-1/2+o(1)}\) in absolute value there. Off the good set both densities have modulus at most \(e^{-c'W_0^2}\), negligible compared with the real mass \(\ge\exp(-C p^4\log B)\). Thus for the scalar-free terminal integrals, uniformly on this disk, \(I_s(u+v)/I_s(u)=1+o(1)\). The small scalar discrepancies from the reference remain negligible, by the complex version of the same descent bounds. In particular the original finite integrals have no zeros on these disks on the sufficiently fine tail, and each limit ratio is \(1+o(1)\) times its value at \(u\) there. For the limiting assertion one can pass by normal families on slightly smaller disks, using the agreement at real offsets. This is a clearance at the **positive** end of the offset variable.

For clarity define the limiting center probability \(D_m(u)=(1-Y_m(u))/2\) and the limiting half-time entropy \(E_m(u)=\log X_m(u)\). At every finite real offset the estimates are sufficient to pass strict inequalities in either direction with margin. For example a strict \(D_m(u)<0.01981\) at one point supplies a real physical-scale seed for all sufficiently large \(N\) via (3). The two-box ratio \(2\log Z(L,2L,2L,2L)-\log Z((2L)^4)\) instead uses \(E_{2m}(u)\) at the **same** bare offset. Its threshold in the question is \(0.0231257\). This is a distinct test. Equality with a threshold in the limit alone need not give a strict finite-cutoff inequality.

Equation (2) places both quantities above the desired small thresholds for sufficiently large positive \(u\). They are nonconstant, so threshold equalities are isolated on every bounded interval by analyticity. This does not show they occur anywhere. In particular, positivity, a real analytic scale law, a growing zero-free neighborhood at the weak end, and the two leading asymptotics alone do not force a crossing. The following elementary obstruction is useful.

In fact one can add real monotonicity, clearance in an arbitrarily prescribed **fixed** strip, and a moderate complex growth condition to this foil. Choose \(1<\nu<1/(1-\epsilon)\). Write \({\rm sinc}\,w=\sin(w)/w\), with value one at zero. Put
\[
 f(z)=\prod_{j=1}^\infty {\rm sinc}(z/j^\nu)^2,\qquad
 g(z)=\frac{\int_0^z f(w)\,dw}{\int_0^\infty f(w)\,dw},\qquad
 H(z)=\int_0^z\frac{(1+g(w))g(w)}{2w}\,dw .
\]
These are entire, the apparent singularity at zero being removable. Indeed the product converges normally by the quadratic Taylor error, and \(|{\rm sinc}\,w|\le e^{|\Im w|}\min(1,1/|w|)\) by the integral and exponential representations. Each of the first \(\lfloor (|z|/2)^{1/\nu}\rfloor\) factors before squaring thus pays an extra \(1/2\), giving
\[
                 |f(z)|\le C\exp(C_\nu|\Im z|-c |z|^{1/\nu}).
\]
In particular the denominator of \(g\) is finite and positive. On the real line \(g\) is strictly increasing from \(-1\) to \(1\), with \(g(0)=0\), so \(H\) is strictly increasing. As \(x\to-\infty\), \(H(x)\) has finite limit \(h_-\). As \(x\to+\infty\), \(H(x)-\log x\to h_+\) for a real \(h_+\). Both assertions follow by integrating the displayed tail bound. They hold uniformly in disks \(|z-x|\le C' |x|^{1-\epsilon}\), with the analytic logarithm on the right, by integrating first on the real segment and then to \(z\), since \(1/\nu>1-\epsilon\).

Let \(L(z)=\log A+H(z/A)-h_+\) with a large positive constant \(A\). Its real infimum is \(\log A+h_- -h_+\), whereas \(L(z)=\log z+o(1)\) in the positive-end disks. For any prescribed fixed strip, \(\Re L\) there has arbitrarily large positive lower bound for large \(A\): \(H'\) is bounded on \(|\Im w|\le1\) by the tail estimates and continuity, and a vertical displacement of \(z\) is divided by \(A\). Set
\[
 X(z)=2^9 A_* e^{E_{\rm Max}} e^{3L(z)/2} L(z),\qquad
 Y(z)=K_\infty e^{-3L(z)/2}/L(z).
\]
These are entire and meromorphic respectively, have the required positive-end asymptotics and clearance, and \(X\) and \(1-Y\) increase strictly on the real line. By choice of \(A\) neither entropy nor electric probability enters the small region anywhere. There are no poles or zeros in the prescribed strip. Even the numerator and denominator entire functions can be bounded by \(\exp(C e^{C|z|})\), by the exponential-type estimates for \(f,g,H\). Define the functions at \(m\ell^j\) by translating the arguments by \(-jh\), preserving the scale identity. This construction tests the listed scalar implications only. It is not a gauge measure or a model of the bare high-temperature Taylor zeros. The companion checks include the kinetic comparison, the role of summability and the danger of passing a nonstrict threshold.

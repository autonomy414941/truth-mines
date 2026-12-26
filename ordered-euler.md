# A central obstruction for ordered matrix Euler products of elliptic curves

## 1. What the obstruction decides

Let $E/\mathbf Q$ be an elliptic curve. Write $L(E,1+z)=c_r z^r+O(z^{r+1})$ with $c_r\ne0$. The leading-coefficient problem in Birch–Swinnerton-Dyer asks for $c_r$ in terms of the real period, the Néron–Tate regulator, the order of the Tate–Shafarevich group, the rational torsion and the Tamagawa numbers. This note treats a possible method of proving that formula. It does not assert the formula.

Suppose a holomorphic matrix, or an index-zero Fredholm operator, $U(1+z)$ models the analytic side, with determinant equal to $L(E,1+z)$ times a holomorphic unit. To read the regulator from the derivative on the rational points one wants
$$
 \dim\ker U(1)=r,\qquad
 U'(1):\ker U(1)\longrightarrow \operatorname{coker} U(1)
 \quad\text{invertible}.                                         \tag{1}
$$
Here and below the map into the cokernel includes the projection. In fact the first equality implies the second under the stated determinant hypothesis. One natural way to seek such a model is to replace the scalar Euler factors by matrices and multiply in prime order, allowing analytic continuation from the half-plane of absolute convergence. Matrices at different primes need not commute. The question survives the observation that invertible partial products cannot converge locally uniformly through an isolated determinant zero.

We give two obstructions. They concern the actual analytic continuation, even when partial products fail to converge on the central line. They allow arbitrary bounded invertible changes of frame with bounded inverses along the approaching radius. They also allow finitely many changes of local factors by holomorphic invertible factors. Throughout, norm means operator norm on a nonzero complex Hilbert space, possibly of infinite dimension. All assertions about determinants in infinite dimension use families holomorphic in trace-class norm after subtraction of the identity. The statements using just operator norms do not require determinant continuity.

**Theorem A (one curve).** At all sufficiently large good primes take the local factor
$$
 U_p(s)=(I-a_p p^{-s}A+p^{1-2s}B)^{-1},\qquad
 a_p=p+1-\#E(\mathbf F_p),                                      \tag{2}
$$
with **any** fixed trace-class $A,B$ such that the local Fredholm determinant is the usual $L_p(E,s)$ as a function of $s$. Take the product in increasing prime order, with later factors acting on the left. The opposite convention has the same conclusion. The large-prime product continues holomorphically and invertibly to $\Re s>1$. Include only initial factors holomorphic and invertible at the center. If $r>0$ and $U(1+t)$ is bounded as $t\downarrow0$, then
$$
 \lim_{t\downarrow0}
   \frac{\log\|U(1+t)^{-1}\|}{\log(1/t)}\ \ge r.                \tag{3}
$$
Thus a holomorphic Fredholm continuation with determinant of order $r$ has a one-dimensional kernel and a single elementary divisor $z^r$ at the center. For $r\ge2$ condition (1) is impossible. The norm conclusion also holds if (4) is kept and the factors in (2) are modified by arbitrary holomorphic higher terms of size $O(p^{-3/2}|p^{1-s}|^3)$ near the approaching half-plane, as specified in §2. These terms can vary with $p$ and need not commute with either matrix.

This is a statement about the two coefficients of the Hasse–Weil polynomial. The determinant requirement on (2) is equivalent to
$$
                  \det(I-xA+yB)=1-x+y.                         \tag{4}
$$
Indeed, an infinite set of good primes has $a_p\ne0$, by taking primes splitting completely on the 3-torsion. For $p>4$ in this set the rational numbers $a_p^2/p$ are distinct by Hasse's bound. Substitute $x=(a_p/\sqrt p)w$, $y=w^2$ in the Fredholm determinant and compare each coefficient of $w$. A polynomial at infinitely many distinct arguments gives the asserted identity, also for trace-class operators.

**Theorem B (one rule on quadratic twists).** At the good primes allow a single symmetric holomorphic law $F(x,y)$ on the two local roots,
$$
 U_p(s)=F(\alpha_p p^{-s},\beta_p p^{-s}),\qquad
 \alpha_p+\beta_p=a_p,\quad\alpha_p\beta_p=p.
$$
We take the ordered product over all sufficiently large primes and allow an initial holomorphic invertible factor at the center. The law is required only near $(0,0)$, has constant term $I$, and has linear term $(x+y)A$. It can take values in $I+$ trace class. It suffices that the width
$$
       d(A)=\max\Re\sigma(A)-\min\Re\sigma(A)
$$
be strictly below $2\pi$. In particular any contraction, any projection in arbitrary coordinates, and any operator with spectrum in $[0,1]$ qualify. No restriction on the quadratic coefficients or their commutators is imposed. The theorem still holds for variation of the higher terms as in §2.

Use the same law at the good primes on the quadratic twists. Suppose it represents the $L$-function up to a local unit at the center on one rank-zero twist and one rank-one twist, by holomorphic Fredholm families. Ranks here are orders at the center. Then on every twist of positive rank $r$ the limit on the left of (3) is **exactly** $r$. In particular (1) is impossible for all $r\ge2$. One can equivalently assume just an invertible limit in rank zero and a simple pole of the inverse in rank one. Quadratic twists of both ranks exist by the classical nonvanishing and first-derivative theorems. The fixed-law requirement applies to the Taylor coefficients through degree two only. For the norm theorem no determinant restriction on the other twists is necessary.

The two statements address different ways to lift the local factors. The first uses no test twist and has no dimension or norm restriction on the trace-class pair. The second includes symmetric laws with arbitrary quadratic correction and, for example, all usual norm-bounded first coefficients. Section 8 gives examples showing why one cannot simply omit the two calibrations. These results leave open methods using nonlocal relations between primes, genuinely prime-dependent first coefficients, and determinant constructions outside the stated classes.

**Arithmetic inputs.** We use modularity, the Hasse bound, standard Rankin–Selberg theory and the Riemann hypothesis for $E/\mathbf Q$ and its quadratic twists. The last input is the elliptic-curve theorem in [OpenAI's December 2026 work, scope 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). See the [separate verification of the elliptic RH statement](https://math.mit.edu/~drew/openai-bsd/). The same argument, with that input read explicitly as a hypothesis, separates it from all the new analysis. No pointwise deep Riemann hypothesis, rank formula, height nondegeneracy conjecture or leading-coefficient formula is used. In particular there is no assumption that sharp central Euler products have their predicted asymptotic at every cutoff.

## 2. A growth theorem for the two Taylor coefficients

Write $u_p=\log p$, $b_p=1/p$, $h_p=a_p/p$, $w=p^{-z}$ and omit a fixed finite initial segment and all bad primes. Let the factor at $1+z$ be $V_p(w)$ with
$$
 e^{-w h_p A}V_p(w)
    = I+w^2\{b_pY+(h_p^2-b_p)Z\} + R_p(w).                    \tag{5}
$$
Here $A,Y,Z$ are bounded, $d(A)<2\pi$ and $R_p$ is holomorphic for $|w|<1+\epsilon$ for a fixed $\epsilon>0$, with norm $\ll p^{-3/2}|w|^3$ there. These conditions are automatic for the law of Theorem B. Indeed, if its quadratic term is $C(x+y)^2+Dxy$, take $Z=C-A^2/2$ and $Y=Z+D$. For (2), $Z=A^2/2$ and $Y=A^2/2-B$. Finitely many small primes can be dropped before applying (5). When including them, their finite ordered product must be invertible and holomorphic on the region where the corresponding conclusion is asserted.

Put
$$
 X=-(r-\tfrac12)A,\qquad M=X+Y,\qquad
 s(T)=\max_{\lambda\in\sigma(T)}\Re\lambda.
$$

**Growth theorem.** The ordered product continues invertibly to $\Re z>0$, and for either sign
$$
 \lim_{t\downarrow0}\frac{\log\|U(1+t)^{\pm1}\|}{\log(1/t)}
                      =s(\pm M).                              \tag{6}
$$
If the limit of $U(1+t)$ exists in norm and is invertible, then $M=0$.

We prove a scalar estimate, remove the oscillations by changes of frame at each prime, and use a comparison with a single exponential on a long interval. The invertible-limit assertion will require a comparison of two different cutoffs. The equality $s(M)=s(-M)=0$ alone would allow rotations and Jordan blocks.

## 3. Controlling exceptional sharp cutoffs

We need a quantitative strengthening of the exceptional-set treatment of scalar elliptic Euler products. For comparison see [A. Sheth, *Euler product asymptotics for L-functions of elliptic curves*, Theorems 2.3, 3.4 and 4.2](https://arxiv.org/abs/2312.05236). An exceptional set of finite logarithmic measure by itself would give no control after conjugation by an exponential.

There are constants $c,c'$ for the primes retained such that, for $v$ sufficiently large,
$$
 \begin{split}
 D(v)&=\sum_{u_p\le v}\{h_p+(r-\tfrac12)b_p\}-c,\\
 J(v)&=\sum_{u_p\le v}(h_p^2-b_p)-c'=O(1/v).
 \end{split}                                                   \tag{7}
$$
We have $|D(v)|\le(1/(4\pi)+o(1))v$. For every fixed $0<d<2\pi$ and every large integer $n$,
$$
 \begin{split}
 \int_n^{n+1}|D(v)|e^{d|D(v)|}\,dv
     &\ll_d (\log n)^2/n,\\
 \sum_{n\le u_p<n+1} b_p |D(u_p)|e^{d|D(u_p)|}
     &\ll_d (\log n)^2/n^2.                                    \tag{8}
 \end{split}
$$
The discrete assertion also holds for left limits. Constants can depend on the curve and on the fixed initial segment.

### The prime-square subtraction

We recall the short argument for the second assertion of (7). The series
$\sum_p(h_p^2-b_p)e^{-z u_p}$, initially for $\Re z>0$, extends holomorphically across $0$. Indeed the prime term is the logarithmic Euler series of the unitary-normalized symmetric square at $1+z$. Its higher powers converge absolutely near zero. The Rankin–Selberg convolution of the unitary form and its dual has a simple pole at 1, as does $\zeta$, so the quotient is holomorphic and nonzero there. This also applies in the CM case. This argument uses no zero-free region.

For explicit detail, write $S(v)$ for the cumulative sum, extended by zero on $v<0$, and $c'$ for the continued value at zero. The Fourier transform of $S(v)-c'\mathbf1_{v\ge0}$ on a neighborhood of frequency zero is smooth. It is the boundary value of the continued Dirichlet series minus $c'$, divided by $z$, by damping first with $e^{-\sigma v}$ and letting $\sigma\downarrow0$. The functions have at most logarithmic growth by Chebyshev's bound. Convolve with a Schwartz function of integral one whose smooth Fourier transform is compactly supported inside that neighborhood. The convolution decays faster than every power. On $|h|\le v/2$ the difference $|S(v-h)-S(v)|$ is $O((1+|h|)/v)$ since $|h_p^2-b_p|\le 5/p$ and every unit log interval near $v$ has prime mass $O(1/v)$. The other part of the convolution is rapidly decreasing by the Schwartz bound. This proves the asserted $O(1/v)$. We also use the elementary Mertens estimate $\sum_{u_p\le v} b_p=\log v+c''+O(1/v)$.

### The sharp formula

Let $d_m$ be the coefficients of $-L'/L(E,s)$, including the bad primes in this paragraph. At a good prime $d_{p^k}=(\alpha_p^k+\beta_p^k)\log p$. Thus $|d_m|\le 2\sqrt m\,\Lambda(m)$. Let the noncentral nontrivial zeros be $1+i\gamma$ counted with multiplicity. On $n\le v\le n+1$ we may use a common $T_n\in[e^{n/2}n^6,e^{n/2}n^6+1]$ to write
$$
 \sum_{m\le e^v} d_m/m
 = -rv+c_0+S_n(v)+O(n^{-2}),\qquad
 S_n(v)=-\sum_{0<|\gamma|\le T_n}\frac{e^{i\gamma v}}{i\gamma}. \tag{9}
$$
Here and below changing a half weight to a full weight at a jump is harmless.

For clarity, apply truncated Perron to $-L'/L(E,1+z)$ on $\Re z=1/2+1/v$, with kernel $e^{vz}/z$. Away from $m\in[e^v/2,2e^v]$ the error is $O(e^{v/2}v^2/T_n)$ by absolute values. In the central range sum $\min(1,e^v/(T_n|m-e^v|))$ against $O(ve^{-v/2})$, counting a closest integer separately. The error is $O(ve^{-v/2}+e^{v/2}v^2/T_n)$. Move to $\Re z=-1/2$. The standard local partial fraction formula for the completed modular $L$-function gives $O(\log^2 T_n)$ for the logarithmic derivative along the horizontal edges if $T_n$ is chosen at distance $\gg1/\log T_n$ from zero ordinates. Such a choice follows by the unit-interval zero count. On the left edge it gives $O(\log(2+|\Im z|))$ by RH. Thus the new edges are within the error in (9). The residue at $z=0$ is $-rv+c_0$. Equivalently one can obtain (9) by the central limit in Sheth's explicit formula. These estimates use the usual degree-two zero count
$$
 N_+(T)=(T/\pi)\log T+c_E T+O(\log(2+T))
$$
for positive ordinates. It follows from the argument principle and Stirling for the single complex gamma factor, with the standard $O(\log T)$ argument bound. In particular, summing over both signs,
$$
 \sum_{0<|\gamma|\le e^j}|\gamma|^{-1}
                 \le j^2/\pi+O(j+1).                          \tag{10}
$$

For a cutoff $L\ge2$ the local $L^2$ norm squared of the part of $S_n$ with $|\gamma|>L$ on any unit interval is $O(\log^2(2L)/L)$, uniformly in the upper cutoff. To see this, majorize the interval by a translate of a nonnegative Schwartz function with compactly supported Fourier transform. Such a function is obtained by squaring the modulus of the inverse transform of a smooth bump and rescaling. Only pairs at bounded distance remain, so grouping into unit intervals and using the zero count bounds the result by a constant times $\sum_{k\ge L-2}\log^2(2+k)/(1+k)^2$ with the small indices adjusted. This also gives a uniform $O(1)$ bound for the full local $L^2$ norm.

Partial summation of (9) against $1/v$ now gives
$$
 \sum_{2\le m\le e^v}\frac{d_m}{m\log m}
       =-r\log v+c_1+S_n(v)/v+O(1/v).
$$
Indeed the tail of the integral involving $S_{\lfloor w\rfloor}(w)/w^2$ is $O(1/v)$ by the local $L^2$ bound. Powers $k\ge3$ contribute a constant with exponentially small tail by the Hasse bound, and bad primes are harmless. Good squares contribute
$\frac12\sum_{u_p\le v/2}(h_p^2-2b_p)=-\frac12\log v+c_2+O(1/v)$.
Consequently $D(v)=S_n(v)/v+O(1/v)$. Equation (10) gives the pointwise bound above.

### Exponential tails, including at primes

Use either Lebesgue measure on $[n,n+1]$ or the discrete measure giving mass $1/m$ at each $\log m$ in this interval. The same second-moment bound for the zero tail holds for the discrete measure. On cells $[\log m,\log(m+1)]$ the error of replacing the sum of exponentials by its value at the left endpoint is $O(e^{-n}T_n\log T_n)$, by differentiating. Its square is negligible compared with $1/T_n$. Use the continuous bound also on the adjoining unit interval to handle the last cell.

Put $K=\lceil\log T_n\rceil$ and $J_0=\lceil C_d\log n\rceil$. At each sample point take the smallest $j\in[J_0,K]$ for which the tail beyond $e^j$ has modulus at most 1. If $j=J_0$, then $|D(v)|\ll_d(\log n)^2/n$. If $j>J_0$, that set has measure $\ll j^2 e^{-j}$ by the preceding second-moment bound at $e^{j-1}$. On it,
$$
 d|D(v)|\le d\{j^2/\pi+O(j+1)\}/n\le (1-\eta_d)j
$$
for all large $n$, with $\eta_d>0$, since $K/n\to1/2$. Its weighted contribution is therefore bounded by a polynomial in $j$ times $e^{-\eta_d j}$. Taking $C_d$ large makes the whole exceptional contribution $O(n^{-4})$. For the prime sum restrict the discrete measure to primes and use $\sum_{n\le u_p<n+1}1/p\ll 1/n$ on the unexceptional set. The jump in $D$ is $O(p^{-1/2})$, which gives the left-limit assertion as well. This proves (8).

## 4. Exact changes of frame

Fix a real $d$ with $d(A)<d<2\pi$. For real $x$,
$$
 \|e^{xA}\|\,\|e^{-xA}\|\le C_d e^{d|x|}.
$$
Indeed $\|e^{tT}\|\le C_\epsilon e^{(s(T)+\epsilon)t}$ for $t\ge0$ by spectral mapping and the spectral radius formula at integral times, followed by the bounded interval $[0,1]$. Consequently the difference between conjugation by $e^{xA}$ and the identity has norm $\ll |x|e^{d|x|}$ by integration of the commutator.

Write $D_p=D(u_p)$, $J_p=J(u_p)$. Let $q$ be the previous retained prime. Introduce
$$
 H_p(t)=e^{-w^2 J_p Z}e^{-wD_p A},\qquad
 G_p(t)=H_p(t)V_p(w)H_q(t)^{-1},\qquad w=e^{-t u_p}.
$$
The gauge on the right of the first retained factor can be fixed to the identity. At the upper endpoint $H_p(t)\to I$ for every $t>0$. The same holds locally uniformly for complex $t$ with positive real part. Thus no unbounded final change of basis is being made.

For $0\le t\le1$ put
$$
 L_p(t)=b_p(wX+w^2Y).
$$
For large $U$ the following estimates hold with constants independent of $t$,
$$
 \begin{split}
  \sum_{u_p>U}\|G_p(t)-e^{L_p(t)}\|&\ll U^{-1/2},\\
  \sum_{u_p\le U}\|\partial_t G_p(t)\|&\ll(1+U)^4.              \tag{11}
 \end{split}
$$
The second estimate concerns the fixed large-prime tail. Finitely many holomorphic units have bounded derivatives close to zero.

Here are details, keeping the order of the factors. First freeze the weight of the preceding frame at $w$. Write $D_-=D_q$, $J_-=J_q$, $\delta J=h_p^2-b_p$ and $T_p=b_pY+\delta J Z$. Since $D_p-D_-=h_p+(r-\tfrac12)b_p$, the inner three factors give exactly
$$
 e^{-wD_pA}V_p(w)e^{wD_-A}
 = e^{b_pwX}\big(I+\operatorname{Ad}_{e^{-wD_-A}}
                    (w^2T_p+R_p(w))\big),
$$
where $\operatorname{Ad}_g T=gTg^{-1}$. Dropping conjugation on $w^2T_p$ and dropping the remainder costs at most
$$
 C\{b_p|D_-|e^{d|D_-|}+p^{-3/2}e^{d|D_-|}\}.                 \tag{12}
$$
For the outer change conjugate first by $e^{-w^2J_-Z}$, then multiply on the left by $e^{-w^2\delta J Z}$. Conjugation changes the retained terms by $O(b_p|J_-|)$, and Taylor expansion cancels $w^2\delta J Z$ at a further cost $O(b_p^2)$. This gives $e^{L_p(t)}$ with the indicated errors. In particular the frozen product is uniformly bounded. The sum of (12) for $u_p>U$ is $O((\log U)^2/U)$ by (8) and the pointwise estimate $e^{d|D_-|}\ll p^{1/2-\eta}$ for some $\eta>0$.

It remains to unfreeze the preceding frame. Writing $w_-=e^{-t u_q}$, its extra right multiplier is exactly
$$
 e^{-w^2J_- Z}e^{(w_--w)D_- A}e^{w_-^2J_- Z}.
$$
Its distance to $I$ is $O((w_--w)(|D_-|+|J_-|))$ on the tail. To see uniform smallness and summability, use
$$
 \sum_{u_p>U}(w_--w)(|D_-|+|J_-|)
 \le C\int_{U-O(1)}^\infty (|D(v)|+|J(v)|)\,\frac{dv}{v}
 \ll (\log U)^2/U.
$$
Indeed the step functions in (7) are constant between successive primes, $t e^{-tv}\le1/v$, and consecutive retained log-primes differ by at most a constant. This proves the first line of (11).

For the derivative, Cauchy's estimate in (5) gives $\|\partial_w R_p\|\ll p^{-3/2}$ on $[0,1]$. Differentiate the frozen expression before dropping the conjugation. Its derivative with respect to $t$ is bounded by $C(1+u_p)^2 b_p e^{d|D_-|}$, since differentiating the inner conjugation inserts a commutator times $w u_p D_-$ and $D_-=O(u_p)$. All factors outside that conjugation have bounded norm. The derivative of the extra right multiplier is $O((1+u_p)^2(u_p-u_q))$ since $|\partial_t(w_--w)|\ll u_p-u_q$ and $|w_--w|\ll (u_p-u_q)/u_q$. Sum using (8), $e^{d|x|}\ll_d1+|x|e^{d|x|}$, and telescoping the gaps. This gives the second line.

On compact subsets of $\Re t>0$ one can use the frozen formula directly. The terms $wD_p$ are uniformly bounded and tend to zero. The weight-change errors are dominated by $C(u_p-u_q)(1+u_q)e^{-\sigma u_q}$ with $\sigma>0$, and the remaining deviations by $C b_p e^{-\sigma u_p}$. Hence the changed product and its inverse converge normally there, after any required finite initial omissions. It agrees with the given ordered product in the absolute convergence half-plane. This proves the continuation assertion without passing a limit through a central zero.

## 5. The two growth exponents

The following comparison in a unital complex Banach algebra is useful. Suppose $l_j\ge0$ are bounded by one, $L=\sum l_j$, and $Q_j=e^{l_j M}+E_j$, with $\delta=\sum\|E_j\|$. Then for any $\epsilon>0$
$$
 \left\|\prod_j Q_j-e^{LM}\right\|
    \le C_\epsilon e^{(s(M)+\epsilon)L}\{\exp(C_\epsilon\delta)-1\}. \tag{13}
$$
Expand in the error positions. Between consecutive errors the unperturbed exponentials combine. Each run of length $b$ costs at most $C_\epsilon e^{b(s(M)+\epsilon)}$, including the end runs. Each missed length is at most one, so its exponential can be absorbed in a constant per error. Sum the products of error norms. This argument works for either multiplication order. In the tail where the errors are individually small the same bound applies to the inverse with $-M$ and errors $O(\|E_j\|)$ by the resolvent identity.

Let $a\in(0,1/4)$ be fixed and $t\downarrow0$. On the central interval
$$
               t^{-a}<u_p\le t^{-1+a}
$$
we can replace $G_p(t)$ by $e^{b_pM}$ with total error $O(t^{a/2})$. In addition to (11), this uses $\|L_p(t)-b_pM\|\ll b_p t u_p$ and $\sum_{u_p\le V} b_p u_p=O(V)$ by Chebyshev's bound. The total length in (13) is $(1-2a)\log(1/t)+O(1)$ by Mertens. Since $\|e^{LM}\|\ge e^{s(M)L}$ by spectral mapping, taking $\epsilon<a/4$ in (13) gives an error $o(e^{s(M)L})$. Letting $\epsilon$ decrease to zero, the logarithm of the norm divided by $\log(1/t)$ tends to $(1-2a)s(M)$ on this interval. Similarly the inverse gives $(1-2a)s(-M)$.

The head and tail, and their inverses, have logarithmic norms bounded above by $C+C a\log(1/t)$ with $C$ independent of $a$. Indeed (11) contributes bounded mass, and $\|L_p(t)\|\ll b_p e^{-t u_p}$. The sum up to $t^{-a}$ and from $t^{-1+a}$ to $1/t$ follows from Mertens. Past $1/t$ sum over $[k/t,(k+1)/t]$ using the exponential weight. Finite initial units are harmless. Submultiplicativity in both directions bounds the change in the middle logarithmic norm by the cost of the ends. Let $a$ decrease to zero to get (6).

## 6. An invertible limit determines the whole residue

We prove the last assertion of the growth theorem. Suppose $U(1+t)$ tends to an invertible limit, so (6) gives $s(\pm M)=0$. Write $P_t(l,h)$ for the ordered product of the $G_p(t)$ on $l<u_p\le h$, abbreviating $P_t(0,h)$ to $P_t(h)$.

For each fixed $\delta\in(0,1)$, $P_t(\delta/t,\infty)$ tends to an invertible limit as $t\downarrow0$. The error terms are negligible in norm by (11) and the uniform bound for the sum of the exponents there. For the main terms use $v=t u_p$. On any fixed $[\delta,R]$ the measures giving mass $b_p$ at $v$ converge on intervals to $dv/v$ by Mertens. Replacing $e^{-v}X+e^{-2v}Y$ by a step function costs $O_{\delta,R}$ times the uniform approximation error, by telescoping bounded products. For a step function, combine adjacent exponentials on each interval and pass to the limit. Finally the tails at $R$ tend uniformly to the identity as $R\to\infty$. This works also for the inverse. Hence $P_t(\delta/t)$ has an invertible limit depending only on $\delta$.

Below the cutoff, (13), (11) and $s(\pm M)=0$ give for every fixed $\epsilon>0$
$$
 \|P_t(l,h)^{\pm1}\|\ll_\epsilon
 \left(\frac{1+h}{1+l}\right)^\epsilon,\qquad 0\le l\le h\le 1/t.
                                                                  \tag{14}
$$
The total perturbation from $e^{b_p M}$ is bounded on all such intervals. The same bound holds for $P_0$.

For $H=\delta/t$ we claim, uniformly in small $\delta$ in the limit superior as $t\downarrow0$,
$$
             \|P_t(H)P_0(H)^{-1}-I\|\ \le O(\delta)+o(1).       \tag{15}
$$
Telescope the difference and right multiply by $P_0(H)^{-1}$. The cost of a difference at $p$ is at most
$$
 C_\epsilon\left(\frac{1+H}{1+u_p}\right)^{2\epsilon}
                 \|G_p(t)-G_p(0)\|,
$$
by (14) and uniform boundedness of the individual inverses. For $u_p\le t^{-1/8}$, (11) gives total $O_\epsilon(t^{1/2-2\epsilon})$. Above this, the two errors in the first line of (11) cost $O_\epsilon(t^{1/16-2\epsilon})$. The remaining differences are $O(t b_p u_p)$. Summing the weighted costs using the Chebyshev bound on dyadic intervals gives $O_\epsilon(tH)=O_\epsilon(\delta)$. Fix $\epsilon<1/32$. This proves (15).

For $c>0$ compare $P_{ct}(\delta/(ct))$ and $P_t(\delta/t)$. Their quotient tends to the identity for every fixed $\delta$. At $t=0$ the corresponding quotient of the two truncated products tends to $e^{-M\log c}$ by (11), (13), and Mertens on the interval between the cutoffs. Formula (15) on both sides and then $\delta\downarrow0$ give $e^{-M\log c}=I$. As this holds for every $c>0$, differentiation gives $M=0$. This rules out a hidden spectral rotation at rank zero.

## 7. Deducing the obstructions

For (4), the logarithmic determinant series at the origin gives, for every $k\ge1$,
$$
             \operatorname{Tr}(xA+yB)^k=(x+y)^k.
$$
In particular $\operatorname{Tr} A^j=\operatorname{Tr}B^j=1$ and
$\operatorname{Tr} AB=\operatorname{Tr} A^2B=1$ by cyclicity. The same determinant specialized to $B$-coefficient zero shows that $A$ has no nonzero spectral value except 1. Thus $d(A)\le1$ as required in (5). For
$$
             H=-M=(r-\tfrac12)A-\tfrac12 A^2+B
$$
we get
$$
              \operatorname{Tr}H=r,\qquad
              \operatorname{Tr}H^2=r^2.                         \tag{16}
$$
The second identity uses all the mixed traces above. No joint diagonalization is involved.

If $U(1+t)$ is bounded, (6) gives $s(-H)\le0$. Write $h=s(H)$. Every spectral value $\lambda$ then satisfies
$0\le\Re\lambda\le h$ and $\Re(\lambda^2)\le h\Re\lambda$. Sum with algebraic multiplicities, using Lidskii's theorem for $H,H^2$ in infinite dimension, to obtain $r^2\le hr$. This proves (3). The opposite product order follows by applying the argument to $V_p(\bar w)^*$ and taking adjoints on the real radius.

For completeness, let a holomorphic trace-class determinant have order $r>0$ at the center. Split source and target into the kernel and a complement, and the cokernel and the range, respectively. The complementary block is invertible near zero. Holomorphic invertible row and column operations reduce to that block and a finite square Schur complement $S(z)$ of size $k=\dim\ker U(1)$ with $S(0)=0$. The order of $\det S$ is $r$. To see this without any determinant of an infinite change of frame, add a finite-rank isomorphism from the kernel to the cokernel, extended by zero on the complement. This makes the whole operator invertible at the center. Divide out this invertible family and apply the finite-rank determinant identity, obtaining the ratio $\det S/\det(S+I)$ in identified bases. The derivative $S'(0)$ is the derivative in (1), since both original off-diagonal blocks vanish at zero. Hence $k\le r$, with equality exactly for (1), and the inverse pole order is at most $r-k+1$ by the adjugate. In (3) this forces $k=1$. More generally any Fredholm realization satisfying (1) has bounded forward norm and inverse norm $O(t^{-1})$, which contradict (3) directly for $r\ge2$.

For Theorem B the three fixed Taylor coefficients mean that
$$
                   M_r=M_0-rA
$$
on all quadratic twists. This follows because the twist changes $a_p$ by a sign and does not change $a_p^2$ away from the conductor. The invertible limit at rank zero gives $M_0=0$ by §6. At rank one the inverse has a simple pole, so (6) gives $s(A)=1$. Applying (6) at rank $r$ gives $s(-M_r)=r$, as asserted. The existence of test twists uses, for example, the nonvanishing work of [Bump, Friedberg and Hoffstein](https://wstein.org/papers/bib/bump-friedberg-hoffstein-nonvanishing.pdf) and [Ono and Skinner](https://www.williamstein.org/people/ono/ono-skinner.pdf). The proof uses no identification of the Taylor coefficient of a twist with a regulator.

## 8. Falsification tests and boundaries

**An irreducible local pencil.** Take
$$
 A=\begin{pmatrix}1&0&0\\0&0&1\\0&0&0\end{pmatrix},
 \qquad B=\begin{pmatrix}1&1&-1\\0&1&0\\1&0&-1\end{pmatrix}.
$$
Direct expansion gives (4). The matrices generate the full matrix algebra. For instance the only $A$-invariant lines are the first and second coordinate lines, and the only invariant planes are the first two and the last two coordinate planes. None is preserved by $B$. Thus a triangularity argument from the local polynomial would fail. The characteristic polynomial of $H$ is
$$
                       \lambda^3-r\lambda^2-1/2.
$$
For $r\ge0$ the real root exceeds $r$ and the other two have negative real part. In this example even boundedness at the center is impossible, although every finite determinant is the right scalar product.

**One elementary divisor is attainable.** Take $A=B$ equal to a rank-one projection. Then the product is the scalar $L$ on one line and the identity on the complement, up to finite factors. At positive rank the kernel has dimension one.

**Dropping the rank-one calibration.** For a fixed $r>1$ use the local scalar factor $(1-x-y+xy)^{-1/r} I_r$, taking the branch with value $I_r$ at the origin. Its determinant is the elliptic factor. On an order-$r$ curve the continued product is locally a scalar holomorphic unit times $(s-1)I_r$. On rank-zero twists it can have an invertible limit but on rank-one twists the root has a branch point. This also explains the precise local restriction in Theorem A.

**Dropping the rank-zero calibration.** The diagonal family
$$
 \operatorname{diag}\big(L(E,s)\zeta(2s-1)^{r-1},
        \zeta(2s-1)^{-1},\ldots,\zeta(2s-1)^{-1}\big)
$$
has determinant $L(E,s)$ and $r$ simple directions on an order-$r$ curve. On rank-zero twists it has a pole. For $r=2$ this particular family is holomorphic with a simple determinant zero on rank-one twists, so the rank-zero test is independently necessary. Bad factors can be treated by holomorphic units. These examples are checks on the scope, not proposed regulator formulas.

**Computational checks.** The accompanying script enumerates all $2\times2$ and $3\times3$ matrix pairs with entries in $\{-1,0,1\}$ satisfying (4). There are 42 and 36,159 respectively, including 32 and 34,392 noncommuting pairs. It verifies the mixed-trace identities by exact integer arithmetic, tests (16) at eight ranks, and independently computes the algebra dimension and the characteristic polynomial in the irreducible example. An optional numerical check uses the first 78,498 primes for the curves $y^2=x^3-n^2x$ with $n=1,5,34$, and the curves 389a1 and 5077a1. It compares an ordered product computed sequentially with one computed after the first change of frame by binary grouping. This tests signs, order and endpoints. No conclusion about the limiting exponents is inferred from finite cutoffs.

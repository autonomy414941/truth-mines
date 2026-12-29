# The signed replica estimate X. Spatial doubling on the first box by two varying time axes and a gamma integral

Here is a relative estimate on the **starting** box in a joint small-heat, small-lattice-energy limit. It uses no finite-volume energy ceiling besides the stated scale condition. The limiting factor 32 is sharp for the symmetric pressure profiles with the separate Laplace representations used in the proof. There is an improvement down to 8 when the half-time heat has the corresponding decay rate. This is distinct from IX, which starts the relative conclusion on a larger box, and from the absolute implication of III at a fixed nonzero threshold.

## 1. Statement

Work with the unmodified isotropic SU(2) Wilson measure on four-dimensional periodic integer rectangles. The proof needs permutation symmetry and a positive trace representation along every axis with a simple top, as in III §2. Write
\[
 q(t,v)=\frac{\log Z(t,v)}{t |v|},\quad
 X_v(t)=\sum_{\lambda_j<\lambda_0}(\lambda_j/\lambda_0)^t,\quad
 A_p(t,v)=\log Z(t,v)-p^{-1}\log Z(pt,v),
\]
where v lists the three spatial periods, \(|v|\) is their product, and the excited trace counts multiplicities. For \(p=\infty\) take \(A_\infty=\log(1+X_v(t))\). Put \(F_p(b;R,t)=A_p(t,(R,R,R))\). The coupling b may vary along the sequence.

For even L let
\[
 x=X_{(L,L,L)}(L)=e^{-m}>0,\qquad M=m/L.
\]
Suppose
\[
 m\longrightarrow\infty,\qquad M\longrightarrow0,\qquad
 \limsup \frac1m\log X_{(L,L,L)}(L/2)\le -\kappa,\qquad 0\le\kappa\le1/2 .     \tag{1}
\]
In particular the last condition with \(\kappa=0\) holds if \(D_L=F_2(b;L,L/2)\le.01981\). For any choices \(p,r\in\{2,3,\ldots,\infty\}\), even varying ones,
\[
 \boxed{\qquad
 \limsup\frac{F_p(b;2L,L)}{F_r(b;L,L)}\le 8a_3\le32 .
 \qquad}                                                                        \tag{2}
\]
For \(S=2(1-\kappa)>1\) define \(\theta=S/(S-1)\) and
\[
               a_0=1,\qquad
               a_{i+1}=\frac{a_i}{1-(a_i+1)^{1-\theta}}\qquad (i=0,1,2).
\]
Use the limit \(a_3=1\) for \(S=1\). At \(\theta=2,3,4,5,6\) the bounds are respectively \(32,<15.269,<11.126,<9.491,<8.738\). In particular at (1) with \(\kappa=0\) **any** fixed constant larger than 32, e.g. 33 in the propagation budget, works eventually. There is no assertion of an effective onset here.

For a sequence of Wilson seeds \(D_L\to0,\ b\to\infty\), the first and last conditions with \(\kappa=0\) follow by the binary comparison in III. Also \(M\le\gamma_{\rm phys}(b,L)\to0\) by the weak-volume floor and separated probe estimate used in IX §4. To recall the application, the floor gives \(L\to\infty\), and one can take the probe size T tending to infinity sufficiently slowly that \(b/\log b\ge(A T)^{28/5}\) and the three sides accommodate \(4\lfloor c(A T)^{7/5}\rfloor\). The neutral variational bound is then \(17/T\). The limit theorem (1)–(2) itself needs none of those estimates.

The important regime left over for this **relative** result includes bounded m as \(b,L\to\infty\). For **absolute** propagation III still applies from the first fixed-threshold seed with no such regime restriction. The proof below does not construct the seed or advance the bare coupling.

## 2. Uniform estimates on integer boxes

Use \(v_i\) with i sides \(2L\) and \(3-i\) sides L, \(x_i=X_{v_i}(L)\). Coordinate monotonicity of q follows by the power norm inequality. Shorten one side to \(n=L-\lfloor s/M\rfloor\), s fixed. For \(s\ge0\), log convexity of the excited trace between \(L/2\) and L gives
\[
                    X_{v_0}(n)\le x\,\exp(Ss+o(1)).
\]
For \(s\le0\) use the power bound \(X_{v_0}(n)\le x^{n/L}\). Rounding causes \(O(M)\) in the scaled time.

First \(x_i=O(x)\) for all i. In fact, by exchanging the next time axis with a spatial L,
\[
 L^4[q(L,v_0)-q(L,v_i)]
    =\sum_{j<i} 2^{-j} A_2(L,v_j).
\]
Take \(s=\log 2,\ \tau=n/L\). Monotonicity gives
\[
 \log(1+X_{v_i}(n))-\tau\log(1+x_i)
   \le 2^i\left[X_{v_0}(n)+\sum_{j<i}2^{-j}x_j\right].
\]
If \(x_i\ge y=Cx\) for a fixed C, then for \(x_i\le1\) the left side is at least
\(\log(1+y^\tau)-\tau\log(1+y)\sim Cx\), by the power inequality and monotonicity up to one. Above one it is at least \((1-\tau)\log 2\gg x\). Choosing C sufficiently large at each stage proves the assertion. We obtain \(L^4[q(L^4)-q((2L)^4)]=O(x)\), where in q a power of a length denotes repeated sides.

Consequently for **any** three periods v in \([L,2L]\), or with one of them shortened to \(L-\lfloor s/M\rfloor\) for bounded s, we have \(X_v(L)=O_s(x)\). Indeed \(A_2(L,v)=L|v|[q(L,v)-q(2L,v)]\) is so bounded, using \(q(2L,v)\ge q((2L)^4)\) and the first short-time estimate. The binary implication \(X_v(L)\le (1+o(1)) A_2(L,v)\) at small defect follows also from \(\sum p_j^2\le p_{\max}\) for the normalized heat probabilities, followed by \(X_v(2L)\le X_v(L)^2\).

For v with **all** sides in \([L,2L]\) one also has
\[
                        \log X_v(L/2)\le(-\kappa+o(1))m.                        \tag{3}
\]
In fact \(\log(1+X_v(L/2))= (L/2)|v|[q(L/2,v)-q(L,v)]+\frac12\log(1+X_v(L))\)
is at most \(8\log(1+X_{v_0}(L/2))+O(x)\). This handles both \(\kappa=0\) and the exponentially small case.

## 3. The two-variable limit

Fix \(i=0,1,2\) and hold two spectator periods fixed, i of them at \(2L\), the rest at L. Vary the remaining two sides by
\[
               n(s)=L-\lfloor s/M\rfloor,\qquad n(-\infty)=2L.
\]
Along a common subsequence form the symmetric limits
\[
 P(s,t)=\lim \frac{L^4}{x}\left[
 q(n(s),n(t),{\rm spectators})-q((2L)^4)\right]
\]
for \(s,t\le0\), and also for one coordinate positive. We use the symbol \(-\infty\) only for a doubled side or its limiting value. Here are details that ensure the needed representations, including the precise spectral support.

At time L with spatial shape v, assign mass
\[
               \frac{e^{-L\gamma_j}}{x (|v|/L^3)}
        \quad\text{at}\quad \alpha_j=\gamma_j/M,\qquad
               \gamma_j=-\log(\lambda_j/\lambda_0)
\]
to each positive excited level. The mass is bounded by §2 and \(\alpha_j\ge1-o(1)\). If v has no shortened side, (3) bounds the mass above \(S+\epsilon\) by \(\exp(-m\epsilon/2+o(m))\), also with any fixed exponential tilt \(e^{s\alpha}\) after reducing \(\epsilon\) in the bound. This follows by using the available moment of order \(m/2\). Extract the measures first at a countable dense set of nonpositive finite t including 0, and at the doubled side. Then
\[
 P(s,t)-P(-\infty,t)=\int_{[1,S]} e^{\alpha s}\,d\nu_t(\alpha)
                                      \qquad(t\le0,\ s\in\mathbb R).            \tag{4}
\]
Indeed the normalized log at \(2L\) has excited part \(O(x^2)\), the log at \(n(s)\) can be linearized with \(O_s(x^2)\) error, and \(n(s)/L\to1\). On compact rectangles in the negative quadrant the first derivatives of the corresponding real-time trace expressions in a single variable are bounded by the same moment bounds, so the limits extend by continuity. Equivalently squeeze any unselected coordinate between two nearby selected ones by monotonicity. At a fixed negative coordinate the extended representation follows by compactness of measures and uniqueness of the Laplace transform. The same squeeze for positive s uses the uniform bounds in s for nonpositive t, or the continuation just below.

On the real negative quadrant the separately entire sections have locally uniform bounds on complex discs in one variable with the other variable real in a compact interval, by (4). They give a **jointly entire** continuation. One elementary justification is to take double Chebyshev coefficients on \([-1,0]^2\). For every radius parameter \(R>1\) the coefficient of degrees j,k is bounded by \(C_R\min(R^{-j},R^{-k})\), by estimating first one real-variable coefficient on its complex ellipse, then the other. The geometric mean of these bounds gives normal convergence on every compact complex product. Separate uniqueness extends agreement to the mixed real quadrants in (4). In particular the monotone squeeze in t now works for fixed positive s. The values with one doubled side have their own entire one-variable continuation.

For fixed positive t, read the actual boxes along s for \(s<0\). The bound \(X_v(L)=O_t(x)\) gives by vague compactness a positive limiting measure on \([1,\infty)\) in (4), since \(e^{\alpha s}\) vanishes at infinity there. Taking \(s\uparrow0\) and using continuity proves agreement at zero as well. At this stage no upper support for this measure has been assumed.

## 4. Moving the spectral support through the second axis

The upper endpoint S actually holds for the shortened shape in (4) as well. For t real use the nonnegative moment
\[
 b_n(t)=\int (1-e^{-\alpha})^n d\nu_t(\alpha)
       =\sum_{j=0}^n(-1)^j{n\choose j}
              [P(-j,t)-P(-\infty,t)] .
\]
On \([-1,0]\) it is \(O((1-e^{-S})^n)\). On every fixed complex disc its modulus is \(O_R(2^n)\), because the t-sections with first coordinate \(-j\) have mass uniformly bounded in j by §2. In particular no estimates on actual tori with **two** shortened sides are needed.

At any fixed real t the bound is \((1-e^{-S})^n\exp(o(n))\) up to an arbitrarily small increase of the exponential rate. For clarity expand on \([-1,0]\) in Chebyshev polynomials. Up to degree \(\epsilon n\) use twice the real supremum for the coefficients and \(C(t)^k\) for the kth polynomial at t. For the remaining degrees use the coefficient bound \(C_R 2^n R^{-k}\) with R chosen so large that \(2(C(t)/R)^\epsilon<1-e^{-S}\). Take nth roots, then let \(\epsilon\downarrow0\). Therefore \(\limsup b_n(t)^{1/n}\le 1-e^{-S}\). Any mass above S would contradict this. So (4) holds for **all real** s,t by entire continuation of each section. When both are positive this assertion is about the continued function, without identifying it with a limit of physical boxes in that quadrant.

The measures match between successive pairs. Write \(\mu_i\) for the limiting measure of the shape \(v_i\) with the normalization in §3. In the pair with i doubled spectators the other coordinate at 0 gives \(\mu_i\), at \(-\infty\) gives \(\mu_{i+1}\). In particular \(\|\mu_0\|=1\) and \(x_3/x\to8\|\mu_3\|\) on this subsequence.

## 5. A contour identity without a joint positive spectral measure

Assume first \(1<S\le2\). Fix a small \(\delta>0\), and set
\[
 A=S+\delta,\qquad d=S-1+2\delta,\qquad \vartheta=A/d,\qquad
 h=(A-\alpha)/d .
\]
The h interval lies in \([\epsilon,1-\epsilon]\) for some \(\epsilon>0\). Use the same measure symbols after this change of variable. Define the symmetric function
\[
 B(s,t)=P(s,t)-P(-\infty,t)-P(s,-\infty)+P(-\infty,-\infty),
\quad
 H(u,v)=(uv)^{-\vartheta} B(\log u/d,\log v/d)
\]
with separate principal logarithms in all powers. For real \(v>0\),
\[
              H(u,v)=\int u^{-h} v^{-\vartheta}
                                d(\nu_{\log v/d}-\mu_{i+1})(h).                \tag{5}
\]
Here the subscript \(\log v/d\) indicates the other time coordinate of the fixed pair, and \(\mu_{i+1}\) is the doubled shape. In particular \(H(1,a)=\int a^{-h}\,d(\mu_i-\mu_{i+1})\).

For \(a\ge1\), put \(b=a+1,\ R_a(v)=1/(v-1)+1/(v-a)\). Integrate
\[
                         R_a(v)H(b-v,v)
\]
on the plane cut along \((-\infty,0]\) and \([b,\infty)\). We give the growth estimates since the mixed term in (5) is signed and separate spectral measures do not license use of a joint measure.

On the real axis \(\|\nu_t\|\le C(1+\exp(St))\) by (4) in the other coordinate at 0 and at \(-\infty\), using the uniform bounds there. Thus in log coordinates \(z=\log u,\ w=\log v\), the holomorphic function \(H\) obeys on fixed neighborhoods of real centers \(z_0,w_0\), with w real,
\[
 C_R\max(e^{-\epsilon z_0},e^{-(1-\epsilon)z_0})
          \max(e^{-\epsilon w_0},e^{-\vartheta w_0}).
\]
The transposed bound holds with z real. For both coordinates complex on a fixed smaller product the weighted geometric mean of these two bounds works with **any** fixed exponents \(\rho,1-\rho\) strictly between zero and one, up to a constant. Use the double Chebyshev argument of §3 on unit real intervals about the centers, taking ellipses large enough for the chosen exponents. This covers all arguments up to \(\pi\). Thus at infinity the product is \(O(|v|^{-2\epsilon})\) before multiplication by R. Near 0 choose the weight on the bound with exponent \(1-\epsilon\) in w sufficiently close to one. Near b interchange the roles. Each gives \(O({\rm distance}^{-c})\) for some \(c<1\), so the small circles vanish.

The two residues sum to \(2H(1,a)\), also for the combined pole if \(a=1\). The two cuts contribute equally by symmetry and \(R_a(b-v)=-R_a(v)\). On the upper lip of the right cut, \(\arg(b-v)=-\pi\), giving a positive sine factor in (5). Hence
\[
 H(1,a)=\frac1\pi\int_{a+1}^\infty R_a(v)\int
       \sin(\pi h)(v-a-1)^{-h}v^{-\vartheta}
                        d(\nu_{\log v/d}-\mu_{i+1})(h)\,dv.
\]
This integral is absolutely convergent by the support margin and the real mass bound. Drop only the nonnegative first measure in the integrand to get
\[
 \boxed{\quad
 \int a^{-h}\,d\mu_i\ \ge\
 \int [a^{-h}-M_a(h,\vartheta)]\,d\mu_{i+1},\qquad
 M_a(h,k)=\frac{\sin\pi h}{\pi}\int_1^\infty
   (\lambda-1)^{-h}
   \left(\frac1{\lambda+a-1}+\frac1\lambda\right)(\lambda+a)^{-k}\,d\lambda .
 \quad}                                                                        \tag{6}
\]
In particular the positivity used is that of a single varying axis for each fixed real coordinate. The mixed function B itself need not be positive.

## 6. Evaluation and iteration

For independent unit-rate gamma variables \(U,V\) of shapes h and k,
\[
        M_a(h,k)=\mathbf E[(e^{-(a-1)U}+e^{-(a-1)V})\,{\bf1}_{V<U}].
\]
Indeed the density of U is \((\sin\pi h)/\pi\int_1^\infty(\lambda-1)^{-h}e^{-\lambda u}\,d\lambda\) by the gamma integral and reflection formula. Integrate from V to infinity, then integrate V. This also gives continuity at \(h=1\) and the zero limit at \(h=0\) for positive k. We can now pass to \(\delta\downarrow0\) by bounded convergence with \(h=(S-\alpha)/(S-1)\), \(k=\theta\).

At \(k=2\), integrate the shape-two density \(v e^{-v}\) up to U to obtain
\[
 a^{-h}-M_a(h,2)=(a+1)^{-h}(1+a^{-2}+h/a)-a^{-2}\ \ge\ (a+1)^{-h}.              \tag{7}
\]
The inequality is just \((a+1)^h\le1+ah\). At \(S=2\) use \(a=1,2,3\) in turn in (6). As \(4^{-h}\ge1/4\), this proves \(\|\mu_3\|\le4\).

For the stronger general formula, \(M_a(h,\theta)\le(a+1)^{2-\theta}M_a(h,2)\) by (6). We claim
\[
                M_a(h,2)\le h\,a^{-h}/(a+1),\qquad a\ge1,\ 0\le h\le1.
\]
After (7), multiply by \((a+1)^h\) and consider
\[
      1+h/a+a^{-2}-(a+1)^h/a^2-(1+1/a)^h(1-h/(a+1)).
\]
This vanishes at both ends in h and is concave. For the latter, differentiate twice, divide by \((1+1/a)^h\) and use \(a^h\ge1,\ h\le1\). It suffices, with \(z=a\log(1+1/a)\), that
\[
                    \log^2(a+1)\ge\frac{a}{a+1}z(2-z).
\]
At one this is \(\log 2\ge2/3\). The right derivative is at most \(3/(a+1)^2\) by \(0\le z\le1,\ z'\le1/(a(a+1))\), and in fact at most \((1+2(1-\log2))/(a+1)^2\) since \(z\ge\log2\). This is below the left derivative. Thus the claim holds. By the tangent to the concave h-power at one,
\[
 a^{-h}-M_a(h,\theta)\ge a^{-h}[1-h(a+1)^{1-\theta}]
             \ge \left(\frac{a}{1-(a+1)^{1-\theta}}\right)^{-h}.
\]
This proves the stated recurrence by successive applications of (6). The case \(S=1\) follows by taking \(S\downarrow1\) from above in the bound. Finally for all indicated p one has \(X-X^2\le A_p\le X\) for small X by the power inequality. Apply the argument to a subsequence attaining the limsup. This proves (2).

## 7. Sharpness of the abstract endpoint

With \(u_j=e^{s_j}\) consider the symmetric four-variable pressure
\[
 4P=16\sum u_i-8\sum_{i<j}u_i u_j+\sum_{i\ne j}u_i^2 u_j
                              +2\sum_{i<j<k}u_i u_j u_k .
\]
In a single variable the nonconstant part of \(4P\) is
\[
                   u_i(4-\sum_{j\ne i}u_j)^2+u_i^2\sum_{j\ne i}u_j .
\]
These are nonnegative masses at exponents 1 and 2 for **all** real remaining coordinates. The doubled side means \(u_j=0\), the original means \(u_j=1\). With i doubled spectators the masses for P are \(((1+i)^2/4,(3-i)/4)\). Their totals run from 1 to 4. This saturates the factor 32 after restoring the volume. This polynomial is an example in the limiting inequalities, without a claim of realizability by Wilson spectra. The separate representations and axis symmetries alone cannot lower the endpoint constant.

The checker uses exact integers and fractions for this profile and the scalar recursion. The optional argument integral adds an independent mpmath spot check of the kernel and (7). No quadrature forms part of the proof.

# The second term for Condon's Deninger specialization

For $D(X,Y)=1+X+X^{-1}+Y+Y^{-1}$ put $\Delta_n=m(D(z,z^n))-m(D)$. Condon's numerical experiment in §9.3 of the arXiv text suggested a six-periodic coefficient of $n^{-3/2}$ and tentatively suggested that the residual decays faster than every power. The following calculation gives the six coefficients and a nonzero term of order $n^{-5/2}$ on $6\mid n$. [Condon, primary text](https://arxiv.org/pdf/1111.0241)

Put $c=2/\sqrt3$, $K_0=\sqrt{2/(\pi c)}$, $\psi_n=2\pi n/3+(n-1)\pi$, and use the function $P$ from the [directional formula](README.md). Then
\[
 n^{3/2}\Delta_n=-K_0P(\psi_n)+o(1).
\]
Writing $\eta(s)=\sum_{j\ge1}(-1)^{j-1}/j^s$, we have, through multiples of six,
\[
 \Delta_n=\frac{K_0\eta(3/2)}{\sqrt2\,n^{3/2}}
 -\frac{K_0}{\sqrt2\,n^{5/2}}
   \left(\frac{3\sqrt3}{16}\eta(5/2)-\frac{\sqrt3}{4}\eta(1/2)\right)
 +O(n^{-7/2}).                                                     \tag{1}
\]
The bracket is positive.

Translate both angular coordinates by $\pi$. The zero set becomes $\cos u+\cos v=1/2$, an oval around the origin, with right boundary $u=g(v)=\arccos(1/2-\cos v)$, $|v|\le 2\pi/3$, and left boundary $-g(v)$. The gradient never vanishes there. Its curvature has positive numerator $\cos u\sin^2v+\cos v\sin^2u=(1-\cos u\cos v)/2$. Thus precisely the two support patches from the Fourier proof apply. Translation introduces the factor $(-1)^{j(n-1)}$ at frequency $j(n,-1)$.

Use the horizontal normal coordinate $u-g(v)$ on the right patch. The Fourier transform of the cutoff logarithm supplies $-\pi/(jn)$ to all algebraic orders for $j>0$. The remaining phase is $f(v)=g(v)-v/n$ at frequency $\lambda=jn$. Set $g_0=2\pi/3$, $q=1/(4\sqrt3)$. Direct expansion of $\cos g(v)=1/2-\cos v$ gives
\[
 g(v)=g_0-cv^2/2+qv^4+O(v^6).
\]
Its shifted maximum has $v_*=-1/(cn)+O(n^{-3})$,
\[
 H_n=n f(v_*)=ng_0+\frac{e}{n}+O(n^{-3}),\quad e=\frac{1}{2c}=\frac{\sqrt3}{4},
 \qquad -f''(v_*)=c+O(n^{-2}).
\]

At the unshifted maximum the first stationary correction relative to the leading Gaussian integral is $iB/\lambda$, where $B=3q/c^2=3\sqrt3/16$. Indeed the quartic term contributes $-i\lambda q$ times the fourth Gaussian moment $-3/(\lambda c)^2$, obtained by differentiating the oscillatory Gaussian integral twice with respect to $c$. This Taylor computation is justified by the local quadratic change of variable in stationary phase. At the shifted maximum the same coefficient is $iB_n/\lambda$ with $B_n=B+O(n^{-1})$: it depends smoothly on the derivatives through fourth order of $f$ and on the nonzero Hessian. Choose the amplitude identically one near all these maxima. The error inside the stationary factor is $O((jn)^{-2})$ uniformly in $j,n$ for large $n$, by the quadratic change of variable with two further Taylor terms. The left patch supplies the complex conjugate. With $S(T)=\sum_{j\ge1}\sin(jT-\pi/4)/j^{5/2}$, summation as in the main proof gives
\[
 \Delta_n=-K_0 n^{-3/2}
    \big[P(T_n)+B S(T_n)/n+O(n^{-2})\big],\qquad T_n=H_n+(n-1)\pi .
\]
Here the $O(n^{-2})$ change in curvature multiplies a uniformly bounded series. Continuity of $P$ suffices for the six-periodic leading term.

For $6\mid n$, $T_n=\pi+e/n+O(n^{-3})$ modulo $2\pi$. Near $\pi$ both series are smooth: for any $s>0$ the continuation of $\sum e^{ijT}/j^s$ there is given by $\Gamma(s)^{-1}\int_0^\infty t^{s-1}e^{iT}/(e^t-e^{iT})\,dt$, first by a radial limit and then by dominated differentiation. At $\pi$,
\[
 P(\pi)=-\eta(3/2)/\sqrt2,\qquad P'(\pi)=-\eta(1/2)/\sqrt2,\qquad
 S(\pi)=\eta(5/2)/\sqrt2.
\]
The derivative also follows by locally uniform convergence of the once differentiated series. Taylor expansion yields (1).

For a rational sign certificate, $\eta(5/2)\ge1-1/(4\sqrt2)$. Euler's alternating-series transform bounds
\[
 \eta(1/2)\le \tfrac12+\tfrac14(1-1/\sqrt2)
                   +\tfrac14(1-2/\sqrt2+1/\sqrt3).
\]
Indeed its $j$th forward difference (with the positive convention) is the integral of $(1-e^{-t})^j$ against the probability measure $e^{-t}dt/\sqrt{\pi t}$. The differences decrease in $j$, and the Euler weights are $2^{-j-1}$ by summing the geometric series inside the integral. Using $707/1000<1/\sqrt2<708/1000$ and $1/\sqrt3<578/1000$ gives $\eta(1/2)<(3/4)\eta(5/2)$. The [exact arithmetic check](verify_stationary_coefficients.py) also reconstructs the local coefficients and verifies this separation.

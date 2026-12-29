# The weighted argument with a directional derivative bound

Let $p$ be the origin in a small smooth coordinate box, $g$ smooth Lorentzian, $B=\partial_t$ one **timelike** coordinate vector there. The symbol $t$ here does not denote stationary time. Use finite smooth scalar arrays $W,Q$, possibly complex, satisfying
$$
 |\Box_g W|+|LQ|\le C(|W|+|\partial W|+|Q|), \tag{1}
$$
where $L$ is a smooth vector field. One can omit $Q$ and the transport equation. Suppose $W,Q$ vanish for $f<0$, with $f(0)=0$, $df$ spacelike and $Lf>0$ at zero. If no transport equation is present the condition involving $L$ is omitted.

Let $A:[1,\infty)\to[1,\infty)$ be nondecreasing, with $A(s)^2=O(s)$ as $s\to\infty$. Assume
$$
 \int_2^\infty\frac{ds}{s A(s)^{2/3}}=\infty,\qquad
 \|\partial_t^j W\|_{L^2(\text{box})}
 \le C^{j+1}(j A(j))^j\quad(j\ge1). \tag{2}
$$
No corresponding derivative assumption is made on $Q$, the coefficients, or $f$.

**Theorem.** The arrays vanish on a neighborhood of zero.

## 1. Variance and the wave operator

Choose a polynomial $\phi$ of degree at most two with $\phi(0)=0$, $d\phi(0)=df(0)$, and $\phi\ge f+c|x|^2$ near zero, where $x$ denotes all coordinates. This is possible by Taylor's theorem. Shrink the box so $|d\phi|_g^2>0$ and $L\phi>0$ there in the transport case. Use a smooth cutoff $\chi$ supported in the box, equal to one near zero. Let
$$
 v_\tau=\chi e^{-\tau\phi}W,\quad H(\tau)=-\log\|v_\tau\|_2,\quad
 d\mathbb P_\tau=e^{2H}|v_\tau|^2\,d\mathrm{vol}_g .
$$
All $L^2$ norms use positive densities and ordinary Euclidean component norms. A bounded positive change of density is harmless for the inequality in (2). If $W$ vanishes near zero, so does $Q$ by normal transport and Gronwall on a smaller box. Suppose then $W$ does not vanish in any neighborhood. In particular $H$ is well defined and $H=o(\tau)$, by using a fixed positive mass arbitrarily near zero. Cutoff errors on the support of derivatives of $\chi$ are $O(e^{-c_0\tau-H})$ with any fixed polynomial losses absorbed by decreasing $c_0>0$.

Let $m=H'$ and $V=-H''/2$ be the mean and variance of $\phi$ for $\mathbb P_\tau$. These identities follow by differentiation under the integral. Use the nonnegative increasing function
$$
 G(\tau)=H(\tau)-\tau H'(\tau)-H(0),\qquad G'=2\tau V .
$$
Since $H=o(\tau)$ and $m\ge0$, we have $G=o(\tau)$ and
$$
 \int_1^\infty \frac{G(\tau)}{\tau^2}\,d\tau <\infty . \tag{3}
$$
Indeed the derivative of $(H-H(0))/\tau$ is $-G/\tau^2$.

Equation (1) implies
$$
 1 \le C V\left(\tau+\frac{e^{2H}}{\tau}\|\partial_t v_\tau\|_2^2\right) \tag{4}
$$
for large $\tau$. This is the [single derivative variance estimate](../TimelikeTubes/Width.md). To recall the argument, transport controls $\tau\|\chi e^{-\tau\phi}Q\|$ by $C(\|\partial v_\tau\|+\tau\|v_\tau\|)$, hence the same bound holds for the conjugated wave operator on $v_\tau$. Its symmetric part is $\Box_g+\tau^2|d\phi|_g^2$ and its skew part is $2\tau\nabla\phi+\tau\Box_g\phi$, with the gradient acting by differentiation. The real energy pairing controls $\|\partial v_\tau\|^2$ by $C(\|Bv_\tau\|^2+\tau^2\|v_\tau\|^2)$ since $g^{-1}+C_1B\otimes B$ is positive definite for large $C_1$. The symmetric-skew cross term is bounded by $C\tau(\|\partial v_\tau\|^2+\tau^2\|v_\tau\|^2)$ by integration by parts. Thus the squared norm of differentiation by $\nabla\phi$ is bounded by $C(\|Bv_\tau\|^2/\tau+\tau\|v_\tau\|^2)$. Integrate the divergence of $(\phi-m)|v_\tau|^2\nabla\phi$ and use Cauchy–Schwarz and the lower bound on $|d\phi|_g^2$ to get (4).

## 2. Localization by the residual logarithmic size

We prove
$$
 e^{2H}\|\partial_t v_\tau\|_2^2
 \le C\left[\tau^2+A(C\tau)^2\big((1+G)^2+\tau^2 V\big)\right]. \tag{5}
$$
Replacing $G$ by $H$ can lose the result. The quantity to localize is
$$
 b(x)=H-\tau\phi(x),\qquad
 \mathbb E_\tau b^2=(G+H(0))^2+\tau^2 V .
$$
This also handles weights that vary in the differentiated coordinate. In particular no tangency assumption on $B$ is needed.

Work first in $\phi\le\epsilon$ with $\epsilon>0$ small. The rest contributes an exponentially small error for the first derivative. Cover the values of $b$ by $[-2,2]$ with scale $k=1$, and on either side $k\le |b|\le 2k$ with $k=2,4,8,\ldots$. Keep only sets attained on $\operatorname{supp}(\chi W)\cap\{\phi\le\epsilon\}$. Thus $k\le C\tau$, in fact for large $\tau$ we have $k\le 2\epsilon\tau$ since $H=o(\tau)$ and $\phi\ge0$ where $W$ is supported. For each interval use a slightly enlarged interval $I_k^*$, increasing it by $k/4$ on both sides. These enlargements have bounded overlap and $k\le C(1+|b|)$ on each of them. The two signs are indexed separately. Choose $\epsilon$ small enough that on every enlarged set where $W$ is supported in the box, $\chi=1$. This follows from $\phi\ge c|x|^2$ there and $\phi\le (|H|+3k)/\tau$.

Use a smooth cutoff $\theta_k$ of the **scalar variable** $b$, equal to one on the interval, supported in $I_k^*$, $0\le\theta_k\le1$, with $|\theta_k^{(j)}|\le C^j$ for $1\le j\le k$. For instance enlarge the indicator first by $k/8$, then convolve with $k$ identical smooth probability kernels supported in $(-1/16,1/16)$. Each differentiated factor costs the fixed $L^1$ norm of the first derivative of that kernel. This does not prescribe bounds above order $k$.

Put $w=e^H v_\tau$ and $w_k=\theta_k(b)w$, extended by zero. On the relevant support $w_k=\theta_k(b)e^b W$. Smoothness across the zero region ensures there are no derivatives of $\chi$ to control in this formula. In Lebesgue measure, with constants comparable for the metric density,
$$
 \|\partial_t^k w_k\|_2 \le e^{C k}\left(C(\tau+k A(k))\right)^k. \tag{6}
$$
Indeed all derivatives through order $k$ of $\theta_k(b)e^b$ with respect to its scalar argument are bounded by $C^j e^{3k}$ at order $j$. The first two $t$ derivatives of $b$ are $O(\tau)$ and the rest vanish. The chain rule at order $j\le k$ has, for $i$ second derivatives, coefficients
$$
 \frac{j!}{(j-2i)!\,i!\,2^i}.
$$
Summing after factoring out $(C\tau)^j$ costs at most $\exp(C j^2/\tau)\le e^{C'k}$ since $k\le C\tau$. For the remaining factors apply Leibniz and (2) with $A(j)\le A(k)$. This proves (6).

One-dimensional Fourier interpolation in $t$ gives
$$
 \|\partial_t w_k\|_2\le
 C(\tau+kA(k))\|w_k\|_2^{1-1/k}
 \le C'(\tau+kA(k))\big(\|w_k\|_2+e^{-k}\big). \tag{7}
$$
The case $k=1$ uses (6) directly. For $k\ge2$ split at $\|w_k\|_2=e^{-k}$. On each original bin $\partial_t w_k=\partial_t w$. Sum the squared bounds. The errors with $e^{-2k}$ sum to $O(\tau^2)$ since $A(k)^2=O(k)$. The $\tau^2$ terms multiplied by $\|w_k\|^2$ also sum to $O(\tau^2)$ by bounded overlap and normalization, while the $k^2 A(k)^2$ terms are bounded by $C A(C\tau)^2(1+\mathbb E_\tau b^2)$. This gives (5).

## 3. The divergence threshold

Equations (4) and (5) give
$$
 1\le C V\left(\tau+\frac{A(C\tau)^2(1+G)^2}{\tau}
                        +\tau A(C\tau)^2 V\right).
$$
If $V\ge1/\tau$ then $G'\ge2$. Otherwise the last term in parentheses is $O(\tau)$ by the assumed growth of $A$. In both cases
$$
 G'(\tau)\left(1+\frac{A(C\tau)^2(1+G(\tau))^2}{\tau^2}\right)\ge c_1>0 .
$$
Integrate on $[s/2,s]$ and use monotonicity of $A,G$. With $h=(1+G(s))/s$ this yields
$$
 h+4 A(Cs)^2 h^3\ge c_2>0.
$$
Since $h\to0$, we have $h\ge c_3 A(Cs)^{-2/3}$ for all sufficiently large $s$. This contradicts (3) by the integral in (2), proving the theorem.

In particular $A(j)=(\log(e+j))^\beta$ is admissible for $0\le\beta\le3/2$. At the endpoint one may also multiply by $(\log\log(e^e+j))^\gamma$ for $0\le\gamma\le3/2$. The estimate gives a sufficient class. It does not prove sharpness at the boundary of that class.

# A bounded convex domain in two complex dimensions with a Bergman kernel zero

**Theorem.** Put $a=3/4$. For every $0<e\le 2^{-256}$, the bounded domain
$$
 D_e=\{(z,w)\in\mathbb C^2:\ |z|+|w|<1,\quad
                 (1-e)|\operatorname{Im}z|+|w|<1-ae\}
$$
has an interior Bergman kernel zero. The [quantitative estimates](explicit.md) give this entire parameter range. Both defining functions are convex as functions of four real variables. More precisely, there is $0<x<1-e^2$ for which $K_{D_e}((x,0),(-x,0))=0$.

This answers Problem 5 in Harold Boas's survey. Boas, Fu and Straube found convex examples in dimension three and proved that the uncut two-dimensional domain above has zero-free interior kernel. Its kernel has a boundary zero at opposite points of the first coordinate disk. The second inequality changes the leading sign there. [Boas, *Lu Qi-Keng's problem*, Problem 5](https://haroldpboas.gitlab.io/preprints/zeroes-survey.pdf) · [Boas, Fu and Straube, *The Bergman kernel function: explicit formulas and zeroes*](https://arxiv.org/abs/math/9706202) · [Chen, question on convex domains in two dimensions](https://www.impan.pl/shop/en/publication/transaction/download/product/89399)

## The weighted disk

Write $r=|z|$, $f=1-r$, and
$$
 h=[ae+(1-e)|\operatorname{Im}z|-r]_+,\qquad f_e=f-h.
$$
Here $[x]_+=\max(0,x)$. For $0<e<1/2$, $h\le e(a-r)_+\le ae f$. Thus the base is the full unit disk, the fiber is $|w|<f_e$, and its change is supported in $r\le a$.

Use the disk Hilbert space of analytic functions with measure $f^2 dA/(2\pi)$, where $dA$ is planar Lebesgue measure. Write $k$ for its reproducing kernel and $k_e$ for the kernel after replacing $f$ by $f_e$. Averaging a holomorphic function over rotations of $w$ projects orthogonally onto the functions independent of $w$, preserving evaluation at $w=0$. Integration over the fiber gives
$$
 K_{D_e}((p,0),(q,0))=k_e(p,q)/(2\pi^2).
$$
The squared norm of $z^n$ at $e=0$ is $2/[(2n+2)(2n+3)(2n+4)]$. Summing the resulting orthogonal monomial series gives
$$
 k(p,q)=G(p\bar q),\qquad G(v)=12(1+v)/(1-v)^4.
$$

## Perturbation at opposite interior points

Let $P$ be the orthogonal projection onto the analytic subspace in the original disk measure. Let $T u=P(mu)$, where $m=1-f_e^2/f^2$. The two analytic spaces have equivalent norms, $T$ is self-adjoint, and $0\le T\le 2ae I$. Hence $(I-T)^{-1}k(\cdot,q)$ represents evaluation at $q$ in the new norm. For real $x=1-e^2$,
$$
 k_e(x,-x)=G(-x^2)+
 \int_{|z|<1} (2fh-h^2)G(x\bar z)G(-xz)\,\frac{dA(z)}{2\pi}
 +O(e^2).
$$
Indeed the remaining operator is $T(I-T)^{-1}T$. The vectors $Tk(\cdot,\pm x)$ each have norm $O(e)$, since $m$ is supported in $|z|\le a$, where $G(\pm x\bar z)$ is uniformly bounded. This localization makes the remainder uniform as $x\to1$.

The term $G(-x^2)$ is $O(e^2)$. The integral of the $h^2$ term is also $O(e^2)$. On the compact support of $h$, replacing $x$ by 1 in the two factors changes their product by $O(e^2)$. The fiber and domain are invariant under conjugation, so the kernel at two real points is real.

## Angular limit

Put $F(z)=\operatorname{Re}(G(\bar z)G(-z))$. For fixed $0<r<a$, the support of $h$ concentrates near the directions $\pm i$. On either half-circle write the angle as its central angle plus $\sqrt e\,u$. Then
$$
 h/e=\left[a-r-(1-e)r\frac{1-\cos(\sqrt e\,u)}e\right]_+
 \longrightarrow [a-r-ru^2/2]_+.
$$
On that half-circle $1-\cos t\ge 2t^2/\pi^2$. Thus nonzero integrands have $|u|\le\pi\sqrt{(a-r)/r}$ for $e<1/2$. After integration in $u$, the angular part divided by $e^{3/2}$ is bounded by a constant times $(a-r)^{3/2}/\sqrt r$. This bound is integrable against $r\,dr$, and $F$ is bounded on the support. Dominated convergence applies to both integrals. The integral of the limiting parabola over the real line is $(4\sqrt2/3)(a-r)^{3/2}/\sqrt r$.

At each of the two central angles,
$$
 F(\pm ir)=144\operatorname{Re}\frac{(1-ir)^2}{(1+ir)^8}.
$$
Including both angles, the disk measure and the factor $2f$ yields
$$
 \lim_{e\downarrow0}\frac{k_e(1-e^2,-1+e^2)}{e^{3/2}}
 =\frac{384\sqrt2}{\pi}\,I(a),\qquad
 I(a)=\int_0^a\sqrt{r(a-r)}(a-r)(1-r)
       \operatorname{Re}\frac{(1-ir)^2}{(1+ir)^8}\,dr.
$$

## Exact evaluation

For real $s>0$ the semicircle integral is
$$
 F_0(s)=\int_0^a\frac{\sqrt{r(a-r)}}{s+ir}\,dr
 =\pi\big(\sqrt{s(s+ia)}-s-ia/2\big)
$$
with the square root of positive real part. To obtain it, set $r=(a/2)(1+\cos\theta)$ and integrate $\sin^2\theta/(A+B\cos\theta)$ with $A=s+ia/2$, $B=ia/2$. The identity $\int_0^\pi d\theta/(A+B\cos\theta)=\pi/\sqrt{A^2-B^2}$ follows by substituting $t=\tan(\theta/2)$.

Write $p_j=[u^j](a+i(u-1))(1+i(u-1))(2-u)^2$, and define $b_j$ by
$$
 \sum_{j\ge0} b_j y^j=\sqrt{(1+y)(1+y/(1+ia))},\qquad b_0=1 .
$$
Substituting $u=1+ir$ in the rational factor of $I(a)$ expresses it as $\sum_{j=0}^4 p_j(1+ir)^{j-8}$ under the square-root weight and real part. Differentiating $F_0$ at $s=1$ under the integral therefore gives
$$
 I(a)=\pi\operatorname{Re}\!\left(\sqrt{1+ia}\sum_{j=0}^4 p_j(-1)^{7-j} b_{7-j}\right).
$$
For $a=3/4$, the sum equals $(-1657185831-2564576883i)/500000000000$ and $\sqrt{1+ia}=(3+i)/(2\sqrt2)$. Hence
$$
 I(3/4)=-\frac{240698061\,\pi}{100000000000\sqrt2},\qquad
 \lim_{e\downarrow0}\frac{k_e(1-e^2,-1+e^2)}{e^{3/2}}
 =-\frac{722094183}{781250000}.
$$
For all sufficiently small $e>0$, the kernel at the two displayed interior points is negative. It is positive at the origin. Continuity along the real path $x\mapsto((x,0),(-x,0))$ proves the theorem.

## Strongly convex domains with real-analytic boundary

Fix any of the parameters covered by the theorem. Write $R=|z|^2+|w|^2$ and let $t>0$. Define
$$
 u_t=\sqrt{|z|^2+t^2}+\sqrt{|w|^2+t^2},\qquad
 v_t=ae+(1-e)\sqrt{(\operatorname{Im}z)^2+t^2}+\sqrt{|w|^2+t^2},
$$
$$
 \rho_t=tR+\tfrac12\big(u_t+v_t+\sqrt{(u_t-v_t)^2+t^2}\big).
$$
The smoothed maximum in the second formula is convex and increasing in each argument. Both arguments are convex, so the real Hessian of $\rho_t$ is bounded below by $2t I$. The functions are real analytic. As $t$ decreases to zero, $\rho_t$ decreases to the maximum of the two original constraints (with $ae$ moved to the left). For small $t$, the sublevel $D_{e,t}=\{\rho_t<1\}$ contains the origin, and the gradient is nonzero on the level $1$ since any critical point minimizes this convex function. Thus the $D_{e,t}$ form an increasing exhaustion by bounded strongly convex domains with real-analytic boundary.

For a fixed negative pair from the theorem, Ramadanov's convergence theorem gives a negative kernel value on $D_{e,t}$ for all sufficiently small $t$. Conjugation preserves each approximant, so the kernel is real at every pair of real points. The diagonal kernel value at the origin is positive, and the straight paths from the origin to the two points lie in the approximant by convexity. Continuity gives an interior zero on each such domain. [Ramadanov's theorem, Chen, Theorem 1.4.1](https://arxiv.org/html/2611.22347v2#S1.SS4)

## Reproduction

Run `python3 verify.py` for an independent-of-formula fixed-point enclosure of the integral. It bounds each summand over its entire integration cell, including the square roots at the endpoints. Moving the cutoff from $3/4$ to $1/4$ makes the integral positive and gives a control with the opposite sign. Run `python3 independent.py` to reproduce the two signs and the exact leading coefficient from a contour residue using Gaussian rationals. The latter also verifies the finite-parameter sign from Cartesian slices of the perturbation at $e=2^{-256}$ and $e=10^{-6}$. [Independent finite-parameter proof](replay.md)

Both programs use the Python standard library. The literature notes distinguish the two-dimensional convex problem from related results. [Literature](literature.md) · [Unedited prior-art search](prior-work.md)

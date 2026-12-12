---
status: settled
summary: Quadratic integer pairing and quadratic images in the nonnegative integers are excluded by existing results and an elementary rank-one argument.
---

# Quadratic polynomials on the full integer lattice

For a rational polynomial on $\mathbb Z^2$, either proposed image $\mathbb Z$ or $\mathbb N$ forces integer values. Keep the two problems separate. Surjectivity onto the nonnegative integers does not require injectivity.

## Bijections onto the integers

There is a short argument for the full lattice that also excludes rational pairing in degree at most two. Write $f=Q+L+c$ with $Q$ homogeneous quadratic and $L=ax+by$ rational linear. Clear denominators in $(b,-a)$ to obtain a nonzero integral vector $v$, taking $v=(1,0)$ when $L=0$. Then $f(v)=f(-v)$, a collision already in $\mathbb Z^2$ even without integer-valuedness. On the first quadrant the two points need not both be available. There the [Fueter–Pólya theorem](https://arxiv.org/abs/1512.08261) classifies all quadratic packing polynomials, including the parabolic and axis-degenerate cases.

[Gjaldbæk, Theorem 2](https://arxiv.org/pdf/2102.03392#page=3) rules out injectivity of an integer-valued quadratic of nonzero discriminant even on lattice points in an affine convex cone.

For discriminant zero, a nonzero quadratic part has a primitive integral null vector. Complete it to a unimodular basis, using the null vector as the second column. In these coordinates the polynomial is $g(u)+cv$, where $g$ is integer-valued and $c$ is an integer by differencing. If $c=0$, changing $v$ preserves the value. Otherwise two distinct $u$ give the same residue of $g(u)$ modulo $|c|$, so their vertical lines have identical images. An affine polynomial also has a nonzero integral kernel direction for its linear part.

## Related results on sectors

For a quadratic packing polynomial on $0 \le y \le \alpha x$ with leading part $(Ax^2+2Bxy+Cy^2)/2$, [Gjaldbæk, Theorem 5 and Corollary 6](https://arxiv.org/pdf/2102.03392#page=7) give $\alpha=A/(1-B)$ and exclude irrational slopes. Writing the leading part as $r(px-my)^2/2$ gives the same slope $rp^2/(1+rpm)$. Thus a degree-two theorem for arbitrary polar sectors would already imply the rational-slope clause by taking angles $0$ and $\arctan\alpha$. The higher-degree question remains separate.

## Image equal to the nonnegative integers

[Xiao and Yamagishi, Corollary 5.3](https://arxiv.org/pdf/2307.05712#page=17) cover **all** rational quadratics, including positive definite ones. A polynomial bounded below takes only $O(N/\sqrt{\log N})$ distinct values in $[N,2N]$. Their Theorem 1.5 addresses degree four, and [Xiao](https://arxiv.org/abs/2310.20021) treats degree six. These results concern the image on the full lattice, so they do not resolve uniqueness of pairing polynomials on the first quadrant.

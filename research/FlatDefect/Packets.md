# A single smooth test tensor

Here is a way to check that the central-component obstruction is not a consequence merely of the singly weighted linearized equations along the tested sequence. The tensor constructed here is **not** the difference of two vacuum metrics. It can be made arbitrarily small in any prescribed finite number of smooth norms.

Use the [Kasner product](../ResonantTransfer/README.md#1-slab-and-labels) near $s=0$, with $d\rho=(1+s)^2ds$ and proper distance zero there. Take
$$
 r_j=2^{-j},\quad \lambda_j=2^{4j},\quad
 k_j^\pm=(\pm\lambda_j,\ \pm\lambda_j(1+r_j)^3,\ \lambda_j),\qquad
 K_j=(0,0,2\lambda_j).
$$
All three labels are integral. The limiting target is $\nu=2dy$, so $a=1$, $N=dy$, $L=d\theta+dx$ and $U=\partial_t$. Choose $L'=(dx-d\theta)/2$. The weight is exactly $W_j=e^{-\lambda_j s}$.

## 1. Linear packets

On a sufficiently short fixed slab starting to the left of zero, use the positive normal rate for $k_j^\pm/\lambda_j$. Its integral from $r_j$ in the $s$ coordinate is
$$
 f_j(s)=\int_{r_j}^s\sqrt{1+(1+r_j)^6-(1+\sigma)^6}\,d\sigma.
$$
For all large $j$, $f_j'(r_j)=1$, $f_j''(r_j)=-3(1+r_j)^5$, $f_j'$ is between $1/2$ and $3/2$ and $-f_j''$ is bounded above and below by positive constants. For each label take an exact linearized vacuum solution with positive Fourier coefficient
$$
 V_j^\pm(s)=e^{\lambda_j f_j(s)}(A_j^\pm(s)+O(\lambda_j^{-1})).
$$
Here $A_j^\pm$ are smooth transported polarizations with uniformly bounded derivatives, whose values at $r_j$ converge to $H_0(1,1)$ and $H_2(-1,1)$ respectively in the basis of [the finite calculation](README.md#explicit-finite-interactions). The error after a scaled proper derivative is also $O(\lambda_j^{-1})$ inside the exponential, using $\partial_\rho f_j\,A_j^\pm$ as the leading coefficient of $\lambda_j^{-1}\partial_\rho V_j^\pm$. For details, choose nearby transverse trace-free tensors at $r_j$ by the smooth spacelike projections, transport them back to the fixed left slice and impose the linear constraints there by [Construction §2](../ResonantTransfer/Construction.md#2-solving-the-initial-constraints). At one nonzero mode this requires just the surjective symbols and no nonlinear existence theorem. The constraint correction is $O(\lambda_j^{-1})$ in scaled pair norm after removing the exponential. [Propagation §§1–2](../ResonantTransfer/Propagation.md) gives the displayed bounds and [Construction §1](../ResonantTransfer/Construction.md#1-equations-and-constraints) propagates the constraints. The estimates are uniform in this compact family away from turning. The linear ordinary differential equation gives bounds $C_b\lambda_j^b e^{\lambda_j f_j}$ on each fixed order $b$ derivative of the full mode.

For a fixed smooth cutoff $\gamma$ supported on $(-1/10,1/10)$ and equal to one on $[-1/20,1/20]$, take the real tensor
$$
 u=\sum_{j\ge j_0} e^{-\lambda_j r_j/2}
 \gamma((s-r_j)/r_j)
 \left(V_j^+e^{\mathrm i k_j^+\cdot x}+V_j^-e^{\mathrm i k_j^-\cdot x}
       +\text{complex conjugates}\right)
$$
where $x$ in the exponent denotes the triple of angles. The supports are disjoint and $|f_j|\le 3r_j/20$ on them. This gives smoothness and infinite-order vanishing on the left by the derivative bounds, and the asserted smallness by increasing $j_0$.

## 2. Testing the sequence

For weight $W_j$, put $b_j=\lambda_j r_j=8^j$. On the $j$-th packet the weighted amplitude is
$$
 e^{-3 b_j/2}\exp\big(\lambda_j(f_j(s)-(s-r_j))\big).
$$
After removing the constant factor there is a Gaussian bound $e^{-c\lambda_j(s-r_j)^2}$ and, on writing $z=\sqrt{\lambda_j}(s-r_j)$, the remaining factor tends to $e^{-3z^2/2}$. The cutoff transitions are exponentially small in $\lambda_j r_j^2=4^j$. The other packets, including any fixed number of derivatives, are negligible. Indeed, up to polynomial factors in $\lambda_i,\lambda_j$, their weighted bounds are
$$
 \exp\big(-7b_i/20-9\lambda_j r_i/10\big).
$$
For $i<j$ the last term alone costs at least $1.8b_j$, and for $i>j$ the first costs at least $2.8b_j$ and grows geometrically. Therefore
$$
 \varepsilon_j\sim C e^{-3b_j/2}\lambda_j^{-1/4},\qquad C>0
$$
in (1) of Weighted, by angular orthogonality and dominated convergence. Orthogonality also separates the complex conjugate labels. The linearized equations hold exactly in the core of each packet. The estimates give (3) of Weighted to all orders along this sequence, even after any fixed number of scaled derivatives. With the same single weight the full Ricci error divided by $\varepsilon_j$ is also superpolynomially small by the smooth-product estimate (2) there.

In the normalized $Y_j$, the angular labels divided by $\lambda_j$ converge to $N\pm L$ and their negatives. The scaled derivative $d\partial_\rho Y_j$ tends to zero in $L^2$, since the leading terms cancel at $r_j$ and the rate difference is $O(|s-r_j|)$. Thus all limiting Fourier mass is finite with zero scaled normal frequency. At the sum $K_j$ the only non-negligible pair is $k_j^+,k_j^-$ in both orders. Plancherel in the radial coordinate and the common limiting positive Gaussian give a nonzero common scalar times
$$
 H_0(1,1)\otimes H_2(-1,1)
$$
at the first atom, and its transpose at the second. More explicitly the scalar is $C^{-2}\langle N+L\rangle\langle N-L\rangle\int_{\mathbb R}e^{-3z^2}dz$, since $d\rho/ds\to1$ and the chosen angular coefficients each have unit leading amplitude in their indicated basis. Scaled normal derivative convergence also justifies the two bracket weights.

The output on $(U,U)$ in (4) of the finite calculation is $-2$ for each order of the pair before dividing by the brackets. It has no competitor and violates (3) of the theorem. This construction shows why a linear approximation at all algebraic orders along the sequence can miss the obstruction. It makes no claim about full equations between the tested scales.

# The sharp angular logarithm for sideways wave continuation

For smooth systems on compact transverse tori, how far beyond angular analyticity can one guarantee continuation by controlling just the angular derivatives of the solution? The exponent $3/2$ in [LogarithmicWaveContinuation](../LogarithmicWaveContinuation) is optimal, even at a totally geodesic torus. The counterexample has a fixed analytic principal part and a Hermitian potential with the same angular derivative bounds as the solution.

## Result

Let $x,y$ have period one and put

$$
P=\partial_r^2+\partial_x^2-(1+r^2)\partial_y^2 .
$$

For **every** $\beta>3/2$ there exist a smooth complex two-vector $u$, a smooth Hermitian two-by-two potential $V$, and $D,R>0$ with the following properties.

* Both arrays vanish for $r\le0$.
* $Pu=Vu$ and $u$ is nowhere zero on $0<r<R$.
* Every entry $f$ of both arrays satisfies, uniformly on the entire cylinder,
  $$
  |\partial_y^k f|\le (D k\log^\beta(k+2))^k,\qquad k=1,2,\ldots.
  $$

Taking real and imaginary parts gives a four-component real system with symmetric potential. The principal metric $dr^2+dx^2-(1+r^2)^{-1}dy^2$ makes $r=0$ a timelike torus with zero second fundamental form. Both null rulings stay on the torus. The derivative in $r$ of the principal symbol on covectors $(0,1,\pm1)$ is $-2r$. In particular the first normal jet vanishes at the interface and the sign on the positive side is unfavorable for continuation from $r<0$.

The Lean theorem `invisible` is the existence statement above in complex notation. The threshold interpretation uses the positive result `ultradifferentiable` in the linked package. Indeed on a closed subcollar $V$ is bounded and the real components obey the required joint error bound. At $\beta=3/2$ the squared norm hypothesis there follows from the pointwise bounds by summing over components, changing the exponential constant. The two theorems concern **solution** regularity. The corresponding threshold for regularity of the potential alone is a different question.

## Comparison with the literature

* For smooth counterexamples of Alinhac and Alinhac–Baouendi, see [Laurent and Léautaud](https://arxiv.org/abs/2307.02155), Theorems 2.23–2.24.
* [Filippas, Laurent and Léautaud](https://hal.science/hal-05830608), Theorem 1.3, and [part II](https://arxiv.org/abs/2612.30996), Theorem 1.3, construct invisible solutions and potentials of time Gevrey order $1+\varepsilon$ for any fixed $\varepsilon>0$. Part II, Remark 1.10 and Corollaries 2.6 and 3.1, also supplies periodic examples.
* [Liao, Lü, Zhang and Zheng](https://arxiv.org/abs/2610.25327v3), Theorem 2.1 and Proposition 4.1, obtain **real scalar** periodic counterexamples with joint Gevrey estimates and give a global construction under geometric control. Their local annular method and the disk constructions above exploit transitions between exact modes in regions where the smaller amplitude is negligible.

Here the new feature is the **exact logarithmic endpoint** in one direction for a general system. For each fixed $\beta$, the displayed bounds are finer than Gevrey $1+\varepsilon$ for every $\varepsilon>0$. A family of examples indexed by a positive Gevrey loss gives no such uniform estimate. We use a shrinking mesh at the summability threshold, dyadically growing logarithmic amplitudes, and integer frequencies adapted to the quadratic turning of the symbol. Separating adjacent modes into two channels admits an elementary self-adjoint correction. The construction makes no claim about a real scalar potential, joint estimates in the radial variable, or observability on bounded domains.

## Construction and proof map

1. **Mesh and frequencies.** In `Mesh.lean` let $p=\min(2,(1+2\beta)/4)>1$. Up to an initial index shift $J$, take $d_j=(j+J)^{-p}$ and $s_j=\sum_{k\ge j}d_k$. Write $B_j=10^{12} 2^j/d_j$. The estimate $1\lesssim(j+1)^{2\beta}s_jd_j^3$ permits frequencies $m_j,n_j\in2\pi\mathbb Z$ of size at most $C 2^j(j+1)^\beta$ with
   $$
   B_j^2\le n_j^2s_jd_j\le4B_j^2,\qquad
   \frac{B_j^2}{5500}\le Q_j(s_j)\le \frac{B_j^2}{5000},\qquad
   Q_j=m_j^2-(1+r^2)n_j^2 .
   $$
   `Frequencies.lean` proves the rounding and turning estimates.
2. **Exact wave packets.** `Riccati.lean` and `Parameters.lean` construct logarithmic derivatives $a_j'=Q_j-a_j^2$ on slightly enlarged stages $[s_{j+1},s_j]$. A bounded truncation gives existence and invariant bounds remove the truncation. The slopes stay in $[B_j/200,4B_j]$. Near the inner end $a_j\ge B_j/2$, while near the outer end $a_j\le B_j/16$. Since $B_{j+1}\le4B_j$, adjacent slopes differ by at least $B_j/4$ on their overlap, with the outer packet growing faster. `Phase.lean` integrates the slopes and arranges $F_j=F_{j+1}$ at $s_{j+1}$ for the positive amplitudes $F_j$. Each $F_jZ_j$ with $Z_j=e^{i(m_j x+n_j y)}$ solves the free equation on its stage.
3. **Switches.** `Cutoffs.lean` and `Radial.lean` use a fixed smooth step on either side of each seam, over distances from $d_j/(2\cdot10^6)$ to $d_j/10^6$ at the edge $s_j$. A packet is cut only when its amplitude divided by that of the uncut neighbor is exponentially small in $2^j$. One channel contains even packets and the other odd packets. Where packet $i$ is cut by $\chi_i$ and packet $j$ is uncut, write $T=F_i/F_j$ and $A=(\chi_i''+2a_i\chi_i')T$. In channel order $(i,j)$ use
   $$
   V=\begin{pmatrix}0&A Z_i\overline{Z_j}\\
     A Z_j\overline{Z_i}&-A\chi_i T\end{pmatrix}.
   $$
   `Matching.lean` verifies the cancellation behind this formula.
4. **Smooth extension.** `Growth.lean`, `Size.lean` and `Rates.lean` control all fixed-order radial derivatives by $C_k^{j+1}e^{-2^j}$ for the cut amplitudes and the potential coefficients. `Plane.lean` and `Series.lean` give the full smooth sums. `LogScale.lean` spends half of the decay to control angular derivatives, using $x=2^j/k$, $j+1\le4\log(k+2)(1+x)$ and boundedness of $x(1+x)^\beta e^{-x/2}$. `Periodic.lean` transfers these estimates to the cylinder.
5. **Assembly.** `Channels.lean` and `Interaction.lean` verify Hermiticity and the full equation by matching the adjacent Fourier phases. On every stage the uncut packet is the only contribution in its channel and never vanishes. `Solution.lean` sums the residuals, takes a common constant for all entries and restricts the equation to $0<r<s_1$ to avoid the exterior cutoff.

This model tests continuation estimates for general systems, as motivated by photon surfaces in stationary vacuum rigidity. A vacuum metric imposes additional nonlinear equations on the coefficients, and a returning photon arc can also have lateral vanishing strips. Neither is part of this counterexample.

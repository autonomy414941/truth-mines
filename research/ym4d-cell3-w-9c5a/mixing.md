# The color-odd Wilson observable has a signed energy component

30 December 2026, w-9c5a. Proof for review. We evaluate a mixed cubic–quadratic covariance in the **actual** bulk Wilson law by [the signed expansion](odd.md). This gives a strictly nonzero first coefficient, including for a fully signed-permutation invariant stencil. There is power mixing with the quadratic observable. Subtracting its leading component removes the signal at this order. A nonzero answer without specifying the scales and subtraction would be an inadequate test of physical non-collapse.

## 1. Result and normalizations

Use the hypotheses of (2) in the signed expansion, $g=B^{-1/2}$, $F_{ij}=g^{-1}\operatorname{Im}U_{ij}$ with base at the argument and $F_{ji}=-F_{ij}$. Use
\[
 Q=\det(F_{12},F_{23},F_{31}),\qquad E=\sum_{\mu<\nu}|F_{\mu\nu}|^2.
\]
For imaginary quaternions the determinant is minus one half of the fundamental trace of the ordered product. Averaging $Q$ over the four coordinate triples gives $-\tfrac1{48}\sum_{\mu,\nu,\rho}\operatorname{tr}(F_{\mu\nu}F_{\nu\rho}F_{\rho\mu})$. We may further average over independent signs of all the axes, with each plaquette traversed from the stated base.

With $p$ uniform on $[-\pi,\pi]^4$, define $x_i=2-2\cos p_i$, $s=\sum_i x_i$ and
\[
       Z_0=\mathbb E_p(1/s),\quad Z_1=\tfrac14\mathbb E_p(x_1x_2/s),
             \qquad M=\tfrac18-Z_0-\tfrac12 Z_1 < -\tfrac1{20}.
 \tag{1}
\]
Numerically $M\simeq-0.083824047$. For $y\ne0$ in the central box of that expansion,
\[
 \begin{split}
 \operatorname{Cov}(Q(0),E(y))
   &=g\,\frac{36 M}{\pi^4 |y|^8}
                     +O\big(g(1+|y|)^{-9}+B^{-3/5}\big),\\
 \operatorname{Cov}(E(0),E(y))
   &=\frac{36}{\pi^4 |y|^8}
                     +O\big((1+|y|)^{-9}+B^{-3/5}\big).
 \end{split}\tag{2}
\]
The same conclusions hold with either or both stencils averaged by signed permutations, or with $E$ replaced by $2B\sum_{\mu<\nu}(1-\operatorname{Re}U_{\mu\nu})$. Throughout $1\ll |y|=o(B^{1/80})$ the mixed covariance is eventually negative, uniformly in direction, and its ratio to the energy covariance is $g(M+o(1))$. Replacing $Q$ by $Q-g M E$ cancels this leading term. In particular the result does not survive every allowed change of composite field.

Write $C_{AB}(y)=\operatorname{Cov}(A(0),B(y))$. On the fourth axis, $y=t e_4$ in the same window, the unmixed $Q$ above satisfies
\[
 t^{12} C_{QQ}(y)\longrightarrow 6/\pi^6,\qquad
 \frac{\sqrt B}{t^2}\frac{C_{QE}(y)}{\sqrt{C_{QQ}(y)C_{EE}(y)}}
                       \longrightarrow \sqrt6\,\pi M .
 \tag{3}
\]
The limiting constants for the four-triple average, with or without the sign average, are $3/(2\pi^6)$ and $\sqrt{24}\,\pi M$, respectively. The unscaled ratio in (3) tends to **zero**. The $t$ here is in bare steps and grows only through a power of the inverse coupling. This gives neither a positive nor a zero value for the renormalized coupling at a fixed macroscopic separation.

## 2. Scalar response and its first moment

For an oriented face label $a$ including its base put $v_a=d^*G\delta_a$, $r_a=d v_a=\Pi\delta_a$, $\psi_a=\delta_a-r_a$, now for scalar links and faces. For scalar link fields $v,w$ let
\[
  \mathcal B(v,w)_p=\sum_{i<j}(\ell_i(v)\ell_j(w)-\ell_i(w)\ell_j(v)),
\]
where $\ell_i$ are the four ordered signed boundary links. Define
\[
 \tau_{abc}=\sum_{(i,j,k)\,\mathrm{cyclic}(a,b,c)}
                          \langle\psi_i,\mathcal B(v_j,v_k)\rangle.
\]
By polarization of (1) of the signed expansion the cubic tensor on three labels and colors is $\epsilon_{\alpha\beta\gamma}\tau_{abc}$ for the empty paths. Set $a=12,b=23,c=31$ at zero. A Wick contraction gives
\[
 C_{QE}(y)=12g
     \sum_{(i,j,k)\,\mathrm{cyclic}(a,b,c)}
     \sum_{\delta}\Pi_{\delta i}(y)\tau_{jk,\delta(y)}
                   +O(B^{-3/5}).
 \tag{4}
\]
Here $\delta$ runs through the six positive planes. The wholly local cubic contraction cancels the product of means. A cubic using both factors of a single squared component vanishes by antisymmetry. With two factors at zero and one remote, either remote factor can be used, and the remaining two-point contraction gives the color sum $6$. This also proves (4) for each individual remote plane before summation.

Fix $j=b,k=c$ and define the adjoint $\langle L(v,f),z\rangle=\langle f,\mathcal B(v,z)\rangle$. Put
\[
 u=v_b,\quad v=v_c,\qquad H=\mathcal B(u,v),\qquad
 J=L(v,\psi_b)-L(u,\psi_c)-d^*H .
\]
Then as a face field in the remote variable
\[
                  \tau_{bc,\cdot}=H+dGJ .
 \tag{5}
\]
This is just adjunction of the three summands. We have $H(x)=O((1+|x|)^{-6})$, $J(x)=O((1+|x|)^{-7})$ by the Green difference bounds, using a first difference on the product in $d^*H$.

The current $J$ has zero divergence. Indeed for a scalar site field $\lambda$, $(\Gamma\lambda)_{xy}=\lambda_x-\lambda_y$, the gauge identity in Section 4 of the signed expansion gives
\[
  \langle\psi_b,\mathcal B(v,\Gamma\lambda)\rangle
                             =-2\langle\psi_b,\lambda r_c\rangle .
\]
The two products of $r$ cancel in the difference and the remaining two terms agree since the bases coincide and $\Pi$ is symmetric. The $d^*H$ term already kills gradients. A cutoff affine test now gives $\sum J=0$, and a cutoff quadratic gives a skew first moment $M_{i j}=\sum_x x_i J_j(x)$. The possible extra diagonal term in the forward quadratic difference is zero by the mean. Cutoff errors vanish by the decay. On a finite torus divergence alone would allow a harmonic constant.

The moments of $d^*\delta_{ij}$ have entries $+1$ at $ij$, $-1$ at $ji$, zero elsewhere. Thus
\[
       \tau_{bc,\delta(y)}
          =\sum_{i<j}M_{ij}\Pi_{\delta,ij}(y)+O((1+|y|)^{-5}).
 \tag{6}
\]
To check the error, subtract $\sum M_{ij}d^*\delta_{ij}$ from $J$. The remainder has zero moments through order one and finite absolute second moment. Expand the order $-3$ kernel $dG$ through one difference on $|x|\le |y|/2$, with error $C(1+|x|)^2 |y|^{-5}$. On the tail the omitted affine terms cost $O(|y|^{-6})$ and the convolution costs the same by summing the kernel on the ball of radius $2|y|$ and then dyadic annuli. Include $H$ in this error.

By Section 2 of [the off-diagonal calculation](offdiag.md),
\[
 \Pi(y)=(\pi^2 |y|^4)^{-1}
         \bigwedge\nolimits^2(I-2\hat y\hat y^{\mathsf T})+O(|y|^{-5}).
\]
The leading matrix times $\pi^2 |y|^4$ is orthogonal. Hence the sum over $\delta$ in (4) selects precisely $M_{12}$ to leading order. The cyclic terms agree by permutation, with directed planes carrying their signs. This proves the first line of (2) once $M_{12}=M$ is checked. The second line is the Gaussian squared-component contraction $2\cdot3\cdot6$ with zero odd term. Replacing $E$ by the real-trace version costs $O(B^{-1})$ by the fixed plaquette moment bounds and the identity $|1-U|^2-|\operatorname{Im}U|^2=|1-U|^4/4$.

A signed reflection of the local $Q$ can be moved to the remote observable by the exact lattice symmetry, or by applying the preceding proof after relabeling the axes and periods. The remote squared planes only shift by bounded amounts and permute. The one-plane version of (4)–(6) then gives the same sum to the indicated accuracy. The same argument covers a signed average of $E$. For (3), all single internal pairs in a Gaussian determinant vanish by antisymmetry in color. Along the time axis the magnetic two-point block has positive unit leading matrix after scaling, and the three other triples each contain two negative electric signs. The determinant contraction has factor $6$, with zero leading term between different triples. Reflection within a triple gives the same leading field since each axis occurs twice. Equivalently one may transport positive faces from their shifted bases with bounded paths in (2) of the signed expansion, including the orientation signs. The six-factor test is even. Its mean-product correction from the two odd means is $O(1/B)$. This proves (3).


## 3. Fourier evaluation of the skew moment

Test $J$ against the link field $b_2(x)=x_1$, other components zero. Thus
\[
 M_{12}=\langle\psi_b,\mathcal B(v,b_{\rm link})\rangle
   -\langle\psi_c,\mathcal B(u,b_{\rm link})\rangle-\sum_x H_{12}(x),
\]
where $b_{\rm link}$ denotes that test to distinguish it from face $b=23$. Use Fourier transform with $e^{-ip\cdot x}$, set $z_j=e^{ip_j}$, $h_j=z_j-1$. The symbols of $u,v$ are
\[
       u=(0,-\bar h_3,\bar h_2,0)/s,\qquad
       v=(\bar h_3,0,-\bar h_1,0)/s .
\]
Use planes $i2$ with either orientation, $i\ne2$. With $X=\mathrm i\partial_{p_1}$ define
\[
 C_i(f)=h_i f_2-h_2 f_i,\qquad
 R_i(f)=X(2z_2 f_i-h_i f_2)+
          \mathbf1_{i=1}\{(1+z_2) f_i+f_2\}.
\]
These are the curl and the ordered boundary product against $b_{\rm link}$, respectively. In the latter the second and fourth signed test links are $x_1+\mathbf1_{i=1}$ and $-x_1$. Parseval gives the following integrand for the moment:
\[
 \begin{split}
 &\sum_{i\ne2}
    \big\{\overline{-\mathbf1_{i=3}-C_i(u)}R_i(v)
                      +\overline{C_i(v)}R_i(u)\big\}\\
 &\hspace{15mm}
 -\big\{-\overline{z_1u_2}(1+z_2)v_1+
                             \overline{u_2}(1-z_2)v_1\big\}.
 \end{split}\tag{7}
\]
For the unbounded coordinate weight first put it on the $\psi$ factor, which stays square summable, then integrate by parts off the origin. The surface term is $O(\epsilon^2)$ at radius $\epsilon$, since the sources are bounded in Fourier space and the link symbols are $O(1/|p|)$. This avoids assuming $x_i v$ square summable.

Write $e_j$ for the elementary symmetric polynomials in $x_i=2-z_i-z_i^{-1}$, so $e_1=s$. Average (7) over the independent signs of $p_i$ and then all 24 permutations. The resulting integrand is
\[
       -\frac1{2s}-\frac{e_2}{3s^2}+\frac{e_3}{48s^2}
          +\frac{e_2^2}{12s^3}+\frac{e_3}{2s^3}+\frac{e_4}{6s^3}.
 \tag{8}
\]
For reproducibility, multiply (7) by $4s^3$, differentiating first with $X=-z_1\partial_{z_1}+(z_1-z_1^{-1})\partial_s$ when $s$ is a formal variable. Replace each Laurent monomial $\prod z_i^{k_i}$ by $\prod T_{|k_i|}(1-x_i/2)$ using Chebyshev polynomials. Symmetrization then gives
$-2s^2-4s e_2/3+s e_3/12+e_2^2/3+2e_3+2e_4/3$.
The integrand changes sign, for example at $(4,0,0,0)$ and $(4,4,4,4)$ in the $x$ coordinates.

To integrate (8) let $I(f)=\sum_i((2-x_i)f_i+x_i(4-x_i)\partial_{x_i} f_i)$. Its integral is zero by the torus derivative of $2\sin(p_i)f_i$. Apply this to the four vectors with entries
\[
 f^{(1)}_i=1/s,\quad f^{(2)}_i=e_2/s^2,\quad
 f^{(3)}_i=(\partial_i e_3)/s^2,\quad f^{(4)}_i=(\partial_i e_2)/s .
\]
The puncture contributions vanish, even for $f^{(1)}$, by the extra sine and the three-dimensional surface factor. Direct expansion gives (8) equal to
\[
 \frac18-\frac1s-\frac{e_2}{48s}+
       \frac18 I(f^{(1)})-\frac1{48}\sum_{k=2}^4 I(f^{(k)}) .
\]
This proves (1) by symmetry. Finally $\mathbb E s=8$, $\mathbb E e_2=24$, $\mathbb E(e_2s)=240$. Strict Jensen gives $Z_0>1/8$, and Jensen with weight $e_2$ gives $\mathbb E(e_2/s)\ge24^2/240$. Thus $M<-1/20$, without any numerical integration.

`mixing_checks.py` and `odd_kernel.py` implement the Laurent reduction and the four identities exactly, compute the two constants independently by the heat integral using scaled Bessel functions, and compare with the real-space current and the full three-point response. The side-24 first moment is about $-0.083411$. The constant-mode check gives a counterexample to transferring the infinite-volume zero-mean implication to a periodic difference equation.

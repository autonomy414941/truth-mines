# Exact solutions through the level where the angular term vanishes

The main point is to let an earlier mode **cross** its turning curve before cutting it off. The two exponential rates below can then be very different. Use the notation of [Region](Region.md) for the geometry and of [Sharp face, Modes §1](../SharpFace/Modes.md#1-scales) with $\sigma=3/2$ there for the sequences. More explicitly, choose
$$
\begin{gathered}
  1\le D_j\le\min(j^2,A(e^j)^{2/3}),\qquad
  D_j\le D_{j+1}\le2D_j,\qquad
  2\le J_j\le j,\qquad J_j\le J_{j+1}\le2J_j,\qquad J_j\to\infty,\\
             \sum J_j^4/D_j<\infty .
\end{gathered}
$$
As in that argument this is possible by (3), using $\sum_{j\ge j_0}D_j^{-1}<\infty$ and increasing $J_j$ sufficiently slowly, now with a fourth power. Set
$$
 \begin{aligned}
 L_{j+1}&=J_j L_j,\qquad M_j=J_j^2 L_j,\qquad
       d_j=J_j^{4/3}/D_j,\qquad w_j=d_j/J_j^2,\qquad
       s_j=\sum_{i\ge j}d_i,\\
 m_j&=\lceil M_j/d_j^{3/2}\rceil,\qquad
       k_j=\operatorname{round}(m_j(a_0-s_j-w_j)),\\
 p_j&=(m_j,-k_j),\qquad h_j=a_0-k_j/m_j .
 \end{aligned}                                                   \tag{7}
$$
Take any positive initial $L_j$ and only use sufficiently large indices. Then $h_j=s_j+w_j+O(m_j^{-1})$, and the $h_j$ are strictly decreasing. Adjacent integral frequencies are linearly independent. We have $L_j\ge e^{2j}$ eventually and $\log m_j=O(j\log j)$. In particular $m_j w_j^{3/2}\sim L_j/J_j$, $m_j d_j^{3/2}\sim M_j$, and
$$
              M_j d_j=o(L_j),\qquad
              M_{j-1}/L_j=J_{j-1}\to\infty .                     \tag{8}
$$
The positive $d_j,w_j$ have polynomially bounded reciprocals. Adjacent $d_j$ are comparable. Suppress subscripts on $d,w,L,J,M,m,h$ within one mode.

## 1. The side $s\le h$

On $s_j-2d\le s\le h$ use (6) with constant data zero at the lower end and one at $h$. Write $v$ for the solution. Existence and uniqueness follow by the coercive divergence form, with smoothness up to the two circles by elliptic regularity. It is positive in the interior and $\le1$. By [Continuation §1](Continuation.md) its derivatives of each fixed order are bounded by a fixed polynomial in $m$. The continued solution is real.

There are two more estimates.
* On $s_j-3d/2\le s\le s_j-d/2$, $v$ and all fixed derivatives are bounded by $e^{-c M}$ for large indices.
* On $|s-s_j|\le4w/5$,
$$
                         v\ge e^{-C L/J}.
$$
Indeed on $s_j-2d\le s\le s_j-d/4$ the positive function
$\exp(\lambda(s-s_j+d/4))$ with $\lambda=c_1 m\sqrt d$ is a supersolution for sufficiently small $c_1$. Its image under the operator in (6) is nonpositive by the uniform coefficient bounds. It dominates both boundary values. The maximum principle gives the first estimate for values even on a slightly enlarged interval. For derivatives use interior elliptic estimates on balls of radius $1/m$, on which the rescaled coefficients including the zeroth order term are uniformly bounded in each fixed smooth norm. Polynomial losses are harmless. For the second estimate put $s_l=s_j-2w$. On $[s_l,h]$ use the subsolution
$$
   \frac{\exp(\lambda(s-s_l))-1}{\exp(\lambda(h-s_l))-1},
                         \qquad\lambda=C_1 m\sqrt w .
$$
For $C_1$ large its second derivative term dominates the drift and the negative potential, since $h-s\le4w$ there. This gives the claimed lower bound by (7).

## 2. The side $s\ge h$

Continue the data analytically in the periodic coordinate as proved in [Continuation §2](Continuation.md) up to $s=s_j+2 d_{j-1}$. The bound there for every fixed derivative of $v$ is
$$
              m^{C_l}\exp\big(C(M^{1/3}+M d)\big)
                           =\exp(o(L))
$$
by (8). This continuation can be oscillatory, with no lower bound asserted. The actual mode amplitude is $a_j=e^{-L}v$ and the real mode is
$$
                      a_j(s,z)\cos(p_j\cdot\alpha) .
$$
This solves the unmodified stationary equation exactly. It has absolute value at most $e^{-(1-o(1))L}$ with each fixed number of derivatives on the interval of use, and $a_j(s,z)\ge e^{-L-C L/J}$ on $|s-s_j|\le4w/5$.

## 3. Overlaps

Use intervals $I_j=[s_j-3w_j/5,s_j+3w_j/5]$. Use the smooth cutoffs of [Sharp face, Modes §3](../SharpFace/Modes.md#3-switching-modes), with any fixed smooth switch shape. As $s$ increases, turn on mode $j-1$ on $s_j+[w_j/4,w_j/2]$ and turn off mode $j+1$ on $s_j+[-w_j/2,-w_j/4]$. During both switches mode $j$ is uncut. In between the $I_j$ there is no switch and both adjacent modes are uncut. All terms are restricted to the intervals of their construction. The index $j_0$ at the innermost end will have its last switch replaced separately.

Thus in $I_j$ the uncut amplitude $a_j$ is positive with the lower bound above, while the other cut amplitude and all its fixed derivatives cost at most
$$
              e^{-c H_j},\qquad H_j=\min(L_{j+1},M_{j-1}),
                  \qquad H_j/L_j\longrightarrow\infty .           \tag{9}
$$
For the switch on the right this uses the left decay in §1. For the one on the left it uses §2. We have $H_j\ge L_{j+1}/2$ since $J_j/J_{j-1}\le2$. The angular factors and any fixed powers of the frequencies do not affect (9) after decreasing $c$. The locally finite sum of cut modes is smooth and flat at the boundary when extended by zero, since the values of $s$ in each support are bounded below by a positive inverse polynomial of the index. We now have to cancel only errors of size (9) on these switches.

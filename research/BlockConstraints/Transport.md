# Two angles and mixed constraints

Let $x=(x^1,x^2)$, $G=\langle\Lambda\rangle$ be the full angular average at fixed base point, $G_i=\partial_iG$. For each constant angular vector $X$ of Euclidean length one define a cubic (before normalization)
$$
 \Delta(x,X)=\det\begin{pmatrix}
  G(T,T)&G(T,X)&G(X,X)\\
  G_1(T,T)&G_1(T,X)&G_1(X,X)\\
  G_2(T,T)&G_2(T,X)&G_2(X,X)
 \end{pmatrix}.                                                  \tag{4}
$$
A point passes the test if for every $X$
$$
                    |\Delta|+|d_x\Delta|>0 .                     \tag{5}
$$
The derivative holds $X$ fixed. One can allow multiple roots as a function of $X$. Under smooth changes of base coordinates (4) changes by a smooth nonzero factor, so (5) has invariant meaning. The test is open by compactness of the unit circle.

**Theorem.** Assume (1), $R_{ij}=R_{ia}=0$ and angular independence of $\det\Lambda$. Every point in the closure of the set of angular independence which passes (5) has a neighborhood of angular independence.

## 1. Reduction to a smooth face

First assume $\Lambda=G$ on one side of a smooth base face, up to the face. Straighten the face to $x^1=0$ with the origin the test point and $x^1<0$ the known side. The inverse $L=G^{-1}$ is well-defined on a fixed neighborhood. It suffices to prove angular independence near the origin in these circumstances. Indeed if angular independence on open sets accumulates at a failure point satisfying (5), take a small coordinate ball there where (5) holds. Center an interior ball at a nearby known point, with radius the distance to the closed set of failures of angular independence. It will touch that set inside the coordinate ball. The smooth-face conclusion at that contact point is a contradiction.

For each direction in (5) one can choose two constant independent vectors $v_1,v_2$ with first component one, and a neighborhood in base and directions, such that one of the following holds throughout that neighborhood,
$$
 \begin{array}{ll}
 |\Delta|\ge c, &\text{or}\\
 s=\pm\Delta,\quad \partial_{v_j}s\ge c>0\quad(j=1,2).
 \end{array}                                                     \tag{6}
$$
In the second case choose one slope where the derivative is nonzero, then a second sufficiently close and fix the common sign. Take a finite cover of the direction circle. Shrink the coordinate neighborhood so all the estimates hold there for their indicated directions.

Choose $A$ larger than all resulting absolute slopes. For small fixed $r>0$ use the compact trapezoids
$$
 \mathcal D_l=\{-r_0\le x^1\le l,\quad |x^2|\le r-A x^1\},
       \qquad 0<l\le l_0,
$$
where $r_0,l_0>0$ are small and $r-A l_0>r/2$. All the backward rays along the selected vectors remain inside until they reach the lower face. Put $b=\Lambda-G$ and $M=\|b\|_\infty$ over the trapezoid and both angles. Then $M\to0$ as $l\to0$. The proof proceeds by excluding arbitrarily small positive $M$.

## 2. The linear system with a quadratic error

For any fixed finite order $j$, all derivatives of $b$ through order $j$ on this set are at most $C_j M^{3/4}$ for $0<M\le1$. Indeed the domains contain a fixed ball and have uniformly bounded diameter. By convexity, at any point and any sufficiently small scale $\eta$ there is an interior ball of radius $c\eta$ within $C\eta$ of the point. Use local angular lifts too. Taylor expansion to order $N-1$ at the point, rescaling and norm equivalence on polynomials bound each derivative of order $i\le j$ by $C_{N,j}\eta^{-i}(M+\eta^N)$ using the fixed smooth bounds. Choose $\eta=M^{1/N}$ and $N\ge 4j+1$. Extending the trapezoid into the known side was useful for this estimate.

Thus every Taylor remainder at least quadratic in $b$ and its fixed finite derivatives in the equations here has angular Fourier coefficients bounded by $C E_k$ where
$$
                  E_k=(1+|k|)^{-5}M^{3/2}.                       \tag{7}
$$
The same is true after any fixed number of derivatives with adjusted constants. All smooth compositions are on a fixed compact range with blocks invertible. The decay in $k$ follows by angular integration by parts. Only fixed orders are used.

Take a nonzero angular mode $k$, $p=(0,k/|k|)$ and the corresponding constant unit $X$ perpendicular to $k$ in the angular coordinates. Put
$$
 B=b_k,\quad W=L B L,\quad U=Lp,\quad
 t=\operatorname{tr}(L B),\quad a=W p-t U,\quad D_i=G_i:W,        \tag{8}
$$
where the colon between symmetric matrices denotes full contraction. These quantities are mode amplitudes, so $t$ here is a trace variable. The determinant assumption gives $t=O(E_k)$ with the same bound for its fixed-order base derivatives by expansion of $\log|\det\Lambda|$.

The linear parts of [the equations (2)](Two.md) give
$$
\begin{aligned}
 \partial_i a
    &=(\tfrac12 tL-W) G_i U+\tfrac12 U D_i + O(E_k),\\
 \partial_iD_j+\partial_jD_i
    &=(2G_{ij}-G_i L G_j-G_j L G_i):W+O(E_k).                    \tag{9}
\end{aligned}
$$
Here $G_{ij}=\partial_i\partial_jG$. To check the first identity divide the mixed equation by $\mathrm i|k|$ and multiply the resulting covector by $L$. Before multiplying, the derivative of the endomorphism contributes $B_iU-G_iWp$. The two connection terms contribute $\tfrac12 tG_iU-\tfrac12 pD_i$ by symmetry of $L G_i L$, and the trace derivative contributes $-p\,\partial_i t$. Use $\partial_i L=-L G_i L$ to get (9). In the base equation the first variation of $\operatorname{tr}(S_i S_j)$ is
$$
  G_j:\partial_i W+G_i:\partial_j W+(G_i L G_j+G_j L G_i):W.
$$
The log-volume term has no nonzero mode. In both equations there is no assumption that the angular average solves a vacuum system. Its zeroth-order error is independent of the angles.

## 3. Uniform estimate with a polynomial loss

Use as real unknowns $Y$ the real and imaginary parts of $a$ and of $D(v_1),D(v_2)$. Each component $Y_j$ has an assigned direction $v$ equal to one of the selected vectors, either one for a component of $a$, and its own vector for $D(v)$. Then
$$
       |\partial_vY_j|\le C(|B|+E_k),\qquad
       |\Delta|\,|B|\le C(\max_j|Y_j|+E_k).                     \tag{10}
$$
For the second estimate express $W$ in the orthonormal coordinate frame $(T,X,p^\sharp_{\rm Eucl})$. The column along $p$ is bounded by (8). The remaining three entries (doubling the mixed one) are contracted against the rows in (4) to give $t,D_1,D_2$ up to controlled terms. Use the adjugate and bounded coefficients. This argument requires no nondegeneracy of $G$ restricted to $\ker p$, even for $p$ null.

Work first where $s\le-\delta$ in the second case of (6), for $0<\delta<1$ small. Set $w=(K/|s|)^H$ where $K>1+\sup |s|$ and $H$ is fixed large. On this region,
$$
       |\partial_v Y_j|\le C_1(\max|Y_j|+E_k)/|s|,
       \qquad \partial_v\log w\ge Hc/|s|.
$$
At a maximum over components and points of $|Y_j|/w$ exceeding $E_k$, the lower face is excluded. A short backward segment for the assigned component is available even on the sloping sides, upper face and level $s=-\delta$. Its one-sided derivative gives $\partial_v|Y_j|\ge |Y_j|\partial_v\log w$, impossible if $Hc>2C_1$. Thus $|B|\le C\delta^{-H-1}E_k$ there. The same reasoning with $w=\exp(H(x^1+r_0))$ works in the first case of (6) on the whole trapezoid, giving $|B|\le C E_k$.

For $|s|\le\delta$ it suffices to consider $x^1\ge0$. Use Taylor extrapolation of $B$ along $-v_1$ from the $N$ points at distances $j C_2\delta$, $1\le j\le N$, with $C_2>2/c$. For fixed $N$ and sufficiently small $\delta$ these points are in the trapezoid, with $s\le-\delta$, or in the known part where $B=0$. The coefficients of the order $N-1$ extrapolation are independent of $\delta$. Smooth bounds for $\partial_{v_1}^N B$, using angular integration by parts, give
$$
       |B|\le C_N(\delta^{-H-1}E_k+(1+|k|)^{-5}\delta^N).          \tag{11}
$$
In $s\ge\delta$ repeat the maximum argument using $w=(s/\delta)^H$. Now the entering level $s=\delta$ is allowed as a source of data, bounded by (11) also for $Y$. The lower face again has zero data. By (10) this gives, in all regions,
$$
       |B|\le C_N(1+|k|)^{-5}\delta^{-P}(M^{3/2}+\delta^N)         \tag{12}
$$
for $P=2H+2$ enlarged if needed. Importantly $P$ is independent of $N,k,l$. The estimates use the maximum on the whole truncated domain, so no joint characteristic direction for the two components of $D$ is needed.

Take $\delta=M^\epsilon$ with $0<\epsilon P<1/4$, then fix $N$ with $\epsilon(N-P)>1$. Summing (12) over $k\ne0$ would give $M=o(M)$ as $M$ tends to zero through positive values. The zero mode of $b$ vanishes by definition. Thus angular independence holds through the face and the theorem follows.

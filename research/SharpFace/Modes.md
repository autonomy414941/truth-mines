# Harmonic pairs and two separated scales

Use $P,A$ from [the statement](README.md). Write $\sigma=3/2$ for (1). For the all-derivative assertion take $\sigma=2$ and assume the stronger convergence there.

## 1. Scales

There is a nondecreasing sequence $D_j$ for large integer $j$ with
$$
 1\le D_j\le\min(j^2,A(e^j)^{1/\sigma}),\qquad
 D_{j+1}\le2D_j,\qquad \sum_j D_j^{-1}<\infty .                 \tag{3}
$$
Indeed the reciprocals of the indicated upper bounds are summable by the integral test. For upper bounds $b_i$ take $D_j=\min_{1\le i\le j}2^{j-i}b_i$, using convolution by the summable geometric sequence for the reciprocal estimate.

Choose $2\le J_j\le j$, nondecreasing, tending to infinity with $J_{j+1}\le2J_j$, so slowly that $\sum J_j^2/D_j<\infty$. For example let $J$ increase by one on successive tails starting beyond the corresponding index with tail sums of $1/D_j$ below $2^{-J}$. Define
$$
\begin{aligned}
 L_{j+1}&=J_j L_j,\qquad M_j=J_j^2 L_j,\\
 d_j&=J_j^{4/3}/D_j,\qquad w_j=d_j/J_j^2
                      &&(\sigma=3/2),\\
 d_j&=J_j^2/D_j,\qquad w_j=d_j/J_j^2
                      &&(\sigma=2),\\
 s_j&=\sum_{i\ge j} d_i,\qquad r_j=1+s_j .
\end{aligned}
$$
Start with $L$ positive. Hence $L_j\ge e^{2j}$ eventually, $\log L_j=O(j\log j)$, $d_j$ is summable with adjacent terms comparable, $w_j/d_j\to0$ and $w_j^{-1}$ grows at most polynomially in $j$. In particular set
$$
             m_j=\lceil M_j/d_j^{3/2}\rceil,\qquad
             k_j=\operatorname{round}(m_j(r_j+w_j)).
$$
We have $m_j\le 2 L_j D_j^{3/2}$, since in the second case the unrounded frequency is $L_j D_j^{3/2}/J_j$. Also
$$
     m_j w_j^{3/2}\sim L_j/J_j,\qquad
     m_j d_j^{3/2}\sim M_j,\qquad
     M_{j-1}/L_j=J_{j-1}\longrightarrow\infty .                   \tag{4}
$$
Use only large indices throughout. Constants denoted by $c,C$ may change and are positive, independent of $j$.

## 2. Exact modes

For one index omit $j$ on $m,k,L,J,M,d,w$. Use frequencies $(m,k)$ and $(m+1,k)$ in the order $(\theta,x)$. For either denote the first frequency by $n$, and solve for $a=r^{-1/2}b$ by
$$
       b''=Q b,\qquad Q=(k^2-1/4)/r^2-n^2,\qquad
       b'(s_j-2d)=0,\qquad b(s_j)=e^{-L}.                        \tag{5}
$$
The turning point $h$ where $Q=0$ is $s_j+w+O(1/m)$. For $s<h$ the solution with positive initial value and derivative zero is positive and increasing to the right, so the normalization makes sense. The function $a e^{i(n\theta+kx)}$ solves $P f=0$. Denote the amplitudes by $a_0,a_1$ in that order and use also
$$
        a_2=(k a_0/r-a_0')/m ,
$$
at frequency $(m,k+1)$. This is another exact mode, by the translation $\partial_X+i\partial_Y=e^{ix}(\partial_r+i r^{-1}\partial_x)$ in the plane $(X,Y)=(r\cos x,r\sin x)$, up to the factor $-1/m$. A complex mode always denotes a real pair with the Euclidean metric.

On $s_j-2d\le s\le s_j+2d_{j-1}$ we will use the following estimates.
* Each amplitude and every fixed order derivative is $\le e^{-(1-o(1))L}$ in absolute value. On $s\le s_j-d/2$ they are $\le e^{-c M}$.
* On $|s-s_j|\le 4w/5$ each amplitude is positive, $e^{-L+O(L/J)}$, and strictly increasing with logarithmic derivative between $c m\sqrt w$ and $C m\sqrt w$.
* Write $E_j^0=a_0^2+a_1^2+a_2^2$. On $s\le s_j-4w/5$ it is exponentially smaller than $E_j^0(s_j-3w/5)$, and on $s\ge s_j+4w/5$ it is exponentially larger than $E_j^0(s_j+3w/5)$. Here the separating factor is at least $\exp(cL/J)$.

For the proof, $-Q'\asymp m^2$ on this interval. For $s\le h$, $v=b'/b$ is nonnegative with $v'=Q-v^2$, so $v\le C m$. On $|s-s_j|\le4w/5$ compare on a preceding interval of length $w/20$ with constant coefficients $\lambda_\pm^2\asymp m^2 w$ bounding $Q$ below and above. Starting the lower comparison at zero gives $\lambda_-\tanh(\lambda_- w/20)$ at the right end. The upper comparison started at arbitrarily large value gives $\lambda_+\coth(\lambda_+ w/20)$. By (4), $v\asymp m\sqrt w$. This proves the middle estimate for $a_0,a_1$. Here $a_2/a_0$ is bounded above and below by positive constants as $k/r\sim m$ and $a_0'/a_0=o(m)$. Further,
$$
       m a_2'=\frac{k+1}{r}a_0'+
                     \left(m^2-\frac{k(k+1)}{r^2}\right)a_0 .
$$
The first term is positive of size $m^2\sqrt w\,a_0$, the other is $O(m^2 w\,a_0)$. This proves the entire middle estimate. Integration over a subinterval of length $w/5$ gives the stated exponential separation at both endpoints. To the left use $|a_2|\le C b_0$ with $b_0=\sqrt r\,a_0$ and monotonicity of the two $b$'s. Moreover on $[s_j-d/2,s_j-d/4]$ the inequality $b''\ge c m^2 d\,b$ gives a growth factor at least $\cosh(c_1 m d^{3/2})$. This proves the stronger small bound at the left.

Here are details on the oscillatory side, needed to separate values even at zeros. Up to $s=h+w$ from the center, $|Q|\le C m^2 w$. The first order system for $(b,b'/(m\sqrt w))$ grows by at most $\exp(C m w^{3/2})$. With $p=-Q\ge0$ beyond $h$, the energy
$$
                     E=b'^2+p b^2,\qquad E'=p'b^2\ge0              \tag{6}
$$
grows from $h+w$ onwards by a factor at most $p(s)/p(h+w)\le C/w$, by $E'\le(p'/p)E$. This proves the upper estimate there. Fixed derivatives everywhere cost at most polynomial factors in $m,w^{-1}$ by (5). Their logarithms are $o(L/J)$. For the lower bound, through $h$ use monotonicity of $b_0$ and its derivative, which is at least $c m\sqrt w\, b_0(s_j+4w/5)$ by that endpoint. After $h$, (6) bounds $E$ below by that derivative squared, while
$$
                 E\le C m^2(a_0^2+a_2^2)
$$
by the definition of $a_2$. This retains the right hand separation from the smaller central interval since the three amplitudes there are each increasing at the indicated rate. To compare $a_1$ with $a_0$ at its right endpoint one also needs their relative size. Their $Q$'s differ by $2m+1$ with $Q_1<Q_0$, and their logarithmic derivatives have the same initial value zero. Subtracting the Riccati equations gives $v_1\le v_0$ before the earlier turning point. Thus $a_1\le a_0$ from $s_j$ through $s_j+4w/5$ by the common normalization. This finishes the estimates.

## 3. Switching modes

Write $I_j=[s_j-3w_j/5,s_j+3w_j/5]$. Use a smooth increasing switch between zero and one, constant outside $(0,1)$. When $\sigma=2$ choose it as in [Regularity](Regularity.md). Mode $j$ is uncut throughout $I_j$. In increasing $s$ turn it on in
$$
 [s_{j+1}+w_{j+1}/4,\ s_{j+1}+w_{j+1}/2]
$$
and turn it off in
$$
 [s_{j-1}-w_{j-1}/2,\ s_{j-1}-w_{j-1}/4].
$$
Denote the resulting cutoff by $\chi_j$. Use the mode formulas just where needed. Each mode has support in the interval of §2. Restrict the construction to a smaller slab below the first centers, so that all adjacent indices in use are large. At every positive $s$ there are at most two nonzero indices, adjacent if two, and at least one is uncut.

On $I_j$ the other index is either $j+1$ on the left or $j-1$ on the right. All fixed derivatives of its cut modes are bounded by
$$
                    e^{-c H_j},\qquad
              H_j=\min(L_{j+1}, M_{j-1}),\qquad H_j/L_j\to\infty . \tag{7}
$$
Indeed on the left use the uniform bound from §2 and on the right the left decay of the mode with index $j-1$. All cutoff powers cost polynomial factors in $j$ for fixed orders. Products with angular trigonometric functions obey the same bounds including any fixed number of angular derivatives, since $\log m_{j+1}=o(L_j/J_j)$. All sums of cut modes below extend smoothly by zero for $s\le0$, with every derivative flat. This follows from the uniform bounds, $s$ at least a constant times an inverse polynomial in $j$ on each support, and local finiteness away from zero.

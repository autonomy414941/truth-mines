# Realizing the residual as a gradient

Use the cut modes from [Modes](Modes.md), writing the three uncut complex modes as $f_{j,0},f_{j,1},f_{j,2}$ in the order given there. Let $Z=\mathbb C^3\oplus\mathbb C^3$ with the real Euclidean structure. In slot $p=0,1$ of $U$, put
$$
                 U_p=\sum_{j\equiv p\ (2)}
                     \chi_j(f_{j,0},f_{j,1},f_{j,2}) .
$$
At most one index occurs in each slot at each radius. The field is smooth and flat on the closed negative side. Write $F=P U$. We first work on a positive interval containing the full switching regions for all sufficiently large indices. At the end shrink below the first of the regions used for the target construction.

## 1. Identifying the base coordinates

The number $\beta(s)=|U|^2$ is independent of the angles. On $I_j$, where $\chi_j=1$, it equals $E_j^0$ plus an error bounded with all fixed derivatives by $e^{-c H_j}$ from (7). It is positive and strictly increasing there with
$$
     \beta=e^{-2L_j+O(L_j/J_j)},\qquad
           \beta'\asymp m_j\sqrt{w_j}\,\beta .
$$
In particular its inverse on this interval has derivatives of every fixed order $l$ bounded by $\exp(C_l L_j)$ by repeated implicit differentiation. The same bound suffices for all of the following reconstructions on the given annulus.

Only points with $s\in I_j$ can map into the open target annulus
$$
                |z|^2\in \beta(\operatorname{int} I_j).             \tag{8}
$$
Here are details to rule out a second passage through such an annulus. In the short additional regions out to $4w_j/5$ on each side the monotonicity still holds, since the $\chi_j$ term is unchanged and the adjacent mode obeys (7) there too. On the gap from $s_j+4w_j/5$ to $s_{j-1}-4w_{j-1}/5$ index $j$ is uncut and has squared norm larger than the upper endpoint by the separation estimate. Index $j-1$ has squared norm smaller than the lower endpoint of its own annulus by its left separation estimate. The contribution from index $j$ is negligible for the latter comparison, since $L_j/L_{j-1}\to\infty$. This locates the entire gap strictly between consecutive annuli. The corresponding lower gap follows by index shift. The estimates apply successively to all further gaps, since the annulus values are strictly ordered. They also show $U\ne0$ throughout a sufficiently small positive collar.

On (8) put $s=\sigma_j(z)=\beta^{-1}(|z|^2)$ using that branch. In slot $p\equiv j\bmod 2$ the three complex components on the image have sizes at least $\exp(-2L_j)$. Write $\zeta_l=z_{p,l}/|z_{p,l}|$. On the image we recover
$$
         e^{i\theta}=\zeta_1\overline{\zeta_0},\qquad
         e^{ix}=\zeta_2\overline{\zeta_0}
$$
because the amplitudes are positive. Reconstruct the field $U$ and the residual $F$ at $s=\sigma_j(z)$ and these angles by their formulas, writing $\widehat U(z),\widehat F(z)$. This uses just integral powers and requires no choice of argument. Work where all three sizes exceed $\exp(-3L_j)$ and choose a smooth mask $\zeta(z)$ equal to one where they are at least $\exp(-2L_j)$, zero near the omitted region. For example use a product of three fixed switches in $\exp(6L_j)|z_{p,l}|^2$, zero below $2$ and one above $4$. All these functions have derivatives through fixed order $l$ bounded by $\exp(C_l L_j)$, from the inverse estimates, the lower size bound and $\log m_{j+1}=o(L_j)$. For $\widehat F$ the stronger bound $\exp(-cH_j+C_l L_j)$ holds, since $P$ kills the uncut modes.

## 2. A compatible value and differential

On $I_j$,
$$
     F\cdot \partial_\theta U=F\cdot\partial_x U=0,\qquad
     F\cdot\partial_s U=f_j(s)
$$
for a real function $f_j$. Indeed each complex component of $U,F$ is a real amplitude times the same phase. The factor from differentiating a phase is purely imaginary. The function $f_j$ vanishes near both ends of $I_j$ and its fixed derivatives have the bounds (7). Put
$$
              p_j(s)=\int_{\inf I_j}^{s} f_j(t)\,dt .
$$
The constant above its support need not be zero. On (8) define
$$
 \Phi_j(z)=p_j(\sigma_j(z))+
      \zeta(z)\ \widehat F(z)\cdot(z-\widehat U(z)).              \tag{9}
$$
The masked term is extended by zero on the omitted region. At the two edges of the annulus it already vanishes, since $F=0$ for all angles there. Extend the first term constantly on each side with value zero on the inner side. Thus $\Phi_j$ is globally smooth and
$$
              \|\Phi_j\|_{C^l}\le \exp(-c H_j+C_l L_j) .
$$
The series $\Phi=\sum_{j\ge j_0}\Phi_j$ converges in every such norm, including the uniform norm. Its derivatives of every order, including order zero, vanish at zero. One may make $\|\Phi\|_\infty<1/4$ by increasing $j_0$.

We verify the gradient on the image in (8). There $\zeta=1$, $\widehat U=U$ and $\widehat F=F$ at the preimage. Differentiating the reconstructed field in any target direction gives
$$
                 F\cdot d\widehat U=f_j\,d\sigma_j ,
$$
by the three inner products above. Differentiating (9) gives $d\Phi_j=F\cdot dz$ there, as the terms with $d\sigma_j$ cancel and the factor $z-\widehat U$ is zero. On all other annuli the corresponding functions are locally constant at this point. Away from all the annuli the gradient is zero, as is $P U$ on the image there after restricting to $s<s_{j_0}$ and taking $\epsilon$ sufficiently small. At the edges use continuity. This proves
$$
                        P U=\nabla\Phi(U) .
$$
The construction uses only finitely many target variables even though it encodes infinitely many switches. In particular it is important that $H_j/L_j\to\infty$ for (9) to be smooth with all its derivatives flat.

## 3. A wave map

Give $\mathbb R^{12}\times\mathbb S^1$ the smooth complete Riemannian metric
$$
           |dz|^2+(1+2\Phi(z))\,dY^2 .
$$
It is uniformly equivalent to the product. The only extra Christoffel symbols are $\Gamma^i_{YY}=-\partial_i\Phi$ and $\Gamma^Y_{iY}=\Gamma^Y_{Yi}=\partial_i\Phi/(1+2\Phi)$. The map $(U,y)$ from the slab, where $y$ is the last circle coordinate, is a wave map. Indeed $\Box_g y=0$ locally, $|dy|_g^2=1$, $dU$ is orthogonal to $dy$, and the first equation reduces to that just proved. The map $(0,y)$ is also a wave map and agrees on the negative side. This counterexample has a smooth target, with no claim that it is analytic or a symmetric space. The slab is flat and no Einstein equation with the map as source is imposed.

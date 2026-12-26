# Smooth vacuum resolution of a spacelike shear corner with a fixed exterior

**Paper theorem.** Work on a fixed coordinate ball $B_R\subset\mathbb R^3$, $1<R\le2$, with $S=\{r=1\}$. Consider two smooth vacuum initial data sets up to the sphere, one on the inside and one on the outside. In a common collar use spatial Gaussian distance $x=r-1$ on both sides, so $g^\pm=dx^2+h^\pm(x)$. Superscripts distinguish the two sides, with plus on the exterior. Denote the outward spatial sphere shape as a covariant tensor by $A^\pm=(h^\pm)'/2$ and put $[f]=f^+|_S-f^-|_S$. Suppose
$$
 [h]=0,\qquad [\operatorname{tr}_h A]=0,\qquad
 [k_{xA}]=[k_{xx}]=[\operatorname{tr}_h k_{\rm tan}]=0.               \tag{1}
$$
Here $A$ in a subscript is an angular index. Assume each pair is sufficiently close to $(g_{\rm eucl},0)$ in one-sided $C^2\times C^1$, with higher smooth bounds allowed to depend on the pair. The collar need only have positive width. In applications one can choose the common coordinate changes small in the indicated norms.

There are smooth exact vacuum pairs $(g_\varepsilon,k_\varepsilon)$ on $B_R$ with the following properties for sufficiently small $\varepsilon>0$. Estimates up to the outer boundary may be replaced throughout by estimates on any fixed smaller closed ball containing $S$ in its interior.

* Outside $-\varepsilon<x<0$ the differences from the respective data are $O(\varepsilon)$ in $C^1\times C^0$ and in **any fixed** number of additional angular derivatives. On compact sets separated from the junction the differences are $O(\varepsilon)$ in every fixed smooth norm. At $x=0$ the comparison is to the exterior jets through first order in the metric and order zero in $k$. The induced metric there is a conformal multiple of the common metric.
* On the transition layer the first metric derivatives and $k$ are bounded and small, and the second metric derivatives and first derivatives of $k$ are $O(1/\varepsilon)$. More precisely, for a fixed smooth profile $p(s)$, zero near $s=-1$ and one near $s=0$, the only terms of this large order in these coordinates are
$$
      \partial_x^2 (g_\varepsilon)_{AB}
         =2\varepsilon^{-1}p'(x/\varepsilon)[A_{AB}]+O(1),\qquad
      \partial_x(k_\varepsilon)_{AB}
         =\varepsilon^{-1}p'(x/\varepsilon)[k_{AB}]+O(1).            \tag{2}
$$
The profile need not be monotone. Thus there is a fixed embedded inward collar with uniform comparisons, as in SharpCap.md §5.
* If a smooth closed annulus $\Omega\subset\{1<r<R\}$ enclosing the inner ball has no nonzero vacuum Killing initial data on its interior for the exterior pair, the result can be made **exactly equal** to the given exterior beyond $\Omega$. The gluing change on $\Omega$ tends to zero with order $O(\varepsilon)$ in any prescribed finite norm, taking the order fixed before construction. Without that last step the result is a Dirichlet correction on a ball, with no prescribed outer Cauchy jets.

This is a local result for vacuum data, with no matter layer in the corrected pairs. It will be used with a Minkowski interior and genuine homogeneous exterior in FixedCone.md. The no-KID condition in that application will be proved rather than presumed. The proof first solves all four constraints with estimates **uniform across the jump**, then uses only ordinary smooth localized gluing away from it.

## 1. Preparation of the jump

Extend each side smoothly a little past zero in the Gaussian coordinates, preserving the Gaussian form. Only extensions of finite jets are relevant. Smooth extensions with the stated low-order smallness on a sufficiently small continuation exist by the smooth extension theorem and continuity at the face. For a scalar cutoff $\chi(s)$ zero on $s\le-3/4$ and one on $s\ge-1/4$, set
$$
 \begin{split}
 s&=x/\varepsilon,\qquad p=\chi+s\chi',\\
 \bar h&=h^-+\chi(s)(h^+-h^-),\\
 \bar k&=k^-+p(s)(k^+-k^-)
 \end{split}
$$
on the layer, retaining the original data elsewhere. Use $\bar g=dx^2+\bar h$ there. Write $\tau=\operatorname{tr}_{\bar g}\bar k$ and $S_0=\bar k-\tau\bar g/3$. Taylor expansion and (1) give
$$
 \begin{split}
 \bar h' &= (h^-)'(0)+2p(s)[A]+O(\varepsilon),\\
 \bar h''&=2\varepsilon^{-1}p'(s)[A]+O(1),\\
 \partial_x\bar k&=\varepsilon^{-1}p'(s)[k]+O(1).
 \end{split}
$$
Thus $\bar g-g_{\rm eucl}$, its first derivatives, $S_0$, $\tau$, $d\tau$, $R_{\bar g}$ and $\operatorname{div}_{\bar g}S_0$ are all small in supremum norm. For $R_{\bar g}$ use
$$
       R_{\bar g}=R_{\bar h}-|\bar A|^2-\bar H^2-2\partial_x\bar H,
       \qquad \bar H=\tfrac12\operatorname{tr}_{\bar h}\bar h' .
$$
The apparent singular coefficient is traced against $\bar h^{-1}=h(0)^{-1}+O(\varepsilon)$ and (1) kills its leading part. All regular terms differ little from the flat expressions. The same trace cancellation works for $d\tau$, and divergence only takes normal derivatives of the normal row. These estimates also give uniform boundedness after any fixed number of angular derivatives, without requiring smallness at high order. In obtaining low-order smallness one only needs the original two angular derivatives of the metrics on the two sides, since the cutoff is radial.

## 2. The conformal equations and the uniform inverse

Seek
$$
 \begin{split}
   g_\varepsilon&=\phi^4\bar g,\qquad \phi=1+u,\\
   k_\varepsilon&=\phi^{-2}(S_0+\mathcal L X)+\tfrac13\tau\phi^4\bar g ,
 \end{split}
$$
where $\mathcal L X=\mathcal L_X\bar g-\frac23(\operatorname{div}_{\bar g} X)\bar g$. We impose zero Dirichlet values for $(u,X)$ on $\partial B_R$. The conformal transformation laws give the vacuum system
$$
 \begin{split}
 0={}&-8\Delta_{\bar g}\phi+R_{\bar g}\phi
          -|S_0+\mathcal L X|^2\phi^{-7}+\tfrac23\tau^2\phi^5,\\
 0={}&-\operatorname{div}_{\bar g}(\mathcal L X+S_0)+\tfrac23\phi^6d\tau .
 \end{split}                                                        \tag{3}
$$
All contractions on the right are by $\bar g$. Use the scalar and covector residuals as functionals with volume $d\mu_{\bar g}$. At zero corrections denote the residual by $f$ and the linearization by $L$. The residual vanishes outside the layer and is uniformly bounded together with angular derivatives by §1. Its normal thickness will supply the small parameter.

Let $\mathcal H=H^1_0(B_R;\mathbb R\oplus\mathbb R^3)$ in Cartesian components with gradient norm. In the weak form the diagonal principal parts of $L$ are
$$
 8\int |du|^2_{\bar g}\,d\mu_{\bar g}
               +\tfrac12\int|\mathcal L X|^2_{\bar g}\,d\mu_{\bar g}.
$$
They are coercive by Poincaré, the Euclidean identity in SharpCap.md §3 and $C^1$ closeness. All remaining terms are small bounded bilinear forms by §1. More explicitly, the scalar linearization adds $(R_{\bar g}+7|S_0|^2+10\tau^2/3)u-2 S_0:\mathcal L X$, and the vector equation adds $4u\,d\tau$. Lax–Milgram gives $L^{-1}:\mathcal H^*\to\mathcal H$ uniformly. In particular no derivative of $\bar g$ of order two other than the bounded scalar combination has been estimated in this argument.

Use the three rotations and three fields equal to the Cartesian translations on $r\le1/2$ and smoothly cut off to zero by $r=3/4$. Denote this fixed collection by $\mathcal Z$, acting by Lie derivatives on fields and by the corresponding dual action on density-valued sources. For words $I$ of length at most $m$ in the collection put
$$
        \|w\|_m=\sum_{|I|\le m}\|Z^I w\|_{\mathcal H},\qquad
        |F|_m=\sum_{|I|\le m}\|Z^I F\|_{\mathcal H^*}.
$$
The graph spaces, with weak derivatives, are complete. Then
$$
           \|L^{-1} F\|_m\le C_m |F|_m,\qquad |f|_m\le C_m\varepsilon .
                                                                    \tag{4}
$$
Indeed pull back the form by compositions of the flows, which preserve the ball, are rotations or the identity on the layer and preserve zero boundary values. All derivatives of the pulled forms through fixed order are bounded as operators from $\mathcal H$ to its dual. This follows by change of variables and the angular bounds of §1, since the other derivatives only meet coefficients away from the layer. Differentiate the inverse, using uniform coercivity. Pullbacks of a source whose specified weak derivatives exist have the corresponding strong derivatives in $\mathcal H^*$, by strong continuity of each flow and integration of the weak derivative along it. This proves the first estimate including mixed words. For the second, use the radial trace bound (5) of SharpCap.md with zero extension and integrate the bounded source over thickness $\varepsilon$.

## 3. Closing the nonlinear argument at order $\varepsilon$

Fix an integer $m\ge8$, large enough for the desired finite estimates. For $w=(u,X)$ write the nonlinear remainder of (3) as $\mathcal N(w)$. On a small ball in the displayed norm,
$$
 |\mathcal N(w)-\mathcal N(z)|_m
       \le C_m(\|w\|_m+\|z\|_m)\|w-z\|_m .                           \tag{5}
$$
Here are the product details, since ordinary isotropic high-order estimates on the layer would not be uniform. On the inner half ball $\|w\|_m$ dominates $H^{m+1}$ and the residual products are controlled in $L^2$ after the stated derivatives by Sobolev multiplication. For $r\ge1/2$ every $Z^I w$ through order $m$ is bounded in $L^\infty_r L^2_\theta$ by the radial trace bound. Its first derivatives are bounded in $L^2_r L^2_\theta$. Up to order $m-2$ the same statements hold with $L^\infty_\theta$ instead, by adding rotations, commuting past Cartesian derivatives when necessary, and using the two-sphere embedding. In particular $u$ is uniformly small in $C^0$. The remainder consists of smooth functions of $u$ vanishing quadratically, linear terms in $\mathcal L X$ multiplied by functions vanishing at $u=0$, and quadratic terms in $\mathcal L X$ with smooth coefficients in $u$. All are multiplied by uniformly controlled coefficients, including the volume density. In a differentiated product at most one factor needs more than $m-2$ derivatives. Put that factor in angular $L^2$ and the others in angular $L^\infty$. There are at most two factors with a first derivative of $X$, so the result is in $L^1_r L^2_\theta$ and pairs with $\mathcal H$ by radial trace. The same argument on the derivative of the remainder along the segment from $z$ to $w$ proves (5). For weak fields these product rules follow by local smooth approximation on compact subsets, or successively by the weak derivative rule along the flows. For clarity, on subannuli $r>0$ the needed mixed derivatives are the $Z$ words of the fields and their Cartesian first derivatives. The latter commute through the words with smooth coefficients. Convolution along a single flow gives the product rule for each next word by the displayed integrability bounds and the weak chain rule for the bounded scalar. Equivalently one can run the following iteration on smooth fields and take the graph-norm limit, needing (5) initially only on smooth fields.

The map $w\mapsto-L^{-1}(f+\mathcal N(w))$ is a contraction on a ball of radius $2C_m'\varepsilon$ by (4)–(5), for sufficiently small $\varepsilon$. Starting at zero each iterate is smooth by ordinary elliptic boundary regularity for the fixed smooth coefficients. The limit solves (3) distributionally, by strong $\mathcal H$ and uniform scalar convergence, and
$$
                             \|w\|_m\le C_m''\varepsilon .           \tag{6}
$$
We next recover uniform first derivatives, which will also give classical smoothness.


## 4. The radial flux and the error size on smooth annuli

On the Gaussian collar use $Z_j=(\mathcal L X)_{xj}$. By (6) and the trace estimate, $w=O(\varepsilon)$ in $L^\infty_x H^m_\theta$ and its first derivatives are $O(\varepsilon)$ in $L^2_x H^m_\theta$. The vector equation gives
$$
 \partial_x Z_j=-\bar h^{AB}\partial_A(\mathcal L X)_{Bj}
      +\text{bounded coefficients times }\mathcal L X
      + f_{{\rm vec},j}+\tfrac23(\phi^6-1)\partial_j\tau,
$$
where here $f_{\rm vec}$ is the second residual before including the volume form. The right hand side is $O(\varepsilon)$ in $L^1_x H^{m-1}_\theta$ by (6) and support of the residual. The flux is $O(\varepsilon)$ uniformly in $H^{m-1}_\theta$, since it has that bound in radial $L^2$. Use
$$
 \begin{split}
 Z_x&=\tfrac43\partial_xX^x
      -\tfrac23(\bar H X^x+\operatorname{div}_{\bar h}X_{\rm tan}),\\
 Z_A&=\bar h_{AB}\partial_xX^B+\partial_A X^x
 \end{split}
$$
to get $\partial_xX=O(\varepsilon)$ in the same uniform angular norm. The scalar radial equation is
$$
 8(\partial_x^2u+\bar H\partial_x u)
 =-8\Delta_{\bar h}u+R_{\bar g}\phi-|S_0+\mathcal L X|^2\phi^{-7}
                            +\tfrac23\tau^2\phi^5 .
$$
The last three terms are the scalar residual at zero plus $O(\varepsilon)$ in $H^{m-1}_\theta$. The angular Laplacian costs two angular derivatives. Radial integration with the smooth positive volume factor therefore gives $\partial_xu=O(\varepsilon)$ in uniform $H^{m-2}_\theta$ and $\partial_x^2 u=O({\bf1}_{\rm layer}+\varepsilon)$ there. Differentiating the flux identities once gives
$$
       \partial_x^2 X,\ \partial_x\mathcal L X
                            =O({\bf1}_{\rm layer}+\varepsilon)
$$
in uniform $H^{m-2}_\theta$. Even a coefficient derivative of size $O(1/\varepsilon)$ multiplying $X$ is bounded. These calculations in the weak equations show bounded first derivatives. For fixed $\varepsilon$ the linear principal operators have smooth coefficients, and the remaining terms depend smoothly on the fields and at most their first derivatives with $\phi>0$. Ordinary local $W^{2,p}$ regularity for finite $p$, then Schauder bootstrap, gives smoothness here.

For completeness, on closed regions separated from the layer (6) first gives $u,X=O(\varepsilon)$ in $H^1$ and $u$ uniformly $O(\varepsilon)$. The vector equation there has smooth fixed coefficients with right side $\tfrac23(\phi^6-1)d\tau$, uniformly $O(\varepsilon)$, giving local $W^{2,p}$ bounds $O(\varepsilon)$ for $X$ for each fixed finite $p$, starting from its uniform bound. Consequently the scalar equation after subtracting the background has right side $O(\varepsilon)$ in $L^\infty$, and the same estimates hold for $u$. Interior bootstrap yields $O(\varepsilon)$ in every prescribed smooth norm on smaller compact subsets. Boundary estimates at the fixed outer sphere work the same way with zero Dirichlet data. These separated estimates and the collar bounds prove all regularity assertions and (2), since $\phi=1+O(\varepsilon)$ multiplies any coefficient of size $1/\varepsilon$. For any further fixed angular orders redo (4)–(6) at higher $m$, reducing the threshold. The iteration starts at zero and gives the same solution. Constants in the low-norm smallness test for coercivity did not depend on this order.

In particular the bounds for the spatial first derivatives and for $k$ are small when the given pairs are sufficiently close to flat and $\varepsilon$ sufficiently small depending on the pair. Gaussian coordinates stay valid for the **background charts** on the two sides. In the corrected metric the unit normals at $S$ are radial in those charts because the conformal factor introduces no mixed terms. The spatial curvature in the collar is bounded by $C(1+\varepsilon^{-1}{\bf1}_{\rm layer})$. The Jacobi and level projection proof of SharpCap.md §5 therefore gives an embedded normal collar with uniform comparisons in the corrected data. Its width may depend on the fixed pair.

## 5. Exact localization

Let $\Omega$ be as in the third assertion, and use a smooth radial or annular cutoff constant near each boundary. Interpolate the corrected pair on its inner side to the original exterior pair on its outer side. The resulting smooth pair differs from the exterior reference by $O(\varepsilon)$ on $\Omega$ in any fixed finite smooth norm by §4. Its constraint residual is supported in a fixed compact subset of the interior of $\Omega$ and is $O(\varepsilon)$ in every such norm.

Apply [Chruściel–Delay, Theorem 5.9, Proposition 5.10 and Corollary 5.11](https://arxiv.org/abs/gr-qc/0301073) to $\Omega$ with this exterior reference. Use a smooth positive defining function for its boundary and any fixed positive exponential weight as there. The reference data extend smoothly up to the boundary, so (5.10a)–(5.10c) there hold. The background adjoint kernel is zero by the no-KID assumption, leaving no projection in their (5.11). The interpolant is close in the required weighted coefficient norms by its ordinary smooth bounds. All required exponential source norms of the negative residual are $O(\varepsilon)$ since the support stays in a fixed interior compact set. The local inverse estimate, at a fixed sufficiently high order, gives an $O(\varepsilon)$ correction in any requested finite norm. Explicitly, use the bounded inverse at the reference and the locally uniform inverse function argument of their Theorems 3.6 and 3.9 at that order, then the weighted embedding with exponential decrease up to the boundary. The smoothness conclusion at all orders and smooth extension by zero use their Corollary 5.11. This solves the constraints exactly and changes nothing outside $\Omega$.

The inverse constants can grow when the annulus shrinks. The assertion is for a **fixed** annulus followed by sufficiently small layer thickness. One can then take a diagonal sequence of annuli approaching the junction, with no claimed rate coupling their widths to $\varepsilon$. In particular this mechanism cannot manufacture a fixed smooth filling of the exact limiting sphere in violation of CapConcentration.md.

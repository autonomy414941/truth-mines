# A signed cubic correction in the bulk Wilson law

30 December 2026, w-9c5a. Proof for review. We extract the first term beyond Maxwell for the actual periodic four-dimensional SU(2) Wilson measure. It sees the sign of the Lie bracket. We allow separated plaquettes joined by open paths, a case in which a moving color frame contributes at precisely this order. The volume condition matters. A small weakly coupled torus has an additional harmonic sector.

## 1. Formula

Put $B=\beta$, $g=B^{-1/2}$, $S=\sum_p(1-\operatorname{Re}U_p)$ in the unit quaternion convention $[a,b]=2a\times b$, one positive face per plane and base. Take $B\to\infty$ with all periods at least $16 B^{2/5}$. Let $T$ be the largest dyadic integer at most $B^{2/5}$. Use a bounded number of positive faces in a common box of radius $T/1000$, grouped into a bounded number of sets. For each set choose a root and for each face a path $P_i$ of length at most $l$ from that root to its base in the inner box of radius $T/40$. Take $0\le l\le B^{1/5}$. A group of co-based faces needs no paths. Write
\[
      Y_i=\operatorname{Ad}(U_{P_i})\,g^{-1}\operatorname{Im} U_i .
\]
An opposite order of the two axes at the same base simply negates the reading. Let $O$ be a polynomial of fixed degree with bounded coefficients invariant under simultaneous color rotations within each group separately. Constants may depend on these fixed bounds. All results also hold in the time vacuum by finite-period approximation.

Use the infinite-lattice forward curl $d$, next differential $d_2$, positive scalar Laplacian $\Delta$, $G=\Delta^{-1}$ and the Maxwell projection $\Pi=dGd^*$. Let $\mathcal G$ be the centered Gaussian of covariance $\Pi$ in each of three independent colors, evaluated at the indicated faces. We count repeated labels separately. For colored sources $\phi_i$ write $\phi$ for their sum on the lattice and put
\[
 u=d^*G\phi,\quad w=d_2G\phi,\quad r=du=\Pi\phi,\quad
 \psi=d_2^*w=\phi-r.
\]
For the four signed link readings $a_1,\ldots,a_4$ along any ordered positive plaquette put
\[
       \mathcal T(A,A)_p=\sum_{j<k} a_j\times a_k .
\]
Use symmetric polarization for $\mathcal T(A,V)$. Define the symmetric third-order tensor $\mathsf T_P$ by its cubic form
\[
 \frac16\mathsf T_P[\phi^3]=
       \langle\psi,\mathcal T(u,u)\rangle+
       \sum_i \phi_i\cdot[\,P_i u,r_i\,],
 \qquad P_i u=\sum_{e\in P_i}\pm u_e .
 \tag{1}
\]
The sum in the first term is over the whole lattice and converges absolutely. Then
\[
 \boxed{\displaystyle
 \mathbb E O(Y)=\mathbb E O(\mathcal G)+
          \frac{g}{6}\mathsf T_P:\mathbb E O'''(\mathcal G)
          + O\big(B^{-3/5}+(1+l)^2/B\big).}
 \tag{2}
\]
In particular the leading odd term has an error smaller than its natural $g$ scale. Even polynomials have no such correction. This does not estimate their coefficient of order $1/B$. The sign of the first term in (1) would in general be wrong if a closed test were assumed and $\psi$ discarded, or if the action contribution $-r$ were omitted from $\psi$.

## 2. Refined score at unit masks

We recall the estimates needed from [the three-correction argument](three_tenths.md), [the signed product estimate](products.md), [the interpolated frame](undifferenced.md) and [binary splitting](runs.md). These use the uniform rectangle moment result of w-7d21, *The signed replica estimate XXXIV*, at `d972e7ff973b` on `ym-gear1-shell-7d21`. On the inner box use the smooth interpolated frames $h_x$. Put $A_e=g^{-1}\operatorname{Im}(h_x U_e\bar h_y)$, $F_p=g^{-1}h_x\operatorname{Im}(U_p)\bar h_x$ at the base. Their fixed moments are bounded. Each differs from the unit-frame formula only on an event of probability smaller than every power of $B^{-1}$, in the sense that one may extend the unit frames arbitrarily there. All subsequent derivative statements use the smooth formulas. We denote an error bounded at every fixed finite moment order by $O_p$.

For a bounded finite sum of point sources as above put $Z=\langle\phi,F\rangle$. Use the directions $(v_i,w_i)$, $0\le i\le3$, of Section 3 there. In particular
\[
 (v_0,w_0)=\chi_0(u,w),\qquad
 v_1=-g\chi_1 d^*G\,\mathfrak B(A,(v_0,w_0)).
\]
Let $\partial$ denote $g$ times the left vector field with coefficients $\sum v_i$ in the frames. With one grid shift for the fixed finite set of individual sources and all bounded combinations, we have
\[
       \partial(BS)=Z+O_p(B^{-3/5}),\qquad
       \operatorname{div}\partial=O_p(B^{-3/5}).
 \tag{3}
\]
Here and below the divergence is for product Haar. To see the improvement over the quoted unit-mask bound, in (6) of that proof the cutoff error $r_0$ is deterministic, of size $O(T^{-4})$, supported on a box of size $O(T)$. In (1) of the signed product estimate use $H\asymp T$ and the **auxiliary** scale $R'\asymp B^{3/10}$, with $R'\le B^{3/10}$. This gives $g(R')^{-1/3}=O(B^{-3/5})$. All other costs already have that order or smaller at mask radius 1. The largest are $T^{-3/2}$, $T/B$ and $T^{7/2}/B^2$. The divergence bounds use (7) and the color trace cancellation in Section 4 there. Choose the shift by the sum of the deterministic majorants for each face. No derivative of a random choice of shift occurs.

Here is the bilinear map in the form we need:
\[
 \begin{split}
 \mathfrak B(A,(v,w))&=L(A,v)+M(A,w),\\
 L(A,v)&=d(v\times A)+2\mathcal T(A,v),\\
 \langle dA,M(A,w)\rangle&=-\langle\mathcal T(A,A),d_2^*w\rangle .
 \end{split} \tag{4}
\]
Products on links in $d(v\times A)$ use the stored positive links. Indeed the derivative of the scaled imaginary link at fixed frames is $v+g v\times A+O_p(g^2)$ for bounded $v$. The ordered product on a face is $dA+g\mathcal T(A,A)+O_p(g^2)$, with the same local Taylor expansion for the derivative. The scalar score pairs the derivative with $F/\operatorname{Re}U_p$, with $\operatorname{Re}U_p=1+O_p(g^2)$. One may restrict to real part above $1/2$ for this expansion and use the exact bounded product derivative on the negligible complement. Thus $L$ can be used in the score with the same quadratic remainder. For $M$ use the imaginary cube identity (7) of [the score calculation](quarter.md). Test the exact identity on deterministic links $\exp(gA)$ and collect the coefficient of $g$ after scaling the face by $1/g$. It is $d_2\mathcal T(A,A)$ plus the local cross products paired with $w$ to define $M$. This proves the last line of (4) on all compact tests and by summation on the decaying directions used here. No gauge fixing of the integration measure is involved.

## 3. Differentiated faces and link contractions

Write $s_{xe}$ for signed mean visits in the frame paths, $\lambda_x=\sum_e s_{xe}(v_0)_e$, and $(\Gamma\lambda)_e=\lambda_x-\lambda_y$. The angular derivative is by left rotation at the frame. We have uniformly
\[
 \begin{split}
 \|\lambda\|_\infty&\le C\log(2T),\\
 \partial A_e&=u_e+(\Gamma\lambda)_e+O_p(g\sqrt T\log(2T))
                      && (|x|\le T/30),\\
 \partial F_i&=r_i+g\left\{L(A,u)_i-
       \big(\Pi\mathfrak B(A,(u,w))\big)_i+[\lambda_{x_i},F_i]\right\}
                         +O_p(B^{-3/5}).
 \end{split} \tag{5}
\]
In the projection here we may set $A$ to zero outside $|x|\le T/32$. Use sup norm for these box radii. To check (5), on each run the sum of $(1+|e-x_i|)^{-3}$ is bounded and there are $O(\log(2T))$ runs. The weighted visits of (2) in the three-correction argument add at most $\sqrt T$. This bounds both the leading path sum and the remainder in the derivative of $A$ from $v_0$. For the higher directions, the sum along a whole path in $L^p$ is $O_p(g\log(2T))$ using the pointwise envelopes $C_p g^i(1+|x-x_i|)^{-a_i'}$ of (5) there, with exponents $5/2,3/2,1/2$. In the last case allow $C\sqrt T$ per run. The same reasoning gives angular velocity $g\lambda_x+O_p(g^2\sqrt T\log(2T))$. On the target faces, $d v_1$ is exactly the negative projected term with the input cutoff $\chi_0$ in the directions. Removing that cutoff and truncating $A$ as stated cost $O_p(gT^{-3})$ by the tails $O((1+|x|)^{-4})$ of $\Pi$ and $O((1+|x|)^{-3})$ of $(u,w)$. The other fixed-frame terms follow from the product expansion in (4) since $v_1=O_p(g)$, $v_2,v_3=O_p(g^2)$ there.

Write $\mathcal Z=\langle\phi,\mathcal G\rangle$, $\sigma^2=\langle\phi,r\rangle$. For any fixed integer $a\ge0$, uniformly on the link set in (5),
\[
 \begin{split}
 \mathbb E A_e Z^a&=a\,(u+\Gamma\lambda)_e\,
        \mathbb E\mathcal Z^{a-1}+O(g\sqrt T\log^2(2T)),\\
 \mathbb E F_i Z^a&=a\,r_i\,\mathbb E\mathcal Z^{a-1}
                                      +O(g\log^2(2T)).
 \end{split} \tag{6}
\]
A zero prefactor omits the term. To prove this use (3) on $Z^{a-1}$ and then on $A_e Z^{a-1}$ or $F_i Z^{a-1}$. We have $\partial Z=\sigma^2+O_p(g\log(2T))$, hence the scalar moments equal Gaussian moments with $O(g\log(2T))$ error at this stage. The recursion for the mixed moment with $A_e$ has first term $(u+\Gamma\lambda)_e\mathbb E Z^{a-1}$ and second term $(a-1)\sigma^2\mathbb E A_e Z^{a-2}$ up to the stated error. Use the Gaussian recursion and induction from $\mathbb E A_e=0$ by common color invariance. The proof for $F_i$ uses the last line of (5). This avoids any postulate about the law of all the gauge-dependent links.


## 4. Gauge cancellation and the recursion

Put
\[
 D(A,F)=\langle\psi,L(A,u)\rangle-\langle r,M(A,w)\rangle
                                   +\langle\phi,[\lambda,F]\rangle.
\]
Thus $\partial Z=\sigma^2+gD(A,F)+O_p(B^{-3/5})$. The coefficients of $A$ in $D$ have bounded absolute sum with tail $O(T^{-3})$ outside the truncation in (5). Extend $\lambda$ by zero outside the frame box. Formula (6) gives
\[
 \mathbb E D(A,F) Z^a
       =a D(u+\Gamma\lambda,r)\,\mathbb E\mathcal Z^{a-1}
          +O\big(g\sqrt T\log^3(2T)+T^{-3}\log(2T)\big).
 \tag{7}
\]
The gauge identity for a link direction $v$ is
\[
 2\mathcal T(\Gamma\lambda,v)=[\lambda,dv]
                   -d\big((\lambda_x+\lambda_y)\times v_e\big).
\]
Indeed compare the coefficient of $g^2 t$ in the imaginary plaquette on links
$\exp(g\lambda_x)\exp(gtv_e)\exp(-g\lambda_y)$ and in its conjugation at the base. Consequently $L(\Gamma\lambda,u)=[\lambda,r]-d[\lambda_x,u_e]$. Polarize the last line of (4), use $d\Gamma\lambda=0$, and pair the preceding identity with $\psi$, which annihilates curls. This gives
\[
 \langle r,M(\Gamma\lambda,w)\rangle
          =-\langle\psi,[\lambda,r]\rangle,\qquad
 D(u+\Gamma\lambda,r)=3\{\langle\psi,\mathcal T(u,u)\rangle
                                    +\langle\phi,[\lambda,r]\rangle\}.
 \tag{8}
\]
All the signs use the path from the root **to** the base.

By (3), (5) and (7), for $n\ge2$,
\[
 \mathbb E Z^n=(n-1)\sigma^2\mathbb E Z^{n-2}
      +g(n-1)(n-2)D(u+\Gamma\lambda,r)\mathbb E\mathcal Z^{n-3}
      +O(B^{-3/5}).
\]
The solution through first order is the Gaussian moment plus
$g n(n-1)(n-2)D(u+\Gamma\lambda,r)\mathbb E\mathcal Z^{n-3}/3$.
This identity uses no division by $\sigma^2$. Polarization using the same shift in every direction proves (2) for the framed variables $F$ with $P_i u$ replaced by $\lambda_{x_i}$, for arbitrary polynomials, before taking invariants.

## 5. Returning to transported tests

Let $b$ index a face label and a color component, and write $u_b,\lambda_b$ for the directions induced by its unit source. A subscript $a$ on a bracket denotes evaluation at that face and that color component. The moving-frame term for a polynomial $O$ is, after omitting $g$,
\[
             \sum_{a,b}\mathbb E O''_{ab}(\mathcal G)
                            [\lambda_b,\mathcal G]_a .
 \tag{9}
\]
This is the polarized form of $\langle\phi,[\lambda,r]\rangle$, by Gaussian integration by parts, valid for a singular covariance as well.

Rotate each group by the auxiliary frame at its root. Transporting the $F_i$ in this frame gives $F_i+g[P_i A,F_i]+O_p(g^2 l^2)$ for $l\ge1$, exactly $F_i$ for empty paths. This follows by telescoping the product twice using the moment bounds on individual chords, including reversed links. Polynomial Taylor errors have the same bound when $gl\le1$. Apply (6) by polarization to the linear term. Its contribution is (9) with $\lambda_b$ replaced at face $i$ by
$P_i u_b+\lambda_b(\text{root})-\lambda_b(x_i)$. A derivative falling on the explicit $F_i$ in the bracket gives zero since the unit source and its link or frame response have parallel color. The error is bounded by $C g^2 l\sqrt T\log^2(2T)$, which is $O(B^{-3/5}+(1+l)^2/B)$ by the quadratic inequality. The base-point terms cancel.

For each $b$, the infinitesimal common rotation in a group with parameter $\lambda_b(\text{root})$ annihilates $O$ identically. Differentiate that identity in coordinate $b$. The derivative hitting the rotation vector is zero by the same parallel-color property. This kills the residual root term of (9), leaving exactly (1). This proves (2).

`odd_checks.py` tests the full quaternion left derivative against (4), the cubic cube identity, the adjoint sign, (8), telescoping and a finite magnetic example. On its random test the direct contact and action terms add to about $38.22$, while the unremoved frame term is about $-29.16$. Treating the frame as constant at this order fails. Finite checks use mean-zero sources to remove the harmonic two-forms. In the proof the inverse is on the infinite lattice, with the actual torus handled by the cutoff and the score estimates.

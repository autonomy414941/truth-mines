# Finite-dimensional stability of rotations

Cabello Sánchez, Ferenczi and Randrianantoanina ask whether approximate transitivity of a finite-dimensional norm forces its Banach–Mazur distance from Hilbert space to tend to one, uniformly in dimension. Problem 5.1 asks, “Can the hypothesis on the dimension be removed?” It proposes two hypotheses. For $\delta$-dense orbits of genuine isometries we prove a quadratic estimate attained by real normed planes. For maps of small distortion that take one unit vector exactly to another, the distance from Hilbert space can be arbitrarily large, even with a contractively complemented hyperplane and simultaneous control of extensions of isometries of subspaces of every dimension. Both conclusions hold over the real and complex fields. [Definitions on pp. 3 and 11, Problem 5.1 on p. 46](https://arxiv.org/pdf/2012.08344v2)

We also characterize the exponents $1\le p\le\infty$ for which every isometry between subspaces of $\ell_p^n$ extends to an automorphism with distortion bounded independently of both dimensions. At each exceptional exponent $p=4,6,\ldots$, a pair of explicit planes generates tensor powers of dimension $2^h$ in ambient dimension $(1+p/2)^h$. Even the least norm of a linear extension grows as a positive power of the ambient dimension. The original rotation problem for a single infinite-dimensional separable space with transitive isometry group remains open.

## Two notions of approximate transitivity

All spaces and operators use the same scalar field $\mathbb F=\mathbb R$ or $\mathbb C$. Write $S_X$ for the unit sphere of $X$ and $G$ for the group of its surjective linear isometries. For finite-dimensional $X\ne0$ define its orbit defect by
$$
 \delta_X=\max_{x,y\in S_X}\min_{U\in G}\|Ux-y\|.
$$
The extrema exist by compactness. In comment (1) after Fact 1.6 of the survey, $\delta$-*transitive* means $\delta_X\le\delta$, and $\delta$-*asymptotically transitive* means that for each $x,y\in S_X$ there is an invertible linear $T$ with $Tx=y$ and $\max(\|T\|,\|T^{-1}\|)\le1+\delta$. The Banach–Mazur distance $d_{\rm BM}(X,Y)$ is the infimum of $\|T\|\|T^{-1}\|$ over linear isomorphisms $X\to Y$.

**Theorem 1.** If $\dim X=n$ and $\delta_X<1$, then
$$
 d_{\rm BM}(X,\ell_2^n)\le (1-\delta_X^2)^{-1/2}.
$$
Equality holds for an infinite family of real planes with positive defects tending to zero.

**Proof.** Average an inner product over the compact group $G$ using invariant probability measure. Denote its invariant Euclidean or Hermitian norm by $|\cdot|$. Put $m=\min_{S_X}|x|$ and $M=\max_{S_X}|x|$. Fix $|x|=M$ on the sphere. Some $y$ in the orbit of a minimizer satisfies $\|x-y\|\le\delta_X$ and $|y|=m$. The ball of radius $m$ is contained in the closed unit ball of $X$ and touches it at $y$. Every real supporting hyperplane of the latter at $y$ therefore supports the Euclidean ball there. Its unique tangent plane gives $\operatorname{Re}\langle x,y\rangle\le m^2$. Consequently
$$
 M^2-m^2\le |x-y|^2\le M^2\delta_X^2 .
$$
The identity into the invariant inner product space has distortion $M/m$. This proves the estimate.

For sharpness take the regular $4j+2$-gon, $j\ge1$, of circumradius one centered at zero with one vertex at angle zero. Put $a=\pi/(4j+2)$. The dihedral symmetries move any given boundary point into the half edge from that vertex to the adjacent edge midpoint. This segment has Euclidean length $\sin a$ and direction $a+\pi/2=(2j+2)a$, a vertex direction. Its norm diameter is therefore $\sin a$. Applying two symmetries and then undoing one gives $\delta_X\le\sin a$.

Any comparison with a Hilbert norm of distortion $D$ gives, after scaling, a quadratic form satisfying $\|z\|^2\le Q(z)\le D^2\|z\|^2$. Averaging over polygon rotations keeps both inequalities and makes $Q$ a scalar multiple of the Euclidean form. Thus the best distance is the ratio of circumradius to inradius, $\sec a$. As $\delta_X\le\sin a<1$, the estimate already proved gives $\delta_X\ge\sin a$. In particular the coefficient $1/2$ in the small-defect expansion of the estimate is optimal. $\square$

The cutoff $\delta<1$ is also necessary for a dimension-independent estimate. On the real unit sphere of $\ell_\infty^n$, coordinate sign changes can match the signs of two vectors, after which each coordinate differs by at most one. Thus every orbit is $1$-dense. Averaging any comparison quadratic form over coordinate signs and permutations makes it scalar. Testing a coordinate vector and the all-ones vector then gives $d_{\rm BM}(\ell_\infty^n,\ell_2^n)=\sqrt n$.

## Exact transport by linear maps of small distortion

Set $r=|1-2/p|$ for $1\le p<\infty$. We first give a construction whose cost is independent of the number of atoms.

**Lemma.** For each unit vector $v\in\ell_p^s$ and each specified coordinate vector $e$, there is an automorphism $A$ with $Ae=v$ and
$$
 \max(\|A\|,\|A^{-1}\|)\le (3\sqrt2)^r .
$$

**Proof.** Permute coordinates to put $e$ first. Diagonal signs or phases at the output allow us to assume $v\ge0$. If $v=e$ there is nothing more to do. Write $v=(a,bw)$ with $a,b\ge0$, $b>0$, $a^p+b^p=1$, and $\|w\|_p=1$. Discard the zero coordinates of $w$ for now. The tail is isometric to the functions on a probability space of atoms of weights $\mu_i=w_i^p$ by sending a tail vector $(z_i)$ to $(z_i/w_i)$. The first coordinate is a separate atom of mass one. Write $E$ for the probability average on the tail, $h=(a^2+b^2)^{1/2}$, $\alpha=a/h$ and $\beta=b/h$. In the weighted coordinates use
$$
 U(s,f)=\big(\alpha s-\beta Ef,\ f+\beta s+(\alpha-1)Ef\big).
$$
On the first coordinate and the constant tail this is a rotation. It fixes the mean-zero tail. The decomposition is orthogonal for the weighted $L_2$ norm, so $U$ is unitary there and its inverse replaces $\beta$ by $-\beta$. In $L_\infty$ the first component has norm at most $\alpha+\beta$ on the unit ball and the tail at most $1+\beta+(1-\alpha)\le3$, since averaging has norm one. Both signs of the rotation satisfy the same bounds. Their adjoint relation for the weighted pairing gives the same $L_1$ bounds. Riesz–Thorin interpolation between the corresponding endpoint and $2$ gives the bound $3^r$ on both $L_p$ operator norms. The same argument applies to real scalars by restriction from the complex matrices.

Now $hU$ sends $(1,0)$ to $(a,b\mathbf1)$. The two-coordinate norm comparison gives $\max(h,1/h)\le2^{|1/p-1/2|}$. Conjugating back by the weighted coordinate identification, extending by the identity on discarded coordinates and restoring phases gives the claimed operator. $\square$

**Theorem 2.** For every $1\le p<\infty$, any two unit vectors of $\ell_p^n$ can be joined exactly by an automorphism with both norms at most $18^r$. If $p$ is not an even integer, the same bound holds for extending any linear isometry $u:E\to F$ between subspaces of $\ell_p^n$, with no restriction on their dimensions. For $p=2$ the bound is one.

**Proof.** Composing one map of the lemma with the inverse of another proves the assertion on vectors. For subspaces let $E\ne0$. Restriction of the source coordinates to $E$, and pullback of target coordinates by $u$, give two lists of linear forms on the same space. Their sums of absolute $p$th powers agree identically. Ignore zero forms, and group all nonzero forms from both lists by proportionality over $\mathbb F$. Choose a representative $\psi$ of each class. We claim that in each class the two sums of the absolute $p$th powers of the proportionality constants agree.

In dimension one this follows by evaluation at a nonzero vector. In higher dimension the kernel of $\psi$ contains a point $z$ in none of the other kernels, since finitely many proper linear subspaces cannot cover it over an infinite field. On a real line $z+tv$ with $\psi(v)\ne0$, the contributions of all other classes are real analytic around $t=0$, including for complex-valued forms. The difference of the two contributions in the chosen class is a constant times $|t|^p$. For $p$ outside the even integers this function is not real analytic there. The constant must vanish. This is the finite atomic form of Plotkin–Rudin equimeasurability. [Ferenczi, López-Abad, Mbombo and Todorčević, §4.1](https://arxiv.org/pdf/1903.05504)

Every class therefore occurs on both sides. On the block of coordinates corresponding to $\psi$, the vector of source evaluations of $x\in E$ is $\lambda_\psi(x)v_\psi$, with $\|v_\psi\|_p=1$, where $\lambda_\psi$ is $\psi$ multiplied by the $\ell_p$ norm of its coefficients. On the target block it is $\lambda_\psi(x)w_\psi$ with $\|w_\psi\|_p=1$ and exactly the same scalar. Choose one coordinate in each source block and use the inverse map of the lemma to send $v_\psi$ to that coordinate vector. Take the direct sum of these maps with the identity on coordinates vanishing on $E$. Its two norms are bounded by the maximum of the block bounds. A permutation of the $n$ coordinates matches all the chosen source coordinates to their target counterparts, irrespective of differences between block sizes. Apply the lemma on the target blocks to reconstruct $w_\psi$. The composition extends $u$ and has both norms at most $(3\sqrt2)^{2r}=18^r$. A map on the zero space can be extended by the identity. For $p=2$ complete orthonormal bases. $\square$

**Corollary (negative answer under asymptotic transitivity).** For every $\delta>0$ the Banach–Mazur distances to Hilbert space are unbounded among the finite-dimensional $\delta$-asymptotically transitive spaces. This still holds upon requiring a norm-one projection onto a hyperplane and $(1+\delta)$-extensions of all partial linear isometries, with inverse having the same bound.

Indeed $d_{\rm BM}(\ell_p^n,\ell_2^n)=n^{r/2}$. The ordinary norm comparison gives the upper bound; averaging a squared Hilbert norm between $\|\cdot\|_p^2$ and $D^2\|\cdot\|_p^2$ over coordinate signs and permutations reduces it to a scalar multiple of $\|\cdot\|_2^2$. Testing a coordinate vector and the all-ones vector gives the lower bound. Choose a fixed non-even $p\ne2$ so close to two that $18^r\le1+\delta$, and let $n$ grow. Coordinate deletion gives a contractive projection onto a hyperplane. Explicitly, for $k\ge4$ take
$$
 p_k=\frac{2k}{k-1},\qquad n_k=2^{2k^2}.
$$
The two extension norms are bounded by $18^{1/k}$ while the distance is $2^k$.

The sentence following Problem 5.1 suggests a complemented-hyperplane argument by ultraproducts. Under the second hypothesis the finite-dimensional inference fails even though the exact theorem about almost-transitive real spaces of dimension at least three with a norm-one hyperplane projection holds. The finite-dimensional examples are compatible with that theorem because the ultraproduct of the displayed sequence along any free ultrafilter **is** Hilbert. To see the distinction, write $H(x,y)=((x+y)/\sqrt2,(x-y)/\sqrt2)$. On scalar $\ell_p^2$ its norm is at most $2^{r/2}$ by interpolation of its endpoint norms $\sqrt2$ and its Hilbert norm one. Applying this coordinate by coordinate yields the same estimate on $\ell_p^2(\ell_p^n)$. Switching the outer two-coordinate norm to $\ell_2$ costs a further factor at most $2^{r/2}$ in operator norm. Since $H^2=I$, on $\ell_2^2(\ell_p^n)$ the norm ratio for $H$ lies between $2^{-r}$ and $2^r$. Thus the usual parallelogram identity holds in the ultraproduct as $r\to0$. This controls pairs of vectors uniformly while allowing $n^{r/2}$ to diverge. [Randrianantoanina, *A note on Banach–Mazur problem*](https://arxiv.org/abs/math/0110202)

The norm bound in the second hypothesis allows a positive error in both directions. The semitransitivity problem requires the transporting automorphism to be a contraction in the forward direction. The real spaces $\ell_p^n$ for $1\le p<\infty$, $p\ne2$, $n\ge2$ fail that condition. [Cabello Sánchez and Cabello Sánchez, Theorem 2.3 and the following paragraph](https://arxiv.org/abs/2209.04652)

## The exceptional exponents

**Theorem 3.** For $p=2k$, $k\ge2$, put $m=k+1$. There is a linear isometry $u$ between two planes in $\ell_p^m$ and a constant $\lambda_k>1$ such that, in dimension $n=m^h$, the least operator norm of any linear extension of $u^{\otimes h}$ is exactly $\lambda_k^h$. In particular, a bound independent of both subspace and ambient dimension for extensions to automorphisms exists precisely for $p\notin\{4,6,8,\ldots\}$ among $1\le p<\infty$.

**A pair of planes.** Put $c_j=\binom{2k+1}{j}^{1/p}$. Send $(s,t)\in\mathbb F^2$ to $(c_j(s+jt))_j$, using the even nodes $0,2,\ldots,2k$ for $J_e$ and the odd nodes $1,3,\ldots,2k+1$ for $J_o$. Both maps are injective. As a polynomial in a real variable $j$, $|s+jt|^{2k}$ has degree at most $2k$, also for complex $s,t$. Its signed binomial sum of order $2k+1$ vanishes. Hence $u=J_oJ_e^{-1}$ is an isometry between their ranges.

Suppose a contraction $T$ extends $u$. The real differentiable function $\|x\|_p^p-\|Tx\|_p^p$ has a minimum zero at each $x=J_e(s,t)$. Write $j_p(x)=(|x_i|^{p-2}x_i)_i$ in the usual dual pairing. Differentiating in all real directions yields $T^*j_p(J_o(s,t))=j_p(J_e(s,t))$ (the real pairing also determines complex vectors). In particular, for real $s,t$, every polynomial $(s+j t)^{2k-1}$ at an even node $j$ would be in the linear span of the corresponding odd-node polynomials. The positive factors $c_j^{2k-1}$ do not affect spans. Any $k+2$ such forms at distinct nodes are independent by the Vandermonde determinant on coefficients of $s^{2k-1-i}t^i$, $0\le i\le k+1\le2k-1$. This rules out the contraction. There are linear extensions by finite dimensionality, and a norm minimizer exists by compactness of bounded closed sets of matrices. Call its norm $\lambda_k>1$.

**Tensor powers.** Let $X=\ell_p^m$, $E=J_e(\mathbb F^2)$, and $T_0$ be a minimum-norm extension. Identify the $h$-fold ambient tensor coordinates with $\ell_p^{m^h}$. Applying an operator to one coordinate index acts separately on the one-dimensional-index slices, so its norm is bounded by its ordinary operator norm, with equality on elementary tensors. This proves $\|T_0^{\otimes h}\|=\|T_0\|^h$. On $E^{\otimes h}$, applying $u$ one index at a time preserves the norm: before each application the slices at that index lie in $E$, by expansion as a sum of elementary tensors. Thus $u^{\otimes h}$ is a partial isometry.

For the lower bound, apply Hahn–Banach to the class of $T_0$ in the quotient of $\mathcal L(X,X)$ by the maps vanishing on $E$. Obtain a linear functional $\Lambda$ of dual norm one annihilating that subspace and taking value $\lambda_k$ on $T_0$. It admits two tensor representations.

1. In the representation $\Lambda(A)=\sum_i f_i(Ax_i)$ one can take $x_i\in E$. Indeed extend a basis of $E$ to one of $X$ and express $\Lambda$ in the matrix entries on that basis. The coefficients of all complementary columns vanish.
2. It also has a representation $\sum_j g_j(Az_j)$ with $\sum_j\|z_j\|\|g_j\|\le1$, without a restriction on the $z_j$. The closed convex hull of evaluations at unit vector and unit dual-vector pairs is the full dual unit ball by the definition of operator norm and finite-dimensional separation. This hull is compact and balanced, including over $\mathbb C$ since phases can be absorbed into the functionals.

These are representations of the same tensor in $X\otimes X^*$. Take its $h$-fold tensor product and regroup input and output indices. Representation 1 shows the resulting functional agrees on every extension of $u^{\otimes h}$ with its value on $T_0^{\otimes h}$, namely $\lambda_k^h$. Representation 2 shows its dual norm on ambient operators is at most one, since $\ell_p$ and dual $\ell_{p'}$ norms of elementary tensors multiply. Together these give the matching lower bound and complete the proof. $\square$

**A rational lower bound for the quartic example.** For $k=2$ the preceding proof yields a computable power bound without solving an operator norm minimization. Take $s=-7,-3,-2,-1$ with respective signed weights $b_s=-1,25,16,-10$ and put $u_s=\operatorname{sgn}(b_s)/2$. They satisfy
$$
 \sum_s b_s(s+j)^3=30(j-1)(j-3)(j-5).
$$
Write $x_s=J_e(s,1)$, $y_s=J_o(s,1)$, and let $e_0$ be the unit coordinate at node zero. For any extension $T$, put $v=Te_0$. The tangent inequality for the convex function $\|\cdot\|_4^4$ gives
$$
 \sum_s |b_s|\,\|y_s+u_s v\|_4^4\ \ge\ \sum_s |b_s|\,\|y_s\|_4^4=17152.
$$
Indeed the sum of the linear terms is zero in each odd coordinate by the cubic identity, also for complex $v$ upon taking real parts. On the source side only coordinate zero changes, so
$$
 \sum_s |b_s|\,\|x_s+u_s e_0\|_4^4
 =17152+\sum_s |b_s|\big((s+u_s)^4-s^4\big)=66929/4 .
$$
The ratio proves $\lambda_2^4\ge68608/66929$. The minimum norm in dimension $3^h$ is therefore at least $(68608/66929)^{h/4}$.

**The supremum norm endpoint.** For $p=\infty$ every linear isometry between subspaces of $\ell_\infty^n$ extends to an automorphism with both norms at most three. To see this, pull back the coordinates of both embeddings to the same nonzero space $E$. Each coordinate list generates the dual unit ball as its absolute convex hull by Hahn–Banach applied to $E\subset\ell_\infty^n$. In finite dimension this hull is the convex hull of the compact set of all unimodular multiples of the listed forms. Every extreme point belongs to that set, and the extreme points generate the ball. Thus, for each extreme orbit under unimodular scalars, one representative occurs in both lists up to phase. By separate coordinate permutations and phases arrange these representatives at the same first $r$ coordinates. For an input in $E$ write $x$ for the vector of these values. Each remaining coordinate on either side is a linear combination of them with coefficient absolute sum at most one. The two embeddings now have the form $(x,Ax)$ and $(x,Bx)$ with $\|A\|_{\infty\to\infty},\|B\|_{\infty\to\infty}\le1$. The shear $(x,y)\mapsto(x,y+(B-A)x)$ extends the isometry. The inverse subtracts the same term, so both bounds follow from $\|B-A\|\le2$. Undoing the signed or phased permutations preserves them. For $E=0$ use the identity. This completes the exponent classification on the entire interval $[1,\infty]$.

**Relation to prior extension results.** For atomless $L_p[0,1]$, the Plotkin–Rudin theorem and work of Lusky already give strong extension statements off the even exponents. Ferenczi, López-Abad, Mbombo and Todorčević prove a robust obstruction at even exponents in Proposition 2.10, and Randrianantoanina exhibited a failure of isometric stability of complementation there. Theorems 2 and 3 concern extension in the *original finite atomic ambient space*. They give bounds independent of the number of atoms with limit one at $p=2$, and a concrete two-plane whose tensor powers provide a power lower bound. [Amalgamation and Ramsey properties of \(L_p\) spaces, Example 2.8 and Proposition 2.10](https://arxiv.org/pdf/1903.05504) · [On isometric stability of complemented subspaces of \(L_p\)](https://arxiv.org/abs/math/9709214)

## Verification

The proofs cover all dimensions. Each verifier raises an exception on a failed check even when Python optimization is enabled. The two accompanying standard-library programs check exact instances of the polygon geometry, the weighted rotation and the even-exponent obstruction, including failure controls. Run each with an optimized interpreter.

    python3 -E -B -O verify.py
    python3 -E -B -O independent.py

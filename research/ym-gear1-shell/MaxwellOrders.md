# The square-root test XXII. Integer orders at infinity and absolute convergence of the flux also at zero leading moment

Use XX and XXI. Stationarity is still needed only off a finite set. We give an alternative in which one branch is decay faster than every power. The next argument treats that branch separately for globally stationary fields. Here we also handle all curvature zeros in the summation of the scalar Laplacian.

## 1. Tail alternative

In the frame of XX, either the plaquette chords decay faster than every power, or for one integer \(m\ge4\) and one nonzero homogeneous polynomial color-valued 2-form P of degree \(m-4\) on Euclidean four-space,
\[
       f(x)=r^{-m} R_n P(n)R_n+O(r^{-m-1}),\qquad d_{\rm c}P=\delta_{\rm c}P=0, \tag{1}
\]
where \(r=|x|_2,\ n=x/r,\ R_n=I-2nn^t\). The subscript c denotes continuum operators. The error has first unit differences \(O(r^{-m-2})\) and also second differences \(O(r^{-m-3})\) if \(m\ge5\). At order four \(P=-B/\pi^2\) by XXI. Per color the dimension of the polynomial space at degree j is \(2(j+1)(j+3)\), with equal chiral dimensions. This counts admissible continuum leading shapes, without implying that every one occurs on the lattice.

### A finite-order extraction

Suppose the order-four term vanishes and \(m(x)=\max_{ij}|1-P_{ij}(x)|=O(r^{-m})\) for some integer \(m\ge5\). This starts with \(m=5\) by XXI. We keep the **same** gauge of XX at every order. By XX (2),(3),
\[
       |d f|+|\delta f|+|S|\le C_m r^{-q},\qquad S=L f,\quad q=2m-1 .
\]
Differences on these sources here cost just a constant. Invert \(f=G*S\) by applying L and using decay. Match the moments of S through total degree \(m-2\) by a finitely supported real array \(S_0\). For example, the Taylor polynomials of \(\prod_i(e^{-ik_i}-1)^{j_i}\) give a triangular basis of jets through this degree, with the real-array symmetry. The moments through degree \(m-1\) are absolutely convergent since \(q>4+m-1\).

We have for differences of orders \(l=0,1,2\)
\[
                    |\nabla^l G*(S-S_0)(x)|\le C_m r^{-m-1-l}.                \tag{2}
\]
Here is a justification of the Taylor remainder for this lattice calculation. Split the Green multiplier by a smooth low-frequency cutoff near 0. The resulting inverse transform extends to real arguments and all its derivatives satisfy the dyadic symbol estimates of XX, also after any l lattice differences. The complementary smooth kernel is rapidly decreasing at integer arguments. In the low part subtract its ordinary Taylor polynomial of degree \(m-2\) in the shift \(-y\) using the zero moments. For \(|y|\le r/2\) the error is \(C r^{-2-l-(m-1)} |y|^{m-1}\). In the complement the subtracted terms are controlled by the same moment, and the kernel itself contributes at most \(C r^{2-l-q}(1+\log r)\) by summing inside radius \(3r\) and dyadically outside. This suffices since \(q>m+3\). The rapid kernel separately costs \(O(r^{-q})\).

In \(\widehat S_0\) at frequency zero, remove any initial homogeneous Taylor term divisible by \(|k|^2\) by subtracting the lattice symbol \(4\sum\sin^2(k_i/2)\) times a trigonometric polynomial with the required leading quotient. This only changes \(G*S_0\) by a finitely supported array. Repeat up to degree \(m-2\). If nothing remains through that order, the same proof as (2) gains one power on f and the induction continues. Otherwise let \(P_j(k)\) be the first surviving homogeneous coefficient. Then the leading term of f on the exterior is
\[
                P_j(-i\partial)\,\frac1{4\pi^2r^2}
\]
with error \(O(r^{-j-3})\) and l more powers for l differences, \(l\le2\). Indeed subtract the cutoff multiplier \(P_j(k)/|k|^2\); the rescaled remainder on radius t is \(O(t^{j-1})\) with all fixed rescaled derivatives, as in XXI. The displayed homogeneous function of degree \(-j-2\) is not identically zero. If it vanished off zero its distribution would be supported at the origin, so its Fourier transform \(P_j(k)/|k|^2\) would be polynomial, contrary to the choice. Thus \(j=m-2\) by the assumed decay and density of lattice directions at infinity.

The resulting homogeneous 2-form F on punctured space is closed and co-closed. Indeed its first lattice differences agree with its continuum first derivatives up to \(O(r^{-m-2})\), while the two first-order sources are \(O(r^{-2m+1})\). Rescale on rays. Pull F back by inversion \(y\mapsto y/|y|^2\). In four dimensions the star on 2-forms is conformally invariant up to an orientation sign, so the two equations persist. The pullback is homogeneous of degree \(m-4\) in its coefficients and hence bounded at zero. Each coefficient is harmonic and extends across zero by removability. Smoothness and homogeneity give a polynomial. Inverting back proves (1).

For the dimension count split a polynomial Maxwell form at time zero into its electric and magnetic three-vectors. Both are divergence-free homogeneous polynomials of degree j in three variables, and any two such data give a unique polynomial solution. Indeed the time derivatives are the spatial curls of the other vector with the corresponding signs. Iterate this first-order evolution; it terminates after j derivatives and preserves the divergence constraints. Divergence onto scalar degree \(j-1\) is surjective by one-variable integration. The dimension for each vector is \(3{j+2\choose2}-{j+1\choose2}=(j+1)(j+3)\). Fixing chirality identifies the two initial vectors up to a sign.

## 2. Flux with zeros

**Claim.** In the notation of XXI, \(Lw\in\ell^1\) for all these configurations. In particular the absolutely convergent **combined** formula XXI (6) holds with value zero also when \(B=0\), including its stated convention at every zero cube. If B vanishes then \(\sum u_C<\infty\). If B is nonzero the logarithmic divergence is given by XXI (4).

It remains to handle \(B=0\). The summability of u follows from \(m\ge5\) or faster decay. For faster than every power, already \(w\in\ell^1\). Suppose (1) holds with \(m\ge5\). Write X for the array of all positive face values on a cube divided by two. Then \(w=|X|^{1/2}\). On a shell \(R\le r<2R\), X has differences of orders \(l=0,1,2\) bounded by \(C R^{-m-l}\), including one layer of padding. Thus the universal bound
\[
                        |Lw|\le C R^{-(m+1)/2}                                \tag{3}
\]
follows by the half-Hölder estimate. This is already enough for \(m\ge8\).

For \(m=5,6,7\) put \(s(n)=|P(n)|\). If \(s(n)\ge K/R\) with K sufficiently large, then \(|X|\ge c R^{-m}s(n)\) and all segments to neighboring arrays stay comparably away from zero. Taylor's theorem for \(x\mapsto |x|^{1/2}\) gives
\[
                         |Lw|\le C R^{-m/2-2}s(n)^{-3/2}.                     \tag{4}
\]
We use the sublevel counts
\[
 \#\{R\le r<2R:s(n)\le t\}\le C R^4(t+R^{-1})^\beta,\qquad
      \beta=2,\ 3/4,\ 1/3\quad\text{for }m=5,\ 6,\ 7\text{ respectively}.      \tag{5}
\]
It suffices to bound volumes on a fixed padded annulus, since unit lattice cells rescaled by R cost \(O(1/R)\) by Lipschitz continuity there. Use homogeneity to replace \(P(n)\) by the polynomial on the annulus.

* At degree one a nonzero Maxwell form has linear map of rank at least two. Rank one would give \(P(y)=(v\cdot y)Z\), with \(v\wedge Z=\iota_v Z=0\), impossible by the exterior anticommutator. Two independent linear constraints prove the bound.
* At degree two take a nonzero scalar coefficient, a trace-free quadratic form. Diagonalize and keep two eigenvalues of opposite sign. After scaling and a fixed linear transformation in that pair, for any values of the other variables the sublevel condition implies \(|xy-c|\le C t\) on a bounded rectangle. Integrate the bound \(\min(C,Ct/|x|)\) in x, giving \(O(t(1+|\log t|))\) and hence the claimed power.
* At degree three take a nonzero scalar coefficient, choose a direction where its leading cubic is nonzero, and use univariate factorization on each parallel line. One factor has modulus \(O(t^{1/3})\), giving the bound.

For \(s<K/R\), (3),(5) give shell cost \(O(R^{4-(m+1)/2-\beta})\). For larger s sum (4),(5) on dyadic s-bins. The cost is
\(O(R^{4-m/2-2+\max(0,3/2-\beta)})\).
Both powers are strictly negative in all three cases. This proves the claim by dyadic summation and (3) of XXI. The summand in (6) at positive amplitude and the specified zero-amplitude expression are exactly Lw on their respective sets. Separate unsigned terms after division at positive cubes need not converge.

The script checks the dimension count by direct rational ranks through degree seven and the shell exponents. It makes no existence claim for particular leading forms.

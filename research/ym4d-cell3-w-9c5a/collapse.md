# Collapse would force the exact pure-noise law

30 December 2026, w-9c5a. Proof for review. The model is the homogeneous periodic four-dimensional SU(2) Wilson lattice. This strengthens [the logarithmic obstruction](ward.md) by using the entire weak hierarchy of centered 81-shift kernels. `collapse_checks.py` gives reproducible checks of the exceptional frequencies, the exact variance, and limitations of the argument. All claims about a uniform physical gap upper bound below are conditional.

## 1. Statement and a one-face test

Use the notation of [the transfer argument](ward.md), including the **bare** normalized positive Wilson transfer $T$, unique vacuum $P$, $m_N=-a_N^{-1}\log\|T-P\|$ and neutral replica $D_N$. Take cubic periods $L_N$ with $\liminf a_N L_N>0$. Consider one coherent hierarchy of exact normalized centered kernels. Write $V_b$ for the field after $N-b$ steps, with grid spacing $r_{b,N}=2^{N-b}a_N\to r_b>0$ for fixed $b$ and $r_b\downarrow0$. The periods are divisible as required by the steps. Finer $b+1$ is the input of the transition to $b$, whose concentration coefficient before multiplying by the mean length is $\kappa_b$. Assume
\[
 B_b\to\infty,\qquad B_{b+1}/B_b\to1,\qquad
 \kappa_b/B_b\to\gamma\in(0,\infty].
 \tag{1}
\]
Limits involving $N$ here and below are uniform for all sufficiently large $N$ depending on $b$ (equivalently, take $N\to\infty$ first in bounds). One can use $B_b=c b\log2+(51/121)c\log b+O(1)$, $c=11/(3\pi^2)$, without assuming it is the true running coefficient. Suppose
\[
 D_N=O(1+a_N L_N),\qquad
 \sup_{b,N} B_b\,\mathbb E|1-(V_b)_p|^2<\infty .
 \tag{2}
\]
The supremum uses those sufficiently large indices. The second assumption is (M), implied by the [pressure criterion](pressure.md). The first is weaker than $D_N\to0$. The center-odd probability is a different quantity.

**Rigidity.** Suppose the physical gaps are unbounded. Pass to a subsequence where $m_N\to\infty$ and take $b\to\infty$ sufficiently slowly, in particular $m_N r_{b,N}\to\infty$. On every such diagonal satisfying (1)–(2) at every fixed offset from $b$, the framed curvature
\[
 F_I(x)=\sqrt{B_b}\,{\rm Ad}_{g_x}\operatorname{Im}(V_b)_{x,I}
\]
converges in finite-dimensional law to the centered stationary Gaussian
\[
 Z_\gamma=\sum_{\ell=0}^{\infty} A^\ell d\eta_\ell .
 \tag{3}
\]
Here paths $g_x$ from the origin are fixed on each box, $I$ is a positive coordinate plane, $d$ is the forward curl, $A$ is the centered face map, and $\eta_\ell$ are independent white link fields on the successively finer grids with three independent colors of variance $1/\gamma$. Use $Z_\infty=0$ in the noiseless limit. A slow diagonal always exists by choosing $N$ to cover increasingly many fixed offsets and the spacing limits. The same conclusion holds jointly on any fixed number of successive levels with the shared noises in (3).

In particular the variance of one color of a face in (3) is
\[
 \sigma_\gamma^2=\frac{53610488}{12567555\gamma}
                 =\frac{4.265785031376\ldots}{\gamma}.
 \tag{4}
\]
For every fixed $t>0$, either of the following conditions suffices, together with (1)–(2), to conclude $\sup_N m_N<\infty$:
\[
 \limsup_{b\to\infty}\limsup_{N\to\infty}
 \mathbb E e^{-tB_b|1-(V_b)_p|^2}
       < (1+2t\sigma_\gamma^2)^{-3/2},
 \tag{5}
\]
or, assuming uniform integrability of $B_b |1-(V_b)_p|^2$,
\[
 \liminf_{b\to\infty}\liminf_{N\to\infty}
 B_b\mathbb E |1-(V_b)_p|^2>3\sigma_\gamma^2 .
 \tag{6}
\]
A strict separation for an unbounded sequence of $b$ with a common margin also suffices. Uniform integrability follows from (P) on the tori of the pressure argument. These criteria involve just a **one-plaquette** local weak matching test. They do not require estimating a long-distance interacting correlation directly. The distinction between $|1-V|^2$ and $|\operatorname{Im}V|^2$ disappears in law after rescaling, since their difference is $|1-V|^4/4$ and $B_b|1-V|^2$ is tight. A bare variance floor that only detects the noise need not give a physical signal.

## 2. The full Gram process is mixing under collapse

The positive transfer argument for bounded insertions gives, for fixed finite tests on disjoint time slabs with bare gaps $d,d'$ and $d'\ge L_N/2$,
\[
 |\operatorname{Cov}(f,g)|\le e^{-m_N a_N d}
 +6e^{-m_Na_N(d'-L_N/2)}(e^{2D_N}-1),\qquad |f|,|g|\le1 .
 \tag{7}
\]
Indeed $y=\operatorname{Tr}(T^{L_N/2}-P)\le e^{2D_N}-1$ and
$\|T^{d'}-P\|_1\le e^{-m_Na_N(d'-L_N/2)}y$. This improves the error term of the simpler estimate using $y$ alone. Insertions on the blocked fields can be integrated over their fresh randomness on disjoint cones before applying (7). Each slab $[s,t]$ has bare support in
$[ms-(m-1),mt+(m-1)]$ with $m=2^{N-b}$. For a fixed finite pair with a clear gap of at least three coarse steps between the slabs, $d\ge m$ and $d'\ge3L_N/4$ eventually. Thus (7) tends to zero on the diagonal. This holds in every coordinate by symmetry. It uses neither a continuous-time approximation nor positivity of the blocked measure under link reflection.

By (2), all links in a common frame on any fixed box are identity plus $O_{L^2}(B_b^{-1/2})$ using bounded plaquette fillings. Take a joint subsequential limit in law on all boxes and offsets. The limit at each level, denoted $F$, has uniformly bounded second moments and is stationary as a colored field. To justify stationarity, average bounded continuous finite tests over a common global rotation in color. This leaves expectations unchanged by gauge invariance at the root. Under translation, paths based at a different point differ by a common rotation and loop errors vanishing in probability after application to tight rescaled vectors. Averaged tests remove the common rotation. The same reasoning gives signed-permutation symmetry, including the usual oriented-face signs and base-point shifts. The field is closed, $d_2 F=0$, by first-order expansion of the framed plaquette, where $d_2$ is the next exterior derivative.

Let $\mathcal G$ be the invariantly observed sigma field generated by **all** real pairwise dot products of these colored vectors, at arbitrary sites and orientations. For each coordinate, translation by one in that direction is mixing on $\mathcal G$. In fact every two bounded continuous tests of finite Gram data are independent once translated far enough apart in that direction. Compute each test by transporting within its own finite slab, which changes the dot products by terms tending to zero in probability. Then use (7). Cylinder approximation gives mixing for bounded $\mathcal G$-measurable functions. We also have the more specific fact that the entire Gram arrays at single times $t$ and $t+n$ are independent for $|n|\ge4$, using slabs of width one, in every choice of time coordinate. Vectors in different slabs have **not** been assumed independent.

## 3. Removing all atoms

For a frequency $q$ in the four-dimensional momentum torus, form the $L^2$ vector projection
\[
 U_{I,q}=\lim_{R\to\infty}\frac{1}{|Q_R|}
   \sum_{x\in Q_R} e^{-i q\cdot x} F_I(x)
\]
on growing cubes. Its existence follows from the spectral theorem for translations, or by integrating the box multipliers against the second-moment spectral measure. It transforms under translation by $y$ by the factor $e^{iq\cdot y}$. The frequency is an atom of the trace measure precisely when some $U_{I,q}$ is nonzero in $L^2$. The inner products $U_{I,q}^* U_{J,p}$ are in $L^1(\mathcal G)$, by the limits of finite Gram sums. Mixing excludes nonconstant eigenfunctions of translations on this sigma field, including integrable ones by truncating their invariant absolute values. Therefore
\[
 U_{I,q}^* U_{J,p}=0\quad (q\ne p),\qquad
 U_{I,q}^* U_{J,q}\ \text{is deterministic}.
 \tag{8}
\]
For the first conclusion choose an axis along which the eigenvalues differ. Since there are only countably many atoms, the whole Gram matrix of the atom vectors is deterministic, block diagonal and has rank at most 3 over $\mathbb C$. There are at most three distinct frequencies with nonzero mass.

The trace measure is invariant under signed permutations. Any orbit of size at most three lies at $0$ or $\pi\mathbf1$. Indeed if absolute torus coordinates differ, their permutations give at least four points. If all agree at a value strictly between $0$ and $\pi$, sign choices give 16. At zero, a deterministic Gram matrix of the six faces invariant under signed permutations must be scalar. Reflections kill all off-diagonal entries and permutations identify the diagonal. A positive scalar would require rank six, so there is no zero atom.

The corner is a real exception to the single-level reasoning. For example take $F_{ab}(x)=(-1)^{\sum x_i}(u_b-u_a)$ with $u_i$ the four tetrahedron vertices in three-space, followed by a common uniform orthogonal color transformation. This gives a stationary closed field with all Gram data deterministic. The signed-permutation action on oriented faces preserves the law. In particular an axis reflection in a plane of a face changes its sign and shifts the base point, giving two cancelling signs at the corner.

To remove this exception use one more level. In coherent frames, any finite number of limiting steps satisfy
\[
 F_{\rm out}=A F_{\rm in}+d\eta ,
 \quad
 (A F)_{ab}(x)=
 \sum_z w_z\sum_{i,j=0}^1 F_{ab}(2x+z+i e_a+j e_b),
 \quad w_z=2^{-4-\sum |z_i|}.
 \tag{9}
\]
The sum is over the 81 shifts. For (9), inherit the frames at even vertices. The difference from a new choice of coordinate paths is negligible on each fixed box. First-order expansion of the normalized means cancels connector terms in the curl. The conditional fresh rotations in the frames, scaled by $\sqrt{B_b}$, converge to independent $N(0,\gamma^{-1}I_3)$, independently of the input, by normal coordinates on the sphere and $|M|\to1$. For infinite $\gamma$ they converge to zero in probability. The factors $\sqrt{B_b/B_{b+1}}$ tend to 1. These are the same local operations as in [the reflection calculation](reflection.md), now applied near the terminal end under (M).

In spectral variables $A$ applies a continuous mask and pushes forward by $q\mapsto2q$ modulo $2\pi$. A diffuse finite measure stays diffuse under this finite-to-one map. The corner is killed by the mask, and the noise has no atoms. Every level on the diagonal has a predecessor satisfying the same hypotheses. Thus **no level has any atom**.


## 4. The entire spectrum is a polynomial under collapse

Write $\mathsf F$ for the second-moment spectral matrix of $\mathbb E[F_I(x)\cdot F_J(0)]/3$. For each time axis let $\nu$ be the projection of its trace to the other three coordinates. The argument in Section 4 of [the logarithmic obstruction](ward.md) gives the following fact. Outside atoms of $\nu$ the conditional spectral measure along that time coordinate has a polynomial density of degree at most 3. Briefly, use finite transverse filters $X_z,Y_z$ on the two slices and average $X_zY_z^{\mathsf T}$ over transverse translations $z$. Its Hilbert–Schmidt second moment is an average of products of ordinary two-point functions by independence of the Gram arrays. In spectral variables the normalized squared box multiplier converges boundedly to the indicator of matching frequencies. A diffuse filter on either side therefore gives zero mixed coefficient at lag $|n|\ge4$. Approximation in $L^2(\nu)$ allows all filters off its atoms, proving the conditional statement. This step requires only second moments, including for the diffuse filters.

In fact $\nu$ has **no atoms**. A point of this projection would give positive mass to a coordinate line in four dimensions. Disintegrate instead along a different time axis. Over the diffuse part of that other projection the conditional densities give zero mass to the line, since each fiber meets it in at most one point. Over the countably many exceptional projection atoms the intersections are countable, which would require a four-dimensional point atom. This is impossible by Section 3. Thus all the time Fourier coefficient measures at $|n|\ge4$ vanish, in all four coordinates. The full $\mathsf F$ has a trigonometric polynomial density $Q$ supported in Fourier indices $[-3,3]^4$. This also rules out any singular continuous remainder.

Let $h_i=e^{iq_i}-1$, $s=\sum |h_i|^2$ and $D(q)v=h\wedge v$. The positive matrix $Q$ has range in $\operatorname{ran} D(q)$ for $q\ne0$ by closure. Approaching zero along each axis forces $Q(0)=0$ since the only 2-form containing each of the four axes is zero. Positivity makes all first derivatives zero there. Bounded degree and the uniform second moments bound second derivatives, so
\[
 0\le Q(q)\le C\,D(q)D(q)^* .
 \tag{10}
\]
Indeed $D D^*$ is $s$ times the projection onto the closed range at nonzero $q$. All constants are uniform in the offset. For a single color (10) follows by common rotation invariance, or with a factor of three from the trace bound.

## 5. Exact summation and loss of all input dependence

Let $n=2^\ell$. In $A^\ell d\eta$ the input white links of unit variance can be averaged first, then a coarse curl taken. For a link in direction $i$, the one-dimensional masks are
\[
 h_n(r)=(n-|r|)_+/n^2,\qquad b_n=\mathbf1_{\{0,\ldots,n-1\}}*h_n
\]
in the transverse and parallel directions respectively, with coarse stride $n$. This follows by multiplication of the triangular filters at dyadically doubled arguments and concatenation of the length-two segments. Put
\[
 H=\sum h_n^2=\frac{2n^2+1}{3n^3},\qquad
 C_n=\sum_r h_n(r)h_n(r-n)=\frac{n^2-1}{6n^3},\qquad
 B'=\sum b_n^2=\frac{11n^4+5n^2+4}{20n^3}.
\]
For the last identity multiply by $n^4$ and take the middle coefficient of $(1+x+\cdots+x^{n-1})^6$. It is
$\binom{3n+2}5-6\binom{2n+2}5+15\binom{n+2}5$.
The variance at one face per color is therefore
\[
 v(n)=4B'H^2(H-C_n)
 =\frac{22}{45n^2}+\frac{6}{5n^4}+\frac{37}{30n^6}
  +\frac{34}{45n^8}+\frac{5}{18n^{10}}+\frac{2}{45n^{12}}.
 \tag{11}
\]
There are two independent link directions in the curl. In each the squared difference of the shifted transverse mask has norm squared $2(H-C_n)$. Summing the six geometric series in (11) gives (4).

By (10), for any input $\ell$ levels back, the second moment of its contribution to a given output component is at most $C v(2^\ell)$, by applying the covariance bound to that row of the averaging operator. This goes to zero. The independent fresh terms in (9) converge in $L^2$ at each face by (11), proving (3). This also proves uniqueness of the local law in the collapse regime. The conclusion applies to **the weak limit**, without assuming that the prelimit second moments pass to the limit.

## 6. What a one-face lower bound has to beat

Even without the thermal assumption or gap collapse, every subsequential local limit under (1) and (M) has a representation
\[
 F\ \stackrel{\rm law}{=}\ Z_\gamma+X,\qquad X\ \text{independent of }Z_\gamma .
 \tag{12}
\]
Indeed iterate (9) through $\ell$ levels in the limiting hierarchy. The input contribution is tight on every finite set since the total is tight and the partial noise sums have bounded second moments. Pass to a diagonal limit as $\ell\to\infty$, preserving independence. This proves (12), without identifying the law of the surviving input $X$. At a face the exact Laplace transform is
\[
 \mathbb E e^{-t|F_p|^2}=(1+2t\sigma_\gamma^2)^{-3/2}
     \,\mathbb E\exp\!\left(-\frac{t|X_p|^2}{1+2t\sigma_\gamma^2}\right).
\]
Equality with the noise value for even one $t>0$ forces $X_p=0$ almost surely, hence $X=0$ by symmetry and countability. At $\gamma=8$ the noise value for the **three-color squared norm** is $3\sigma_\gamma^2=1.5996693867\ldots$. A positive lower bound smaller than this can hold on noise alone. For comparison, a probability $u^{-2}$ of magnitude $u$ gives second moment one but tends weakly to zero. This is why (6) needs a tail assumption.

There is a direct spectral interpretation of (5). If the strict test holds but all pairs of bounded finite Gram observables with a three-step clear separation could be made to factorize together along increasing $b,N$, the same proof starting at Section 2 would force (3). A countable determining family of cylinder tests and diagonal extraction therefore give a fixed $b$, a finite list of such pairs, and a positive lower bound on the maximum covariance for all sufficiently large $N$. When $D_N\to0$, the bare transfer argument then gives a **uniform positive spectral weight at bounded physical energy** as in Section 6 of [the logarithmic obstruction](ward.md). With the weaker thermal assumption in (2), the contradiction along an unbounded-gap subsequence still proves the uniform gap upper bound. Neither conclusion identifies a fixed-stencil continuum scalar field.

**Remaining input.** Establish (M), a neutral trace estimate and a strict excess above the exact noise law on the interacting two-loop trajectory. The Gaussian reference with a Maxwell input has such an excess. The hierarchy with only the independent accumulated noises is itself a consistent limiting recursion with bounded moments, closed curvature and finite dependence between separated slabs. Thus the limit identities alone cannot supply the excess.

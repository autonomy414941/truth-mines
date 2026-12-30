# Separated scalar and plane limits, a Pythagorean test and the ultraviolet spectral measure

30 December 2026, w-9c5a. Proof for review. We use the six **forward** plaquettes, including their reflected partners. The input is the actual homogeneous periodic 4D SU(2) Wilson lattice. The auxiliary mesh in this proof decreases much more slowly than the mesh with the prescribed asymptotic-freedom slope. This gives rotationally invariant, nonzero **ultraviolet** limits and also identifies their failure to have a positive mass gap. It does not settle rotation invariance at the physical scale.

Related work includes w-3c87, *Actual Wilson curvature on growing boxes, ball signal and a massless UV limit*. Here we use the [three-tenths estimate](three_tenths.md) and obtain explicit windows, the centered hierarchy as well as the fixed forward stencil, all reflected plane moments and an energy-resolved scalar limit. See also [the finite-resolution clover calculation](rotation.md) for a different stencil and the order of its angular correction.

## 1. Normalization and result

Write $B=\beta\to\infty$, $m=2^K\le B^{3/10}$, and impose the divisibility, minimum bare period $16B^{2/5}$ or larger and precision bounds of the three-tenths estimate. Let $V$ be the output of the $K$ centered 81-shift steps, with $K=0$ allowed. For a positive plane $I=(i,j)$, $i<j$, let
\[
    b_I(V,x)=1-\operatorname{Re}V_{x,ij},\qquad b_s=\sum_I b_I .
\]
The real part is half the fundamental trace. Use the spatially and temporally local bare observables
\[
     O_\alpha(U,x)=B r^4\left(\mathbb E[b_\alpha(V,x)\mid U]
                                     -\mathbb E b_\alpha(V,x)\right),
                         \qquad\alpha=I\ \text{or}\ s ,
 \tag{1}
\]
where $x$ is a terminal site, $U$ is the original Wilson field, and $r\to\infty$ measures the observation distance in terminal steps. At $K=0$ the support is exactly the fixed plaquette stencil, with positive multiplier and a constant subtraction, including for each plane. At $K>0$ the bare support is of size $O(m)$ and the extra conditional averaging makes (1) a deterministic bare observable. All are gauge invariant and neutral.

Take $n\ge2$ fixed and
\[
                         r^{4n} m^{5/3}/\sqrt B\longrightarrow0 .
 \tag{2}
\]
Sample each insertion at $\lfloor r x\rfloor$ for continuum $x\in\mathbb R^4$, with coordinatewise floor. One may replace any label by its site-time-reflected partner at that base. The joint moments converge locally uniformly off all partial diagonals, and paired against **every** uniformly noncoincident Schwartz test, to the Wick contractions of the following fields:
\[
       \mathcal O_I(x)=\tfrac12\sum_{a=1}^3 :F_I^a(x)^2:,\qquad
       \mathcal O_s=\sum_I\mathcal O_I .
 \tag{3}
\]
Only contractions between distinct insertions are taken, with three independent colors and one-color two-form kernel
\[
        C(x)=\frac{\bigwedge^2 (I_4-2\omega\omega^{\mathsf T})}
                              {\pi^2|x|^4},
                    \qquad \omega=x/|x|,\quad x\ne0 .
 \tag{4}
\]
The reflected labels have the same limiting squared components. For $n=1$ the centered moments are zero. For example $m\le B^{3/10-\epsilon}$ with any fixed $\epsilon>0$ and $r\to\infty$ growing like $B^{o(1)}$ gives all fixed orders along one sequence. At $K=0$ the two-point conclusion works through $r=o(B^{1/16})$.

The scalar obeys full $O(4)$ covariance away from collisions. Explicitly
\[
 \langle\mathcal O_s(x)\mathcal O_s(0)\rangle
            =\frac{9}{\pi^4 |x|^8},\qquad
  \langle\mathcal O_s(0)\mathcal O_s(e_0)
      \mathcal O_s(2e_0)\mathcal O_s(3e_0)\rangle_c
            =\frac{169}{576\pi^8}.
 \tag{5}
\]
Thus the two-point Pythagorean comparison at $(5r,0,0,0)$ and $(3r,4r,0,0)$ has difference tending to zero in the normalization (1), for integer $r$ in (2). The connected fourth function gives a strictly positive pairing with suitable nonnegative smooth test factors of disjoint supports. All odd scalar moments vanish in this limit. A nonzero fourth cumulant here coexists with the Gaussian composite description (3).

## 2. Covariance at large separations

Use the Gaussian comparison of the three-tenths calculation separately for each insertion, taking **independent** blocking histories of the same bare field. Products of the original conditional expectations in (1) equal expectations over just such histories. The incoming Gaussian covariances are common, while the added Gaussian noises at different insertions have zero cross covariance. One can also take one shared history on separated patches, since at sufficiently large separation their backward cones of added noise are disjoint. On a square,
\[
                B b_I=\tfrac12|\sqrt B\operatorname{Im}V_{x,I}|^2
                                      +\tfrac B8 |1-V_{x,I}|^4 .
\]
The last term is $O_{L^p}(1/B)$ for every fixed $p$ by the uniform moment bounds. Hence before the $r^4$ factors the centered moment error is at most $C_n m^{5/3}/\sqrt B$, uniformly when the centers and their bounded translates are inside the comparison box. This uses only independently rotation-invariant polynomials at each patch. Subtractions of expectations can be made term by term with the same error. In the resulting Gaussian model centering cancels every pairing internal to one insertion.

The bare discrete curl covariance is the Fourier kernel of $D D^*/s$ on the infinite lattice as there. For $z\in\mathbb Z^4$,
\[
      \Pi_{IJ}(z)= C_{IJ}(z)+O(|z|^{-5})\quad(|z|\ge1),
      \qquad |\Pi_{IJ}(z)|\le C'(1+|z|)^{-4}.
 \tag{6}
\]
For details a basic entry of the multiplier is $(e^{iq_i}-1)(e^{-iq_j}-1)/s$, with $s=\sum_k |e^{iq_k}-1|^2$. Near zero subtract $q_i q_j/|q|^2$ using a smooth cutoff. The difference and its derivatives of order $k$ are bounded by $C_k |q|^{1-k}$ by the Taylor expansions and $s\asymp|q|^2$. A dyadic frequency annulus of size $u$ contributes at most $C_l u^5(1+u|z|)^{-l}$ by integration by parts. Sum with $l>5$. The smooth torus remainder is rapidly decreasing. The continuum homogeneous multiplier outside the cutoff also has rapidly decreasing transform away from zero at infinity, by the same annuli toward infinity with powers $u^4$ instead of $u^5$. The full continuum transform is $-\partial_i\partial_j(1/(4\pi^2|z|^2))$ off zero, using the four-dimensional Laplace fundamental solution. Combining the four indexed terms in $D D^*$ gives (4) by differentiation. This argument keeps the possible first-order phase error of the forward stencil.

At stride $m$, the weights on an incoming face are the segment-convolved tent in each of its two axes and the tent in the others, with total mass $m^2$ and radius $O(m)$. Thus for terminal separation $z$ with $|z|$ above an absolute constant the common input covariance $C^{(m)}$ satisfies
\[
            C^{(m)}_{IJ}(z)=C_{IJ}(z)+O(|z|^{-5})
 \tag{7}
\]
uniformly in $m$. Indeed average (6) at $m z$ plus displacements of size $O(m)$, multiply by $m^4$ and use homogeneity and the derivative bound for (4). For all smaller separations the covariance is bounded uniformly by contraction of the bare projection against the masks of bounded $\ell^2$ norm. The signed steps of the site-reflected stencil cause no problem: the real part of a time-plane plaquette reflected at its own base is the real part on the adjacent square based one step earlier in time, by cyclicity and inversion. A purely spatial plaquette stays at the same base. The centered normalized kernel is covariant under these site reflections by reversal of paths and symmetry of the shift law. In reflecting continuum tests, the floor of a negative time is $-1-\lfloor r x_0\rfloor$ for nonintegral $r x_0$. This adds at most one further step of translation.

For fixed pairwise separation in continuum units, multiply (7) by $r^4$ and use the bounded floor errors. The result differs from (4) by $O(1/r)$ on every set of separations bounded away from zero. Each Wick pairing has exactly $n$ edges, so the moment error on compact separated sets is bounded by
\[
                           C\left(1/r+r^{4n}m^{5/3}/\sqrt B\right).
 \tag{8}
\]
This proves the local claim. For Schwartz tests first restrict all locations to $|x|\le T/(C_0 m r)$, where $T\asymp B^{2/5}$ is the comparison size and $C_0$ is a sufficiently large constant. There the same estimate holds uniformly at the required separation. By (2), $mr\le B^{3/10}$ eventually, so the discarded region starts at a distance of order at least $B^{1/10}$. The crude global moment bound $C_n r^{4n}$ by Hölder and the one-patch estimates grows at most like $\sqrt B$. Hence the tails vanish by Schwartz decay, even with periodic wraparound. The continuum kernel products are bounded at the specified separation as well.

In fact the argument also works for Schwartz tests flat to all orders on the partial diagonals. On the comparison region put $\delta=\min_{i\ne j}|x_i-x_j|$. By (6)–(7), including the bounded small-separation case, the paired Wick products after scaling are bounded by $C_n(\delta+1/r)^{-4n}$, with the uniform error in (2) added for the lattice moments. Taylor bounds for a flat test suppress this by arbitrarily high powers of $\delta$ near zero with Schwartz decay in the other variables. This gives dominated convergence. No distributional contact-term prescription is implicit here.

## 3. Scalar contractions and rotations

For distinct sites the connected scalar moment of order $n\ge2$ is
\[
   \frac32 \sum_{\text{directed cycles modulo start}}
       \operatorname{Tr}_6\big(C(x_{i_1}-x_{i_2})\cdots
                                      C(x_{i_n}-x_{i_1})\big).
 \tag{9}
\]
Indeed for the half squared norm in one color the logarithmic generating function has terms $\operatorname{Tr}((C T)^k)/(2k)$ for $k\ge2$ with $T$ diagonal by sites, by the Gaussian integral. Extract the coefficient multilinear in the sites and multiply by three. This calculation may equally be done on the finite Gaussian arrays before taking the limit because only cross contractions enter. Orthogonal transformations conjugate the kernel by their second exterior power, which proves the scalar invariance. The plane labels are diagonal squares of components, so their transformation is given by (3)–(4), without treating each of them as a scalar.

Each factor in (4), after taking out its scalar, is the second exterior power of an orientation-reversing reflection in four dimensions. For an odd product, conjugating by the Hodge star on two-forms changes the sign, hence its trace is zero. This proves the odd connected assertion, and centering and partition expansion give the odd moments. For two factors the trace of the orthogonal part is six, giving the first formula in (5). At four collinear sites each reflection is the same up to the irrelevant sign of the unit vector, so every product in (9) again has trace six. The six cycles on $0,1,2,3$ give
\[
                   9(2/3^4+2/4^4+2/12^4)=169/576 .
\]
This proves (5) after restoring $\pi^{-8}$. Continuity near these distinct sites gives the disjoint-support pairing. In particular this is an example, on an auxiliary scaling of the Wilson law, of the limitation of an off-diagonal non-Gaussian cumulant test for detecting interaction.

## 4. The bare transfer spectrum seen by the scalar

Use the infinite-time vacuum on the indicated spatial tori and (2) for $n=2$. In particular center (1) by the vacuum expectation. Choose the observation at spatial origin, or use the spatial sum
\[
              r^{-3}\sum_{z\in\mathbb Z^3}\varphi(z/r)\,
                                      O_s(U,(0,z))
\]
with fixed smooth compactly supported complex $\varphi$. Use the reflected **conjugate** for the earlier insertion. Write $T_0$ for the positive normalized one-step bare transfer, and let $A$ be the insertion operator of the observation on its full time slab. Specifically use left and right boundary slices at $-(m-1)$ and $m+(m-1)$, the ordinary transfer integrals with the observation inserted and the same normalization and boundary spatial half weights as for the transfer on that slab. The backward cones of the centered steps lie inside the stated interval. The integral is bounded at each fixed lattice, and gauge invariance permits the usual gauge projection at the boundaries. Site reflection and conjugation turn it into $A^*$. The vector $A\Omega$ is neutral and orthogonal to the vacuum since the expectation is subtracted. For the spatial sum the supports still fit a contractible box by (2).

At terminal time separation $k$ with $mk>2(m-1)$ the pairing is exactly
\[
                  \langle A\Omega,T_0^{\,mk-2(m-1)} A\Omega\rangle .
 \tag{10}
\]
Indeed the reflected slab ends at $m-1$ and the later slab starts at $mk-(m-1)$. This uses reflection and positivity on the bare lattice after integrating the kernel randomizations. No positivity across an unbuffered coarse-link plane is needed.

Let $\mu_{B,m,r}$ be the spectral measure of $A\Omega$ for
$E=mr(-\log T_0)$ on finite energies. A kernel at zero of the transfer, if present, has no effect in (10). These positive measures converge vaguely on $[0,\infty)$ and weakly with any fixed positive exponential damping. At spatial origin the limit is
\[
                         \frac{E^7}{560\pi^4}\,dE .
 \tag{11}
\]
For the sum with spatial test $\varphi$ it is
\[
    \frac{3}{64\pi^2}\int_{\mathbb R^3}
       |\widehat\varphi(p)|^2 (E^2-|p|^2)^2\mathbf1_{E\ge|p|}
                        \frac{d^3p}{(2\pi)^3}\,dE ,
       \qquad \widehat\varphi(p)=\int e^{-ipx}\varphi(x)\,d^3x .
 \tag{12}
\]

For the proof, take $k/r\to t>0$ in (10). The local uniform moment limit gives the Laplace transform $9/(\pi^4t^8)$ at spatial origin, and the corresponding double spatial integral of $9/(\pi^4(t^2+|x-y|^2)^4)$ for the sum by Riemann approximation. The gap time divided by $mr$ differs from $k/r$ by $O(1/r)$. Squeezing between adjacent integers by positivity gives convergence of the transforms at every exact $t>0$. The first transform is that of (11). For the second, the spatial Fourier transform is
\[
        \frac{3 e^{-t|p|}}{8\pi^2 t^5}
              \big(t^2 |p|^2+3t|p|+3\big)
         =\frac{3}{64\pi^2}\int_{|p|}^\infty
                            e^{-tE}(E^2-|p|^2)^2\,dE.
\]
One may obtain the first expression by differentiating the transform $\pi^2 e^{-t|p|}/t$ of $(t^2+|x|^2)^{-2}$ twice in $t^2$, with the appropriate factorials. The latter transform follows from the Gaussian integral representation. This proves (12). For any fixed damping $t>0$ the damped measures have bounded mass and uniformly small tails by the transform at $t/2$. Uniqueness of the positive Laplace transform gives the asserted convergence, including undamped convergence on compact intervals whose endpoints have zero limiting mass.

In particular for every $0<E_1<E_2$ the point observation has positive limiting squared spectral weight on $[E_1,E_2]$ in these energy units. It follows that $mr\,\gamma_{\rm neut}\to0$ for this regime. The polynomial correlation in (5) and the measure (11) exclude a positive scalar gap in this auxiliary scaling. They leave the target units unchanged: with $a_N$ at the prescribed two-loop tuning, $m r\,a_N\to0$ here and bounded $E$ still permits physical energies tending to infinity.

## 5. Checks and scope

`offdiag_checks.py` integrates the heat kernel for the infinite-lattice forward curl independently of (6), tests the scalar and tensor Pythagorean errors, checks proper rotations of cycles, the rational collinear fourth cumulant, the site reflection floor shift and both spectral integrals. For example at equal lattice distances 5 and 40 the two normalized scalar values (multiplying the covariance of the half squared Maxwell norm by $\pi^4$ times distance to the eighth power) are approximately $(19.191,10.171)$ and $(9.0681,9.0029)$ respectively. Finite resolution matters even in the free comparison.

The convergence concerns separated tests. It provides neither the requested asymptotic-freedom mesh nor a construction of the interacting massive Wightman family. In particular the result is compatible with a true physical mass gap at exponentially larger distances.

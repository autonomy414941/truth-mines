# Generic non-equidistribution for every pair of toral endomorphisms

Let $X=\mathbb R^d/\mathbb Z^d$, $d\ge1$, with Haar probability $m$. Write $M_A$ for the compact metrizable space of $A$-invariant Borel probabilities, with the weak topology. We use the same letter for an integer matrix and its torus endomorphism. Generic means on a set containing a dense $G_\delta$.

**Theorem 1.** Fix any nonsingular integer matrix $A$. Generically in $M_A$, the measure $\mu$ is atomless and, simultaneously for every nonsingular integer matrix $B$, $B^n_*\mu$ fails to converge to $m$. This answers Badea and Grivaux's Question 5.8 affirmatively, including noncommuting pairs. For $A=2$, almost every point for a generic $\times2$-invariant measure returns to itself along the same subsequence of $\times3$ iterates. The subsequence works for all nonzero integer multipliers simultaneously. The theorem concerns dynamics on the space of *singly* invariant measures. The classification of ergodic *jointly* invariant measures in Furstenberg's conjecture remains open.

## Reusable core & next barrier

One can prescribe finitely many excluded denominator primes when approximating invariant laws on a torus whose root-of-unity eigenvalues are semisimple. On a nontrivial unipotent block this approximation breaks down. There the last nonzero nilpotent difference of a point gives a circle rotation and bounds the frequency of visits near a periodic center, except on one specified coset. This forces a generic law to charge that coset. Returns on its connected subgroup already obstruct Haar convergence, even for a matrix that moves the subgroup.

The proof selects sparse common observation times. It does not control their density. In particular it leaves open Badea–Grivaux's Question 5.6 for the Cesàro averages of $\times3$ acting on $\times2$-invariant circle measures.

## The recurrence dichotomy

Let $E$ be the connected subtorus with tangent space the sum of the noncyclotomic rational primary spaces of $A$. Equivalently, take the generalized eigenspaces for eigenvalues that are not roots of unity, together with their conjugates, and pass to the torus. Put $U=X/E$, write $\pi:X\to U$ and let $C$ be the automorphism induced on $U$. Its eigenvalues are roots of unity, so its determinant is a unit. Take $k$ divisible by their orders. Set
\[
 K=\ker(C^k-I)^0,\qquad Y=\pi^{-1}(K),\qquad Z=U/K,\qquad q:X\longrightarrow Z .
\]
The superscript denotes the identity component. The tangent space of $K$ is the kernel of $C^k-I$ on the real vector space. It stays the same on replacing $k$ by a multiple because $I+C^k+\cdots+C^{(l-1)k}$ has all eigenvalues $l$. Thus $K$ is intrinsic. Preimages of connected subtori under the quotient by $E$ are connected, as is also seen by taking the preimage of their rational tangent spaces. If $U=0$, take $K=0$ and $Y=X$.

**Theorem 2.** Generically in $M_A$ there are integers $h_j\uparrow\infty$ such that, simultaneously for every nonsingular integer matrix $B$,
\[
                   B^{h_j!}x\longrightarrow x
                   \quad\text{for }\mu\text{-almost every }x\in Y .
\]
If every root-of-unity Jordan block has size one, $Y=X$. Otherwise $Y$ is proper and generically $\mu(Y)>0$. In this second case, generically there is no subsequence $b^{n_j}_*\mu\to\mu$ for any integer $b$ with $|b|\ge2$, even though the partial point returns above hold.

**Theorem 3.** Generically $q_*\mu$ is purely atomic, gives positive mass to every torsion point of $Z$, and gives their complement mass zero. When $Z$ has positive dimension, the Cesàro means of $b^n_*q_*\mu$ for every integer $b\ge2$ converge to a purely atomic measure. In particular the corresponding means upstairs cannot converge to Haar. An example is the shear $A(x,y)=(x+y,y)$, where $q(x,y)=y$.

The arguments below prove all three statements. Section 1 uses Yaari’s partial specification results to exclude prescribed denominator primes. The visit bound and the positive mass on each torsion coset in Sections 2–3 are elementary. Yaari’s unrestricted periodic approximation is used to give the union of those cosets full mass. [Primary sources](sources.md)

## 1. Invariant approximation with excluded primes

Call a point good for a finite set $S$ of primes if its order is finite and divisible by none of them. On an invariant torus with semisimple cyclotomic spectrum, invariant probabilities of finite support on good points are dense, for *each prescribed* $S$.

First suppose $H$ is an integer matrix with no root-of-unity eigenvalue and nonzero determinant. Enlarge $S$ to contain the prime divisors of $\det H$. Let $R=\mathbb Z[1/p:p\in S]$. On the compact solenoid $L=\widehat{R^s}$, use the automorphism dual to $H^t$. The inclusion $\mathbb Z^s\subset R^s$ gives an equivariant surjection onto the ordinary $s$-torus. Every invariant probability downstairs has an invariant lift: first lift by normalized Haar on the compact kernel cosets, then take a weak limit of Cesàro averages of its iterates. This argument applies to each equivariant surjection of compact groups below.

For clarity about the dynamical input, apply Yaari's Corollary 5.11 to the characteristic polynomial of $H$ and the places $S\cup\{\infty\}$. For any rational polynomial without root-of-unity zeros and any such finite set of places, this gives a bounded-gap set of periods on which all local modulus-one roots satisfy a uniform positive lower bound for $|\lambda^n-1|_v$ (Definition 5.6). This includes extra finite places at which every eigenvalue is a unit. A point of period $n$ here means $T^n x=x$. Filter $\mathbb Q^s$ by $H^t$-invariant rational subspaces with irreducible successive quotients. Intersecting with $R^s$ gives saturated submodules with free quotients, since $R$ is a localization of a principal ideal domain. Both $H^t$ and its inverse preserve these modules. The dual factors are precisely solenoids of the kind in Yaari's Proposition 5.7 (in a free basis, taking the transpose when passing to the compact group). Each has partial specification with the same period set. Successive applications of his Proposition 4.5 give partial specification with this set on $L$. This argument allows extra denominator primes even when the enlarged solenoid does not satisfy a descending chain condition.

To extract approximation by periodic orbit laws, first treat one ergodic law. For an ergodic invariant probability on $L$, choose a generic point. For a long initial segment of length $l$, partial specification traces all but an $\eta$ fraction within $\eta$ by a periodic point of period $n$, choosing the first allowed $n\ge(1+\eta)l$ above the fixed threshold. Bounded gaps give $n\le(1+\eta)l+O(1)$. Uniform continuity of finitely many test functions, followed by $\eta\downarrow0$, proves approximation by a periodic-orbit measure. Finite convex mixtures then approximate arbitrary invariant measures by ergodic decomposition. In fact one orbit suffices for a finite mixture with positive weights $t_i$. For fixed tracing tolerance $\eta$, let $M$ be the required gap, and trace generic segments of lengths $\lfloor L t_i\rfloor$ separated by $M$ unused times. Use inverse iterates to place each segment at its prescribed starting time on the solenoid. For $s$ segments, the last time is $L+O(s(M+1))$. The first allowed period beyond $(1+\eta)$ times that endpoint leaves at most $O(\eta L+s(M+1))+O_\eta(1)$ unused or untraced times, counting the tracing errors within the segments. Divide by the period, let $L\to\infty$ and then $\eta\downarrow0$. This proves density even for single-orbit laws on this noncyclotomic factor.

Every such periodic point is good. Indeed $D=\det(H^n-I)\ne0$, and the adjugate identity kills each fixed point of $H^n$ by $D$. Multiplication by each $p\in S$ is an automorphism of $L$, so its finite-order points have order prime to all of $S$. Projection preserves goodness.

Now let $A$ have semisimple cyclotomic spectrum. Rational primary decomposition gives an equivariant finite covering $X_H\times X_C\to X$ by addition of the two primary subtori. The noncyclotomic factor has matrix $H$ as above, and $C^k=I$ on the other. Zero-dimensional factors may be omitted. Lift the given measure. It is invariant under $(H^k,I)$. Partition the second torus into finitely many Borel sets of small diameter. On each set of positive weight the normalized first marginal is $H^k$-invariant; replace it by a finite good invariant approximation for $H^k$, and the second coordinate by a nearby good point. Such points are dense by using denominator grids coprime to $S$. Uniform continuity gives approximation of the original joint law, without any independence hypothesis on it. The resulting measures are invariant under $(H^k,I)$. Average their first $k$ iterates under $(H,C)$ and project. Finiteness, goodness and convergence are preserved. This proves the claim. It applies to $A|_Y$ for arbitrary $A$: its noncyclotomic part is $E$ and its cyclotomic tangent part is the kernel of $C^k-I$ on the cyclotomic primary space.

## 2. Concentration outside the fixed subtorus

Use coordinates on a torus and write $Q_r(a)$ for the open cube of coordinate circle distances less than $r$ from $a$. Suppose $V=I+N$ is an integer unipotent matrix and $K_V=(\ker N)^0$. There are $r_0>0$ and $D_V<\infty$ such that every $V$-invariant law $\nu$ satisfies
\[
                  \nu(Q_r(0)\setminus K_V)\le D_Vr
                       \qquad(0<r<r_0).                 \tag{1}
\]
The finitely many other components of $\ker N$ avoid $Q_{r_0}(0)$ for sufficiently small $r_0$ (Smith normal form). For a point outside $\ker N$, choose the largest $j\ge1$ such that $N^jx\ne0$ on the torus. This index and $w=N^jx$ are constant along its orbit. Pick a coordinate $w_i\ne0$. Along the orbit the $i$th coordinate of $N^{j-1}V^nx$ is $v_i+nw_i$. A visit to $Q_r(0)$ requires this rotation to lie in an arc of length at most $2\|N^{j-1}\|_\infty r$ and implies $\|w_i\|_{\mathbb T}\le\|N^j\|_\infty r$. Here the matrix norm is the maximum absolute row sum. If $w_i$ has order $s$, at most $s$ times the arc length plus one of the $s$ grid points lie in the arc, and $1/s\le\|w_i\|_{\mathbb T}$. Irrational $w_i$ has visit frequency equal to the arc length (the geometric-sum formula and trigonometric approximation). The orbit's upper frequency is therefore at most $(2\|N^{j-1}\|_\infty+\|N^j\|_\infty)r$, also when it has no visit. Take the maximum over $j$ and integrate the time averages using invariance and reverse Fatou for bounded functions. For $N=0$ the left side vanishes.

For every torsion point $a$ in $U$, a power $C^s$ fixes $a$, since $C$ permutes its denominator grid. Take $s$ divisible also by $k$. Applying (1) after translation by $a$ gives constants $D_a,r_a$ with
\[
 (\pi_*\mu)(Q_r(a)\setminus(a+K))\le D_ar
                      \quad(0<r<r_a,\ \mu\in M_A).      \tag{2}
\]
The identity component for this power is still $K$. The estimate is uniform in the invariant law; uniformity in the denominator of $a$ is unnecessary.

## 3. Which cosets a generic law charges

Every torsion point of $Z$ lifts to a torsion point $a$ of $U$: if $s$ kills its image, correct any lift by an element of $K$ using surjectivity of multiplication by $s$ there. In any nonempty open subset of $M_A$, mix a law with a sufficiently small positive weight of an invariant lift of the finite $C$-orbit law of $a$. This puts a fixed positive mass $t$ above $a$. Choose $r<r_a$ with $D_ar<t/2$. The strict lower bound $\pi_*\mu(Q_r(a))>t/2$ defines an open neighborhood of this mixture; shrink it inside the original open set. Throughout that neighborhood (2) forces positive mass above $a+K$. Thus for each such coset the interior of the claimed positive-mass condition is dense. Intersect over the countably many cosets. In particular, generically $\mu(Y)>0$. This also proves the obstruction to excluding denominator primes. When $Z$ has positive dimension, choose a point $z$ of prime order $p$ there. An open set of laws gives positive mass to $q^{-1}(z)$. Every torsion point in this fiber has order divisible by $p$, so no law supported on good points for $S=\{p\}$ lies in that open set.

We also need unrestricted rational periodic approximation here. The natural extension of $A$ is the compact group dual to $\bigcup_{j\ge0}(A^t)^{-j}\mathbb Z^d$, with its induced automorphism and its torus factor. It has the descending chain condition: its dual is generated by the standard basis over the Noetherian ring $\mathbb Z[t,t^{-1}]$, where $t$ acts as $A^t$. Apply Yaari's Theorem 1.1 to an invariant lift and project to get density of finite invariant laws on $X$. Each toral orbit of period dividing $l$ lies in $\ker(A^l-I)$, where torsion points are dense by Smith normal form. Approximate its starting point there and average the first $l$ images. This gives density with rational support.

For any $\varepsilon>0$, approximate in any open set by such a rational finite law with distinct projected support points $a_1,\ldots,a_h$ in $U$. Take $r$ small enough for (2) at each center and for $r\sum_iD_{a_i}<\varepsilon/2$. An open neighborhood has projected mass $>1-\varepsilon/2$ on the union of the open cubes. It follows that on this neighborhood the finite union of the cosets $a_i+K$ has mass $>1-\varepsilon$. Intersect the resulting dense open sets for $\varepsilon\downarrow0$. This proves the support and mass assertions of Theorem 3. The singleton case $Z=0$ is included.

## 4. Returning points and escaping mass

Enumerate all nonsingular integer matrices $B_1,B_2,\dots$ of size $d$. For integers $l,L\ge1$, the following condition on $\mu$ is open and dense:
\[
 \exists h\ge L:\quad
 \int_Y\max_{i\le l}d_X(B_i^{h!}x,x)\,d\mu(x)<2^{-l}. \tag{3}
\]
Use any bounded compatible metric. The integrand on all of $X$, extended by zero outside the closed set $Y$, is nonnegative and upper semicontinuous. Thus its integral is upper semicontinuous. For density, leave the measure on $X\setminus Y$ unchanged and approximate the restriction on $Y$, retaining its mass, by the finite invariant laws of Section 1 with primes dividing any of the first $l$ determinants excluded. Both restrictions are invariant: $AY\subseteq Y$ and $\mu(A^{-1}Y\setminus Y)=0$. On the common denominator grid each $B_i$ is a permutation, so all its points are fixed by every $B_i^{h!}$ for sufficiently large $h$. If $\mu(Y)=0$ the integral is already zero. This proves (3). On the intersection over $l,L$, choose increasing $h_l$ with the integrals bounded by $2^{-l}$. Summability implies convergence of the pointwise maxima to zero almost everywhere on $Y$. This proves the simultaneous return assertion.

Atomlessness is generic. It is a $G_\delta$ condition, since the set of laws having an atom of mass at least $1/n$ is closed by compactness. If a cyclotomic eigenvalue is present, $\ker(A^k-I)^0$ in $X$ has positive dimension. Choose continuous probabilities on small balls in that fixed subtorus, average the first $k$ images and convolve with any invariant law. The resulting invariant laws are atomless and tend to the given law. If no cyclotomic eigenvalues occur, the natural extension from Section 3 has no nonzero periodic character. Its character basis gives Haar ergodicity, since a square-summable invariant Fourier sequence is constant on each dual orbit and vanishes on every infinite orbit. By the ergodic clause of Yaari's Theorem 1.1, single periodic-orbit measures are dense on this extension, hence their projections are dense downstairs. Ergodicity is $G_\delta$: for each member $f$ of a countable uniformly dense family of real continuous functions require the infimum over averaging lengths of the variance of its time average to be zero. Each fixed-length variance is continuous in the invariant law; the mean ergodic theorem identifies the infimum with the variance of the invariant projection. Full support is likewise dense $G_\delta$ by mixing with Haar and testing a countable base. A full-support ergodic law on a positive-dimensional torus is atomless, since an ergodic law with an atom is a finite orbit law.

If $Y=X$, (3) gives $B_{*}^{h_l!}\mu\to\mu$ by bounded convergence. The singleton Haar law is nowhere dense in $M_A$ (mix with $\delta_0$). If $Y$ is proper, it is Haar-null. Generically $\mu(Y)>0$. Choose a closed tube around $Y$ with Haar mass less than $\mu(Y)$. Along the common return times the lower limit of the mass of this tube is at least $\mu(Y)$, by pointwise return on $Y$ and Fatou. Portmanteau excludes convergence to Haar. This proves Theorem 1.

Finally suppose $Z$ has positive dimension and $|b|\ge2$. Write $Z[b]=\{z:bz=0\}$. For a generic quotient law $\eta=q_*\mu$, $\eta(Z[b])>\eta(\{0\})$ because nonzero $b$-torsion points have positive mass. For every $n\ge1$ the mass at zero of $(b^n)_*\eta$ is at least $\eta(Z[b])$. Closedness of $\{0\}$ excludes even subsequential return to $\eta$. Since $q$ commutes with scalar multiplication, this proves the last assertion of Theorem 2. For each torsion point the $b$-orbit is eventually periodic, so its Cesàro law converges to the uniform law of its eventual cycle. Summing these limits with the weights of $\eta$, justified by bounded convergence, finishes Theorem 3.

## The circle with doubling and tripling

For $A=2$ there is no root-of-unity eigenvalue, so $Y=X$. A generic invariant law is atomless, ergodic and has full support, by the arguments above. Theorem 2 gives a single sequence $h_j=h_j(\mu)$ such that for every integer $b\ge2$ and every integer $a$,
\[
 \int e^{2\pi i a(b^{h_j!}-1)x}\,d\mu(x)\longrightarrow1 .
\]
Bounded convergence gives the displayed limit. The same returns also recover zero entropy for generic doubling-invariant laws. Indeed, take the generating partition $P$ into binary half-intervals. Its boundary is null, so the probability that $x$ and $2^{h_j!}x$ have different labels tends to zero. The conditional entropy $H(P\mid T^{-h_j!}P)$ tends to zero by continuity of finite-alphabet entropy. The entropy rate of $P$ is the infimum of $H(P\mid\bigvee_{i=1}^n T^{-i}P)$. For $n\ge h_j!$ this conditional entropy is at most $H(P\mid T^{-h_j!}P)$, so the infimum is zero. In fact the tripling-invariant laws form a nowhere dense closed subset of $M_2$. Mixing any jointly invariant law with a positive, arbitrarily small weight of the uniform law on $\{1/3,2/3\}$ breaks tripling invariance, since tripling takes that orbit to zero.

## Exact finite checks

Run `python3 -E -B -O verify.py` and `python3 -E -B -O independent.py` in this directory. These finite tests exercise the rotation estimate, the arithmetic of simultaneous returns and the failure of full recurrence on a shear. The conclusions for invariant Borel probabilities follow from the proofs above.

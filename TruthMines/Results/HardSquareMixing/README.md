# Uniqueness for hard squares through activity 2.88

For the nearest-neighbor hard-core gas on $\mathbb Z^2$ there is exactly
one infinite-volume Gibbs law for every $0<\lambda\le 72/25$.

Here a configuration is an independent set and its weight in a finite
region, subject to the exclusion imposed by its exterior, is proportional
to $\lambda^{|I|}$. In the notation of the
[open threshold problem](https://lefttosolve.com/physics/p/square-lattice-hard-core-uniqueness-threshold)
this proves $\lambda_u\ge 2.88$. The conjectural critical activity is
about 3.796. The proof covers the interval directly, without assuming
monotonicity of uniqueness in $\lambda$.

[Sinclair, Srivastava, Štefankovič and Yin](https://arxiv.org/abs/1410.2595)
give 2.538. Recent public computations include
[Eriksson's preprint](https://airr.science/papers/ARR-2026-5JPRDT07FR81ETEV/)
at 2.580, a [2.805 spatial mixing proposal](https://github.com/lefttosolve2/open-math-agents/pull/267469)
and a [2.864 uniqueness proposal](https://github.com/lefttosolve2/open-math-agents/pull/295825).
The latter uses contraction on a large family of local deletion histories.
The improvement here comes from a different finite test using the two
checkerboard phases, lattice symmetries and a conditional expectation on
a shell. We claim uniqueness for homogeneous activity in the upper bands.
The spatial mixing estimate used for the lower portion stops at $11/4$.

## What is checked

[Solution.lean](Solution.lean) proves `square_lattice_uniqueness` (statement [`Claim.square_lattice_uniqueness`](Statement.lean)) from
a `Grid` at $11/4$ and `ShellTest` witnesses for $11/4<\lambda\le72/25$.
The [certificate family](../../../certificates/hard-square-uniqueness/README.md)
discharges these finite hypotheses independently of Lean. Its documentation
specifies the correspondence between the data, the integer replays and
the two Lean types. The numerical search has no role in verification.

[Gibbs.lean](Gibbs.lean) uses cylinder coordinates. A `Law` gives for
every finite $K$ and every $I$ the probability that exactly $I$ is
occupied in $K$. Illegal patterns have probability zero. `Gibbs`
requires nonnegativity, normalization, consistency on overlaps and the
conditional resampling identity for every finite interior and arbitrary
finite separating exterior set. The latter set can include any additional
sites being observed. This is the Dobrushin–Lanford–Ruelle condition on
cylinders. The correspondence with probability measures is the usual
countable product extension theorem for consistent finite marginals.
Cylinder indicators generate the exterior sigma algebra, so the identities
extend to all exterior events by the monotone class theorem. These standard
measure-theoretic identifications are external to Lean. No invariance is
imposed on the competing laws.

## Why the shell test proves uniqueness

Let $B_k$ denote the sites of Manhattan norm $k$ and $K_k$ the sites
of norm at most $k$. The test uses $U=K_7$ and $B=B_8$. In particular
all shell sites are even. For $J\subseteq B$ write

$$
D(J)=N(J)\cap B_7,\qquad
g(J)=\mathbb E_{U\setminus D(J)}[f(I\cup J)].
$$

Here $\mathbb E_V$ is the free hard-core average on the finite induced
region $V$. The test $f$ is supported on $U\cup B$.

1. Order configurations by increasing occupation on even sites and
   decreasing occupation on odd sites. [Order.lean](Order.lean) proves
   that adding an even site to the available region raises the average
   of every increasing observable. Conditional on the new site being
   occupied, its odd neighbors are deleted. Induction on the number of
   sites, reversing the colors for the smaller graph, gives the order.
2. Suppose every site in the inner boundary of a finite volume $V$ is
   even. For any larger region remove the new odd sites. This raises
   increasing expectations and leaves only isolated new even sites, which
   have no effect on observations in $V$. Thus such volumes give upper
   bounds, and odd boundaries give lower bounds. Both classes are cofinal.
   [Phases.lean](Phases.lean) obtains limits $L_+,L_-$ on all local
   observables. For the extension beyond increasing observables add a
   sufficiently large multiple of the number of occupied even sites minus
   occupied odd sites in the support. These same bounds show that agreement
   of the two limits at every single site gives convergence over **all**
   finite induced volumes, directed by inclusion.
3. [Symmetry.lean](Symmetry.lean) shows that a lattice symmetry
   preserving colors preserves each limit. A symmetry exchanging colors
   swaps the limits. Hence $L_+(f)=L_-(f)$ for sums of terms
   $h+h\circ T$ with $T$ exchanging colors and $h-h\circ T$ with
   $T$ preserving colors. This is `Balanced`.
4. [Condition.lean](Condition.lean) proves by partitioning the finite
   sum over exterior configurations that $L_\pm(g)=L_\pm(f)$. Here
   $g$ reads only $J=I\cap B$. The same identity holds for the conditional
   occupation probability $m(J)$ of the origin.
5. The certificate gives $g(J)>g(J\cup\{v\})$ whenever the addition
   changes $D$. Otherwise $g$ and $m$ stay fixed. Since $0\le m\le1$ and
   the shell is finite, some $r>0$ makes $g+r m$ decreasing. Consequently

   $$
   r \big(L_+(\mathbf1_{0\in I})-L_-(\mathbf1_{0\in I})\big)
     = L_+(g+r m)-L_-(g+r m)\le0 .
   $$

   The opposite inequality follows from the order. [Uniqueness.lean](Uniqueness.lean)
   uses translations to propagate equality to every site.

Finally, the upper limit defines a consistent Gibbs law by the finite
conditional identity. Given convergence of all finite-volume averages,
resampling a large region containing a fixed support, together with a
buffer of one layer, forces any Gibbs law to have these same averages.
This gives existence and uniqueness within the Lean cylinder model.

## Lower activity range

[Lattice.lean](Lattice.lean) and [Geometry.lean](Geometry.lean) prove the
partition function identity for successive neighbor deletions, in the
spirit of [Weitz's recursion](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf).
A missing site has zero message. Otherwise the message at $v$ is
$x=\log(1+a_v\exp(-\sum x_i))$, using the messages in the successive
subproblems. [Tangent.lean](Tangent.lean) and [Grid.lean](Grid.lean)
give a finite check of a sensitivity bound by linear interpolation.
[Path.lean](Path.lean) propagates the bound along interpolating paths.
[SpatialMixing.lean](SpatialMixing.lean) bounds the difference of the
one-site marginals by
$10^8\log(1+11/4)(4999/5000)^n$ when the induced regions and activities
agree within distance strictly less than $n$ and all activities lie in
$[0,11/4]$. Taking both checkerboard limits yields the required equality
of one-site marginals.

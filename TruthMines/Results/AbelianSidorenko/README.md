# Sidorenko's inequality fails on abelian Cayley graphs

[`exists_simple_graph`](Solution.lean) (specified in [Statement.lean](Statement.lean)) gives a finite abelian group $G$,
a set $S=-S\subseteq G\setminus\{0\}$, and the simple graph $C$ in which
$x$ and $y$ are adjacent exactly when $x-y\in S$, with

$$
t(H,C) < t(K_2,C)^{|E(H)|}.
$$

Here $H$ is the [incidence graph](Statement.lean) of 22 specified
triples on 13 points. The proof checks $|E(H)|=66$. The density on the
left counts **all** homomorphisms, divided by $|G|^{35}$. The edge
density is $2|E(C)|/|G|^2=|S|/|G|$.
[`exists_abelian_cayley_counterexample`](Solution.lean) states the
same deficit as an explicit sum of products of membership indicators.
The proof is existential and gives no small numerical witness.

## The host restriction

The [general counterexample](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026/paper.pdf)
uses this same $H$. Its [list of triples](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/Sidorenko/Basic.lean#L7-L11)
is reproduced in `faces`. Section 3.4 assigns scores to vertex types and pairs
of types. A Cayley kernel must use one rule depending only on the group
difference, with vertices sampled uniformly. In particular every vertex
has the same degree.

[Szegedy's transitivity reduction](https://arxiv.org/abs/1504.00858)
leads to Cayley hosts over general finite groups. See also Proposition 1.2
in [Zhao](https://arxiv.org/abs/2507.15723). The abelian restriction
changes which patterns can fail. Theorem 1.4 there proves the inequality
for all even subdivisions on abelian Cayley hosts, whereas
[Li and Xu, Corollary 1.1(ii)](https://hexagonmath.org/abs/2612.01621v1)
give a one-subdivision failing it on general hosts. The graph $H$ here
has minimum degree three. The ten-vertex Möbius ladder in
[Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9)
remains a separate question.

## How to select edge roles by differences

The rank-layer argument supplies 66 probability laws, one per incidence,
and a limiting correction $c(\sigma)$ for any assignment of these laws
to the incidences. The identity gives $c(\mathrm{id})=-(1/4)^{66}$.
The problem is to make the average correction strictly negative with
the same mixture rule at every edge.

1. **Rigid labels.** Give the 35 vertices distinct basis vectors in
   $\mathbb F_2^{35}$. The 66 differences are distinct. If a new
   vertex labeling permutes those differences, it sends each four-cycle
   to four distinct edges of even incidence at every vertex, hence to
   another four-cycle. The 33 four-cycles have a rigid intersection
   graph, with adjacency given by sharing an edge. Start with the number
   of vertices reachable by a walk of length two. Replace each color by
   itself plus the sum of the squares of the neighboring colors, modulo
   100003. Five steps give 33 distinct colors. Each edge is determined by
   its two cycles. [Rigidity](Rigidity.lean) checks the finite tables in
   the kernel and [Labels](Labels.lean) proves the permutation must fix
   every edge.

2. **Distinguishing two positions.** Write $d_i(x)$ for the difference
   at position $i$ in a vertex labeling $x$. Restrict all differences
   to the same set $B$, leaving $m$ labelings. Fix a value $b$ and
   let $u_i$ count those with $d_i(x)=b$. Every pair of positions is
   distinguished by some $B,b$. Otherwise inversion over subsets would
   equate their counts even for labelings whose range is exactly the
   reference set of 66 differences. Rigidity contradicts this for the
   value at the first position.

3. **Simultaneous preference.** For a test $B,b$ give role $j$ weight
   $w_j(z)=\mathbf1_B(z)\exp(t(2mu_j\mathbf1_{z=b}-u_j^2))$.
   Put $Z_\sigma(t)=\sum_x\prod_i w_{\sigma(i)}(d_i(x))$.
   At zero all assignments tie, and

   $$
   Z'_{\mathrm{id}}(0)-Z'_\sigma(0)=m\sum_i(u_i-u_{\sigma(i)})^2.
   $$

   A zero right side gives identical weights position by position.
   For sufficiently small positive $t$ the identity thus weakly wins
   every comparison and strictly wins the distinguished one. Taking the
   product of tests on independent coordinates gives a strict maximum
   against **all** other maps, including those repeating roles.
   [Pinning](Pinning.lean) then takes a tensor power $n$ so that
   $\sum_\sigma c(\sigma) Z_\sigma^n < 0$.

4. **From weights to a kernel.** [Selection](Selection.lean) divides
   by a common positive constant and puts the unused probability on
   inactivity. Each factor in the active correction involves nonempty
   labels, so inactivity contributes zero there. Multilinearity gives
   exactly the preceding sum up to a positive factor. In
   [Main](Main.lean) the matrix moment tends to one plus this negative
   correction as the odd prime grows. For a sufficiently large prime
   this gives a mean-one nonnegative difference kernel of density less
   than one. The binary coordinates are fixed by negation and even
   matrix rank ensures symmetry on the other coordinates.

5. **A simple Cayley graph.** Scale the kernel to $0\le f\le 1$ with
   mean $\mu$ and pattern density $\tau<\mu^{66}$. Enlarge the group
   by a binary vector space of order $N$. Toss one coin of bias $f(g)$
   per pair $(g,t),(-g,t)$, excluding $t=0$. The expected edge density
   is $(1-1/N)\mu$. Each pair of distinct pattern edges has coincident
   auxiliary differences with probability $1/N$ by translation, even
   if they share a vertex. [Collisions](Collisions.lean) and
   [Sampling](Sampling.lean) bound expected pattern density by
   $\tau+66^2/N$. For large $N$ this is below the 66th power of expected
   edge density. Jensen's inequality gives an outcome with the desired
   strict deficit. [Solution](Solution.lean) verifies the graph formulation.

## Provenance

[Statement.lean](Statement.lean) and [RankLayer](RankLayer) adapt the 30 modules (`Basic` through `Types`) from
[OpenAI's Lean family 161](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/Sidorenko)
under the [Apache 2.0 license](RankLayer/LICENSE). The port changes
imports, supplies the `TailBox` finite instance by an explicit equivalence,
and omits the general-host argument, the untyped convergence theorem,
and auxiliary results outside the proof of the Cayley counterexample. Its main inputs here are `identity_activeCoefficient` and
`typedMatrixKernel_tendsto`. The difference-label argument and the
sampling of opposite differences are developed outside that directory.

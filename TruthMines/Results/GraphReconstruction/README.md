# Multiplicity, edit distance and resilience for vertex reconstruction

The Kelly–Ulam conjecture asks whether every finite simple graph on at least
three vertices is determined up to isomorphism by its ordinary vertex deck.
[Deck.lean](Deck.lean) uses a bijection of the deletions and an arbitrary
isomorphism for each matched pair of cards. The cards carry no vertex labels
or distinguished subsets.
The unrestricted conjecture remains open.

## How many graphs can fit a deck?

For any fixed ordinary deck on $n\ge3$ vertices, let $M$ be the number of
isomorphism classes of graphs that realize it. The conjecture asks for
$M\le1$. In [Statement.lean](Statement.lean) (`Claim.*`) and [Solution.lean](Solution.lean) (proved in [Multiplicity.lean](Multiplicity.lean)),
`reconstruction_multiplicity` and `reconstruction_quadratic` give

$$
M^{n-2}\le(n!)^2, \qquad M\le n^2\quad(n\ge5).
$$

The result applies to every deck, including any exceptional decks in the
resilience estimates below. [Wang, Theorem 19.6 and Table 1](https://zenodo.org/records/21297717/files/tlqp2.pdf#page=56)
studies the same number. The closed-form worst-case estimates in that
table grow exponentially. The smaller estimates in later sections require
extra certificates.

The bound survives a constant fraction of corrupted or missing cards.
Take **any** multiset of $n$ graphs on $n-1$ vertices. Count pairwise
nonisomorphic graphs whose decks each agree with at least $t\ge3$ of
these reports, counting multiplicity. [Reports.lean](Reports.lean) allows
the matched occurrences and all isomorphisms to vary with the candidate.
Then `reconstruction_list_bound` gives

$$
M^{t-2} t^t \le (n!)^2 n^t .
$$

Indeed missing slots can be filled arbitrarily. For $t\ge\alpha n$ with
$\alpha>0$ fixed this is $M=O_\alpha(n^{2/\alpha})$, by taking logs and
using $n!\le n^n$. This asymptotic interpretation follows from the
finite bound formalized in Lean. Uniqueness can fail for every fixed
$\alpha<1$, even with a genuine deck as the report, by
[Ivanov, Corollary 3.4](https://arxiv.org/abs/2608.11930).

### Proof of the list bound

* Take one sample for each pair of a candidate and a permutation of the
  vertices. The $N=M n!$ samples may repeat the same labelled graph.
  [Projection.lean](Projection.lean) proves a form of
  [Shearer's entropy inequality](https://doi.org/10.1016/0097-3165(86)90019-1).
  At each deletion position let $m$ count samples giving the observed
  labelled card and $d$ count samples giving the full labelled graph.
  Each entry of the adjacency matrix is lost at most twice. Summed over
  samples and positions, $\log(m/d)$ is therefore at most $2N\log N$.
* For a sample from candidate $i$, let $s_i$ count samples of that
  candidate giving the same labelled card at that position. The full
  labelled graph determines $i$, so $d\le s_i$. At each fixed position
  and for each candidate, matched labellings inject into labellings
  of the report. Sending the missing vertex to its matched slot extends
  the card isomorphism to a permutation. The slot determines which
  deletion was used, so one can invert this map. All candidates using a
  given report labelling see the same labelled card.
* Thus the shares $s_i/m$ sum to at most one per position and report
  labelling, at most $n\,n!$ in total over $tN$ matches.
  [Posterior.lean](Posterior.lean) applies $\log x\le x-1$ with
  $x=(Mt/n)d/m$ for $M>0$. This lower-bounds the information loss on
  the matches by $tN\log(Mt/n)$. Every other loss is nonnegative.
  Comparison with the first bound gives the result.

## Random perturbation of an arbitrary graph

[Solution.lean](Solution.lean) (via [LinearNoise.lean](LinearNoise.lean)) proves **linear_random_perturbation** (`Claim.linear_random_perturbation` in [Statement.lean](Statement.lean)).
Start with **any** graph on $n\ge 2^{32}$ vertices. Flip each unordered
pair independently with probability $16384/n$, for an expected
$8192(n-1)$ changes. With probability at least $1-2^{-n}$, every graph
within $n$ more edge changes of this sample is reconstructible from its
own ordinary vertex deck. The adversary can see the entire sample.

The same guarantee holds for independent edge probabilities in
$[16384/n,1-16384/n]$ by `independent_linear_noise` and even for
dependent weights with single-toggle odds bounded by $\lfloor n/16384\rfloor$
by `linear_noise_resilience`.

[Asilis, Chen, Hansen and Teng, Question (i) and Section 1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.12/LIPIcs.ITCS.2026.12.pdf#page=3)
ask how little noise suffices uniformly over the starting graph. Their
Corollary 20 reaches a sufficiently large multiple of $(\log n)/n$.
At $C/n$ for fixed $C$, large-subgraph asymmetry is unavailable in general.
For instance, from the empty graph the fraction of isolated vertices
converges in probability to $e^{-C}$. The one-vertex and two-vertex
isolation probabilities are $(1-C/n)^{n-1}$ and $(1-C/n)^{2n-3}$, giving
the claim by the second moment. This comparison is context for the
finite Lean theorem. The no-flip event would have probability bounded
away from zero at noise $O(1/n^2)$, where a uniform high-probability
result would already imply the full conjecture at large orders.

### Why linear noise suffices

1. [Overlap.lean](Overlap.lean) collects all points moved in the domain
   of any isomorphism between induced subgraphs missing at most two
   vertices. Call this set $B$. In the labelling given by matching the
   cards, comparison with the card missing $z$ shows that every card map
   fixes every $z$ outside $B$. At most $|B|$ fixed test points suffice to
   distinguish all the different neighbourhoods on $B^c$ of points in
   $B$. If $2|B|+3\le n$, delete a fixed point outside the tests. This
   card map extends to the whole graph. To see the missing incidences,
   compare with another card that retains the tests and both endpoints.
   Compared preimages in $B$ have the same test signature, hence the
   same adjacency to the deleted point.

2. [Prediction.lean](Prediction.lean) deduces that every counterexample
   of order at least 64 admits disjoint sets $U,W$ of sizes at least
   $n/64,n/2$ respectively and maps $g,h$ such that $g(U)$ and $h(W)$
   both avoid $U$. On all but at most $2n$ pairs in $U\times W$,
   adjacency of $x,y$ equals adjacency of $g(x),h(y)$.
   If a single isomorphism moves at least $n/8$ points in its domain,
   take both maps from it. Otherwise collect moved sets until their union
   $S$ has size between $n/8$ and $n/4$. Each $x\in S$ has a comparison
   $g(x)\ne x$ agreeing on all of $W=S^c$ except at most two holes.
   Take $h$ to be the identity. In both cases the thinning lemma in
   [Motion.lean](Motion.lean) gives enough rows avoiding their images,
   even when $g$ is many-to-one.

3. [Fillings.lean](Fillings.lean) fixes $U,W$ and all sample bits outside
   the rectangle. At most $n^{11n}$ fillings can admit such a prediction
   after the adversary acts. Record the maps, up to $n$ edits and up to
   $2n$ prediction errors. The edits first restore the **edited** exterior.
   Predict from it, correct the errors and undo the interior edits.
   This permits unlimited reuse of the same exterior bit.

4. [Concentration.lean](Concentration.lean) bounds the conditional mass
   of any $s$ fillings of $m$ bits with toggle odds bounded by $q$. For
   every $k\ge0$ the bound is
   $2^k(4q/(4q+1))^m+s/q^k$. Split at one bit, using the estimates
   at $k$ and $k-1$ on the two children in both orders. Their total
   masses are within a factor $q$ of one another. If the estimate at $k$
   exceeds the parent bound on either child, the other child's estimate
   at $k-1$ compensates for that excess. Taking $k=28n$ and
   $q=\lfloor n/16384\rfloor$ makes the mass at most $2^{-3n}$ since
   $m\ge n^2/128$ and $n\le q^2$. The union bound over at most $2^{2n}$
   choices of $U,W$ finishes the proof.

## Worst-case distance to a reconstructible graph

Theorem `worst_case_reconstruction_distance` in [Solution.lean](Solution.lean) (`Claim.worst_case_reconstruction_distance` in [Statement.lean](Statement.lean), proved in [Repair.lean](Repair.lean))
gives the following deterministic approximation to the conjecture. For
**every** simple graph $G$ on $n\ge 3$ vertices there exists a reconstructible
graph $J$ on the same vertices with

$$
|E(G)\mathbin{\triangle}E(J)| \le 16384 L^2,\qquad
L=\lfloor\log_2 n\rfloor+1.
$$

[Asilis, Chen, Hansen and Teng, Section 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.12/LIPIcs.ITCS.2026.12.pdf#page=15)
ask for a sublinear bound on this distance, recording $n-1$ by isolating
a vertex. The theorem gives a polylogarithmic bound. It is an existence
theorem. The edited graph has to be reconstructible from its own ordinary
deck. The theorem does not reconstruct the input from the input deck.

* In a possible counterexample, take two vertices whose open neighbourhoods
  differ at fewer than $8192L^2$ positions, using
  [Matching.lean](Matching.lean) for $n\ge4096$. Below that threshold
  any two distinct vertices satisfy the bound. If $n\le64L+3$, use the
  empty graph directly.
* Copy the first neighbourhood onto the second vertex, making false twins.
  Choose a disjoint set $A$ of $32L$ vertices and give the twins the same
  signature on $A$ that no other vertex had. This is possible since
  $2^{32L}>n$. Apart from the original neighbourhood difference, every
  change will be internal to $A$ together with the two twins.
* [Motion.lean](Motion.lean) and [Plant.lean](Plant.lean) show that
  replacing just the edges internal to $A$ can ensure a unique embedding
  of the resulting induced pattern, including its labelling. A competitor
  moving $m\ge1$ points has a subset $R$ of $\lceil m/3\rceil$ moved points
  whose images avoid $R$. Take $B$ to consist of the points of $A$ outside
  both $R$ and its preimage. There are at least $9L$ such points. The
  $|R||B|\ge3Lm$ distinct unordered pairs across this rectangle have images
  disjoint from the rectangle. Every internal filling realizing the competitor
  is determined by the choices off the rectangle. At most $n^{2m}$ choices
  for the competitor therefore rule out a fraction at most $1/n$ of the
  fillings at each $m$. There are fewer than $n$ values of $m$.
* [Marker.lean](Marker.lean) proves that a single identifiable pair of false
  twins suffices with this pattern. In a second reconstruction, two candidate
  embeddings would survive together on some card. Transporting both back
  shows that they must agree. Card isomorphisms away from $A$ thus identify
  the two-element signature class. The cards retaining that pair reveal that
  it consists of twins. In a card missing one of them the survivor is
  identified, so duplicating it restores the graph. The rest of the outside
  signatures can repeat arbitrarily. This differs from the all-distinct
  signature hypothesis in [Farhadian, Theorem 3](https://arxiv.org/pdf/1704.01454#page=9).

## Worst-case changes to a random graph

Take a uniformly random labelled graph $G$ on $n\ge 2^{32}$ vertices and put
$r=\lfloor n^2/262144\rfloor$. With probability at least $1-2^{-r}$,
**every graph obtained from $G$ by at most $r$ unordered edge additions or
removals is reconstructible**. The adversary can see the entire graph and
concentrate all the edits anywhere. The theorem
`uniform_reconstruction_resilience` in [Solution.lean](Solution.lean) (`Claim.uniform_reconstruction_resilience` in [Statement.lean](Statement.lean), proved in [Resilience.lean](Resilience.lean))
states this as an integer cardinality inequality.

Write $L=\lfloor\log_2 n\rfloor+1$. The more general
`reconstruction_resilience` allows a nonnegative weighting $w$ of the graphs
with $w(G)\le q\,w(G\triangle\{e\})$ for each nonloop edge toggle.
For every integer $q\ge1$ with $262144qL^2\le n$, the exceptional mass is
at most $2^{-r}$ times the total mass for $r=\lfloor n^2/(262144q)\rfloor$.
This permits dependent edges. In [Solution.lean](Solution.lean),
`independent_reconstruction_resilience` (`Claim.independent_reconstruction_resilience` in [Statement.lean](Statement.lean), proved in [Independent.lean](Independent.lean)) specializes the result to independent
edges with individual probabilities in $[1/(q+1),1-1/(q+1)]$. The file also
proves normalization of the product mass.

[Asilis, Chen, Hansen and Teng, ITCS 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.12/LIPIcs.ITCS.2026.12.pdf),
Corollary 21, give order $n/\log n$ edits anywhere with high probability in
the dense independent model. Their quadratic-sized sets in Theorem 1 are
*uniformly sampled sets of locations*. Their method proves asymmetry and
uniqueness of large subgraphs. An adversary can already produce two vertices
with identical outside neighbourhoods using at most $n-2$ edits. The proof
here works through such symmetries and reaches quadratic order for arbitrary
edits with an exponentially small exceptional fraction on the same scale.

## Free overwrites on a large random set

Let $M=\binom n2$. Independently of $G$, sample locations and let $W$ be
the set of locations seen. The adversary observes both $G$ and $W$ and may
overwrite all of $W$ for free. Define $p$ as the probability that a fixed
pair of distinct locations both escape sampling.

| Sample | $p$ | Theorem in [Overwrites.lean](Overwrites.lean) |
| --- | --- | --- |
| $k$ uniform independent draws with replacement | $(1-2/M)^k$ | `reconstruction_after_draws` |
| Uniform $k$-subset, $k<M$ | $(M-k)(M-k-1)/(M(M-1))$ | `reconstruction_after_subset` |

For the same weights $w$, take any positive integer $Q$ with
$(4Q+1)p\ge 4q+1$ and $262144QL^2\le n$. In addition to the free overwrites
allow $r=\lfloor n^2/(262144Q)\rfloor$ arbitrary edits. The mass of samples
where **any** permitted output fails reconstruction is at most $2^{-r}$
times the full joint mass. Full joint mass here sums $w(G)$ over the product
of the graph space and the uniform sample space.

[LargeSamples.lean](LargeSamples.lean) proves two explicit instances for
independent edges, $n\ge2^{84}$, $1\le q\le L$ and $Q=4q\,2^{\lfloor L/2\rfloor}$.

* `reconstruction_logarithmic_draws` permits
  $k\le\lfloor M/4\rfloor\lfloor L/2\rfloor$ draws with replacement.
* `reconstruction_almost_all_locations` permits $k$ distinct locations
  whenever $M-k\ge2$ and $2^{\lfloor L/4\rfloor}(M-k)\ge M$.

These finite inequalities reach two regimes raised in Section 4 of the
ITCS paper. The first budget grows as $\Theta(n^2\log n)$, the second
allows $M-\Theta(n^{7/4})$ overwritten locations. In particular the latter
has the requested form $n^2/2-f(n)$ for some $f=o(n^2)$ with $f=\omega(n)$.
These order comparisons are interpretations of the displayed finite bounds.
The coefficient of $n^2\ln n$ in the first explicit budget is
$1/(16\ln 2)$. Observation 26 in the paper uses a coefficient greater
than one to deduce unrestricted reconstruction for large orders. The
current bound falls below that threshold.

## How the deck proof works

1. **Find a candidate that can be isolated.**
   [Reconstruction.lean](Reconstruction.lean) proves
   `reconstructible_of_distinguishes`. Suppose a set $A$ of $a$ vertices
   identifies each vertex outside $A\cup B$ among all vertices outside $A$
   by its neighbours in $A$. Then $n\ge256(|B|+aL+2)$ suffices.
   [Farhadian, Theorem 3](https://arxiv.org/pdf/1704.01454) uses a uniquely
   occurring asymmetric anchor. Here the induced graph on $A$ may repeat
   and may have symmetries.

   Put the two potential reconstructions on one vertex set and keep their
   relabellings agreeing with the first on all edges incident to $A$.
   [Isolation.lean](Isolation.lean) maximizes the number of different
   signatures of $B$ on a set $U$ disjoint from $B$, subject to $|U|$
   being at most that number. Any further split would improve the maximum.
   Among candidates agreeing on $B\cup U$, equal signatures on $U$ thus
   imply equal neighbourhoods outside $B$. Fixing the host and the images
   of $A$ now determines the labelled candidate. There are at most $2n^a$
   possibilities. Repeatedly keep the smaller nonempty answer to a
   distinguishing adjacency query. Retaining $A,B,U$ and the endpoints
   of these queries gives a small set $D$ isolating one labelled candidate.

2. **Detect a full placement from proper ones.**
   [Placements.lean](Placements.lean) counts each image set of $D$ and map
   on $A$ admitting the retained induced pattern once. Each remaining
   vertex $i$ has $q_i$ possible images outside that set with its required
   signature. These choice sets are disjoint. Thus the product of the
   $q_i$ detects a full extension. For every proper subproduct the sums
   over placements agree in the two hosts by double counting deletions.

   [Counting.lean](Counting.lean) replaces every $q_i$ by $2q_i-1$.
   In the difference between hosts all proper terms cancel, leaving
   $2^{n-|D|}$ times the integer difference of full counts. The bounds
   $|2t-1|\le(7/4)^t$ for integers $t\ge0$, $\sum_i q_i\le n-|D|$ and
   at most $\binom n{|D|}n^a$ placements per host force this integer
   difference to be zero. Both graphs therefore realize the isolated
   candidate, proving isomorphism.

3. **Extract a constraint on every counterexample.**
   [Sampling.lean](Sampling.lean) gives a small set $A$ separating all
   pairs whose open neighbourhoods differ in at least $8192L^2$ places.
   If the signatures are distinct after discarding $s$ vertices, at most
   $2s$ vertices can have repeated signatures. Thus in a counterexample
   a small matching of collisions always extends. In
   [Matching.lean](Matching.lean), `close_pairs_of_not_reconstructible`
   forces $\lfloor n/2048\rfloor$ vertex-disjoint pairs with neighbourhood
   symmetric difference smaller than $8192L^2$ for every $n\ge4096$.

4. **Bound the mass of all possible witnesses.**
   [Edits.lean](Edits.lean) compares each pair against every vertex
   outside all pairs. The comparisons use disjoint unordered edges. Discard
   those touched by the free overwrites. Each paid edit can remove at
   most one remaining discrepancy. [Tail.lean](Tail.lean) pairs graphs
   by toggling one edge of a comparison to bound the weighted mean of
   $2^{-\#\text{discrepancies}}$ by $\rho^{\#\text{surviving comparisons}}$
   with $\rho=4q/(4q+1)$. [Survival.lean](Survival.lean) shows that the
   latter power averages to at most $(1-(1-\rho)p)^{\#\text{comparisons}}$
   under either sampling rule. One draw hits at most one surviving test,
   so Bernoulli's inequality gives the estimate iteratively without an
   independence assumption on the survival indicators. Finally
   [Resilience.lean](Resilience.lean) takes a union bound over all lists
   of disjoint pairs, including those chosen after seeing both samples.

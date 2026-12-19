# Fixed-alphabet and strongly connected reset thresholds in EDS

Status: parked

## Target

Determine lower and upper bounds for the maximum reset threshold of synchronizing n-state DFAs whose transition monoid M = T(A) lies in EDS (<E(M)> in DS), specifically for fixed alphabet size and for strongly connected synchronizing DFAs ([Volkov, Item B3](https://arxiv.org/abs/2508.15655); general upper bound n(n - 1)/2 by Almeida and Steinberg 2009).

## Verified structural criteria, classifications, and families

- **Argument (0-injective criterion, layered 0-injective cascade criterion, and GGM block reduction).**
  - Any DFA with zero state z_0 whose letters are injective outside preimages of z_0 satisfies T(A) subseteq I_{n-1} and <E(M)> = E(M) in Sl subseteq DS, hence lies in EDS.
  - More generally, if Q = {z_0} sqcup L_1 sqcup ... sqcup L_r is partitioned into layers so that every letter is layer-non-increasing (L_j . c subseteq {z_0} cup bigcup_{i <= j} L_i) and injective on transitions staying within the same layer (x, y in L_j and x . c = y . c in L_j => x = y, with arbitrary dropping transitions to lower layers), then for every regular D-class of S = <E(M)> with idempotent e and elements x, y one has im(e) \ {z_0} = bigsqcup_j Fix_{L_j}(e) and e . (x y) = e, so <E(M)> is R-trivial (in R subseteq DS) and T(A) lies in EDS. Concatenating layer-killing words from L_r down to L_1 bounds rt(A) by sum_{j=1}^r mt(L_j).
  - Conversely, by [Almeida, Margolis, Steinberg, and Volkov, Section 7](https://arxiv.org/abs/math/0702400), every irreducible mortal quotient M_i in EDS on a composition factor U_i (dim U_i = d_i) of C^Q / C*1 decomposes U_i into m_i <= d_i equidimensional block subspaces on which M_i acts transitively and 0-injectively modulo 0.
- **Argument (sharpness of n(n-1)/2 for unbounded-alphabet 0-injective EDS DFAs, and linear-potential obstruction for fixed alphabet).**
  - On M = {1, ..., m} with sink z_0 (n = m + 1), taking b killing 1 and fixing 2..m together with the m - 1 adjacent transpositions t_i = (i, i+1) yields a strongly-connected-on-M 0-injective DFA (|Sigma| = m) with exact rt = m(m+1)/2 = n(n-1)/2: the linear potential Phi(U) = sum_{x in U} x starts at m(m+1)/2 and decreases by at most 1 per letter.
  - **Linear-potential obstruction for fixed alphabet:** No linear potential Phi(U) = sum_{x in U} w(x) can certify a superlinear lower bound for any fixed-alphabet (|Sigma| = k) 0-injective DFA. Indeed, if max_U (Phi(U) - Phi(U . c)) <= 1 for every c in Sigma, then sum_{x} (w(x) - w(x . c))_+ <= 1 for each c; on the Eulerian Schreier graph (M, Sigma) this forces sum_{c, x} |w(x) - w(x . c)| <= 2k, hence max w - min w <= 2k by connectivity, giving Phi(M) <= 2k m = O(k n).
- **Argument (trapdoor-Schreier pebble equivalence for 1-deficiency binary 0-injective DFAs, and maximal-depth D = m rigidity).**
  - Every synchronizing binary 0-injective DFA on M cup {z_0} (|M| = n - 1) where a in Sym(M) is a permutation and b kills a unique state x_0 -> z_0 with unique vacant state y_0 = M \ (M . b) lifts via x_0 . b_tilde := y_0 to a transitive 2-generator permutation Schreier graph (M, {a, b_tilde}). Reading words right-to-left on uncovered sets U_t subseteq M (U_0 = M, target U_l = empty) gives U -> U . a^{-1} and U -> (U \ {y_0}) . b_tilde^{-1}; on the evacuated set E_t = M \ U_t, E_0 = empty -> M via E -> E . a^{-1} and E -> (E cup {y_0}) . b_tilde^{-1}.
  - **Distance-layer split (`[argument]` + `[computation]`):** Let D = max_{x in M} d(x, z_0). Greedy evacuation gives rt(A) <= m D - D(D-1)/2, which is strictly below m(m+1)/2 whenever D <= alpha m (alpha < 1). At the opposite extreme D = m (all distance layers L_1..L_m singletons), f(i) >= i - 1 for all letters forces a and b to decompose into alternating run-cycles; testing random D = m binary 0-injective DFAs at m = 8, 10, 12 (3000 trials each) and structured run-length DFAs up to m = 18 gave max rt = 2m - 1 in all cases.
- **Argument and computation (edge-cut basis characterization of tree-endomorphism EDS DFAs, rank-(n-1) idempotent digraph obstruction, and strongly connected binary EDS attainment of 2n - 3).**
  - For any tree T on Q, the edge-cut vectors v_e = 1_{A_e} (mod C*1) form a basis of C^Q / C*1; every edge-injective reflexive endomorphism of T acts as a signed partial permutation matrix on {v_e}, so every idempotent in M acts as a 0-1 diagonal matrix and <E(M)> = E(M) in Sl subseteq DS (hence M in EDS). Exhaustive binary strongly connected checks on 9 trees of size n = 6, 7, 8 (paths, forks, double stars, caterpillars, 3-stars, binary trees, spiders) all gave rt <= 2n - 3, with equality only on the path P_n.
  - In any EDS monoid M subseteq T_n, the directed graph G_{n-1} of rank-(n-1) idempotents (x -> y iff the single merge x |-> y lies in E(M)) cannot contain a directed cycle of length >= 3 (otherwise all merges on the cycle lie in one J-class of <E(M)> while consecutive products have rank n - 2).
  - Every weakly monotonic DFA lies in EDS, and the binary pair a(x) = n - 1 - x, b(x) = min(n - 1, n - x) on {0, ..., n - 1} is strongly connected and attains rt = 2n - 3 for every n >= 2. Also, if E(M) consists only of id_Q and constant maps, every singular letter b satisfies b^{n-1} constant, so rt(A) <= n - 1.
- **Computation (complete all-alphabet n = 4 classification and exhaustive n = 5, 6 strongly connected checks).**
  - *n = 4 (all alphabet sizes 1 <= |Sigma| <= 256):* T_4 contains 6391 canonical DS idempotent-generated submonoids containing all constants, with only 3 maximal ones up to S_4 conjugation: a reducible flag monoid (|S| = 41, |E| = 23), the weakly monotonic monoid (|S| = 27, |E| = 19), and the D_8-imprimitive 2 x 2 block monoid (|S| = 21, |E| = 13). Exhaustive monotone branch-and-bound over all subsets Sigma subseteq T_4 proves max rt(A) = 5 = 2(4) - 3 < 6 for strongly connected synchronizing EDS DFAs on n = 4 over arbitrary alphabets.
  - *n = 5 (exhaustive binary):* Complete search across all 46 S_5-canonical first letters x 3120 second letters proves max rt = 9 overall in binary EDS and max rt = 7 = 2(5) - 3 < 10 for strongly connected binary EDS DFAs. All strongly connected binary EDS DFAs with rt >= 6 at n = 5 are weakly monotonic; up to {a, b}-swap and S_5 isomorphism, the unique non-weakly-monotonic strongly connected binary EDS DFA with rt = 5 is the reflexive 5-tree endomorphism pair a = (1,3,2,0,0), b = (4,3,3,2,1).
  - *n = 6 (exhaustive imprimitive binary and double-cover obstruction):* Exhaustive search over all imprimitive binary pairs on 3 x 2 and 2 x 3 blocks gives max rt = 5 < 9 = 2(6) - 3, and signed antipodal double covers of 0-injective DFAs leave EDS whenever a pair collapses into a live block.
- **Argument and computation (exclusion of classical quadratic binary sink families and slope-4.75 binary 0-injective EDS family).**
  - Pribavkina's F_hat(k, u) ([arXiv:0907.4576](https://arxiv.org/abs/0907.4576)), Martyugin's M_{2m}, and Vorel's tail attachments A(k, r) for k >= 2 ([Ananichev, arXiv:1701.07954](https://arxiv.org/abs/1701.07954)) all leave EDS.
  - Explicit binary 0-injective family on n = 8 + 2t states achieves exact BFS reset thresholds 20, 29, 39, 48, 57, 67, 76, 86, 96 for n = 8..24 (slope ~ 4.75n; globally optimal rt = 39 confirmed at n = 12 across 1.8e6 permutation-pebble SA steps), while larger gates (L = 4..9 -> slope 4), coprime cycle towers (`Primes [2,3,5,7,11]` -> rt = 106 at n = 29), and 2-wire coupled ladders all flatten to O(n).

## Next

1. **Binary 0-injective < n(n-1)/2 or O(n) upper bound via distance-layer dichotomy:** Combine the D <= alpha m bound (rt <= m D - D(D-1)/2) with an amortized/pipelining bound when D > alpha m (many singleton layers L_j with |L_j| = 1) to break the Almeida–Steinberg n(n-1)/2 barrier for fixed-alphabet 0-injective DFAs.
2. **Strongly connected EDS upper bound (conjectured exact maximum 2n - 3 for all n >= 2):** Classify primitive transitive submonoids M subseteq T_n with <E(M)> in DS (or bound the induced 0-injective block action on composition factors of Q^n / Q*1 under column-monomial row-stochastic constraints) to prove rt(A) <= 2n - 3 (or o(n^2)) for all strongly connected synchronizing EDS DFAs.

## Additional Structural Identities and D = m Binary Bounds

- **[argument] Vacant-set Schreier lift, distance-slack identity, and top-layer contraction for 0-injective DFAs:**
  - For any 0-injective DFA $A = (M \sqcup \{z_0\}, \Sigma)$ ($|M| = m = n - 1$), $S_c = M \cap c^{-1}(z_0)$ and $V_c = M \setminus (M \cdot c)$ satisfy $|S_c| = |V_c|$; extending $c|_{M \setminus S_c}$ by any bijection $S_c \to V_c$ to $\pi_c \in \mathrm{Sym}(M)$ gives $E_{t+1} = \pi_{c_{t+1}}(E_t) \cup V_{c_{t+1}}$ ($E_t = M \setminus U_t$), so $w = c_1 \cdots c_\ell$ resets $A$ iff $\bigcup_{t=1}^\ell V_{c_t} \cdot \pi_{c_{t+1} \cdots c_\ell} = M$.
  - Ordering $M = \{x_1, \dots, x_m\}$ by non-decreasing distance $d(x_1) \le \dots \le d(x_m) = D$ to $z_0$ gives $d(x_i) \le i$ and $\mathrm{rt}(A) \le \sum_{i=1}^m d(x_i) \le \frac{m(m+1)}{2} - \frac{(m - D)(m - D + 1)}{2}$.
  - On every upper distance tail $T_{r+1} = \{x \in M : d(x) \ge r + 1\}$ ($r \ge 1$), $T_{r+1} \cdot c \subseteq T_r$ injectively and $\sum_{x \in T_{r+1}} (d(x \cdot c) - d(x)) = -\sum_{y \in T_{r+1} \setminus (T_{r+1} \cdot c)} (d(y) - r) \le 0$.
  - At $D = m$ ($L_j = \{x_j\}$), every 0-injective letter $c$ is uniquely determined by $\mathrm{Drop}(c) \subseteq \{1, \dots, m\}$ (partitioning $\{1, \dots, m\}$ into contiguous cyclic-shift intervals and at most one bottom nilpotent shift).
- **[computation] Exhaustive $D = m$ binary census ($m = 3..9$) and hill-climbing ($m = 10..12$):**
  - Exact maximum reset threshold over all binary $D = m$ 0-injective DFAs for $m = 3..9$ ($n = 4..10$) is `6, 9, 12, 16, 20, 24, 29`, continuing at $m = 10, 11, 12$ with `34, 39, 43` ($\le 5 m - 16$, linear $O(n)$, driven by top-down ceiling reduction of $\max_{u \in U} d(u)$).
- **[argument][computation] Interval-clamp band certificate for strongly connected $2n - 3$ witness:**
  - For the strongly connected binary pair $a(x) = n - 1 - x$, $b(x) = \min(n - 1, n - x)$ on $\{0, \dots, n - 1\}$ ($\mathrm{rt} = 2n - 3$), $b a$ and $a b$ are the monotone decrement and increment maps, and $E(M) = \{\mathrm{clamp}_{[L, R]} : 0 \le L \le R \le n - 1\}$ ($|E(M)| = \binom{n+1}{2}$) is closed under composition ($\langle E(M) \rangle = E(M) \in \mathbf{B} \subseteq \mathbf{DS}$, hence $M \in \mathbf{EB} \subseteq \mathbf{EDS}$).


## Odd shared-drop runs and cyclic completion

**Argument (not Lean).** In the binary 0-injective case with maximal sink
distance `D=m=n-1`, order the nonsink states by their distinct distances.
For each adjacent nonsink distance edge, record whether the decrease is
realized by a, by b, or by both. Use the descending interval rotations as
permutation completions on the nonsink states. The number of cycles of
their product ab is one plus the number of odd-length maximal runs of
edges realized by both letters.

To see this, contract two consecutive common vertices in any shared run
with at least two edges, leaving at least one vertex of that run. The two
restricted permutations have product equal to the first-return
permutation for ab on the survivors: both letters traverse the
deleted pair in the same order, and all product cycles meet the
survivors. This reduces every shared run to its parity. Delete the top
vertex of every remaining isolated shared edge. The bipartite incidence
graph of the two interval partitions is now a tree, and the product
contains each adjacent transposition exactly once, so is one cycle.
Reinserting an isolated shared edge inserts a new state y immediately
before the old state x in both permutations a and b. The incidence
edge x is still a bridge before that insertion, so x and b(x) lie in
the same product cycle. Writing the product as g=b∘a and extending g
by the fixed point y, the new product is (x y)(b(x) y)g: the two swaps
first merge and then split, leaving one more cycle than before y was
inserted.

In particular, when all the shared runs have even length, the completed
product is one cycle and the actual word (ab)^m resets: at least one
absorption occurs during ab on a particular input, and iteration exposes
every completed-product orbit position to that input. This gives a
linear bound even with many shared edges. It does not treat odd runs
or automata with D<m, and gives no general fixed-alphabet B3 bound.

**Computation (local enumeration, not a proof).** The cycle-count formula
agreed with all three-color assignments of the m-1 nonsink distance
edges through m=10. No PR is proposed for this conditional step.

## Bounded-period obstruction for one shared edge

**Argument plus finite check, not Lean.** Consider a binary 0-injective DFA
with eight nonsink states of distances 1 through 8. The descending
distance-edge colors, starting with the edge 2 to 1, are
b, both, a, b, a, b, a. Use descending rotations on maximal runs for the
permutation completions and change only the outgoing a-transition from 1
to a transition into the sink. There is one shared nonsink drop edge.

For a nonempty period u, mark the initial nonsink positions whose
completed trajectory encounters the absorbing a-transition during u.
The states reset under repeated u are exactly the union of the cycles
of the completed permutation for u that meet these marks. Enumerating
all 62 periods of length at most 5 on the eight-state base gives at most
four such states per period; none of these marked cycles uses the
transition from state 8 under b during any microstep.

Append any number of b-only distance edges above state 8. Among old
states, only the transition from 8 under b changes. Thus the old marked
cycles are preserved under each period. For each position of the
absorbing a-transition within the period, the completed prefix is a
permutation and therefore has a unique preimage of state 1; this preimage
is still the one on the preserved marked cycle. Thus no new marked
cycles arise, and every fixed period of length at most 5 still resets
at most four states, independently of the number of appended states.

This excludes constant-fraction progress via repetition of one period of
length at most 5, even at D=m with one shared edge; it does not give a
lower bound on reset threshold for changing or longer periods.

## Bounded-skeleton subquadratic bound

**Argument, not Lean or independently reviewed.** For any fixed finite
absorbing automaton, replace K groups of parallel, equally targeted
transitions by disjoint homogeneous chains. Labels in a chain's group
advance one step; all other letters fix its interior. If the final number
of states is n, the reset threshold is O(n^(2-epsilon_K)) for some
epsilon_K>0. In particular this covers binary 0-injective automata with
D=m whose exact drop-label sequence has a bounded number of runs.

Choose a scale gap between short lengths <=S and long lengths >=T, with
T dominating S^(2K+2) by a power of n. Along a simple original path to
the sink, transfer from one long chain to the next using O(S)-letter
blocks ending in a source-advancing letter. To make simultaneously
captured tokens arrive exactly at block boundaries, retain one residue
of source distance in a window of width T/O(S). The captured tokens all
remain within the next long chain and span at most T/2 positions. After
the first stage, each subsequent window/residue selection loses only an
O(S^2) factor. Iterate the O(n)-cost batches while a polynomial number
of tokens remain, then finish greedily. This does not cover an unbounded
number of runs or the full D<m case.

[Ananichev–Vorel, §2 and Lemma 2.1](https://arxiv.org/pdf/1701.07954#page=5)
describe a different tail operation: their nonadvancing letter sends
the tail interior back to a core state rather than fixing it. The
argument here does not apply to their quadratic lower-bound family.

## From near-maximum depth to a bounded skeleton

**Argument; not Lean or independently reviewed.** In a binary
0-injective sink automaton, let k=m-D. Complete each nonsink partial
injection to a permutation, take first return on one representative
per positive distance, and repair downward jumps by image swaps.
There are at most k first-return changes and 2k swap-modified origins
per letter. Exact drops already present are preserved by the repairs.
An edge with singleton target tier has at least one such drop, so at
most k distance edges have neither drop label.

Let R count maximal runs of the repaired drop-label sets (including
the empty set). Retain the sink, nonrepresentatives, run endpoints,
endpoints of all empty-label edges, and the origins and actual
destinations of transitions differing from the repaired model. The
last set has size O(k+1): apart from first-return and repair changes,
completion can affect only transitions to the sink, whose origins
lie at distance one. In the repaired model each letter rotates its
maximal descending interval, with its upward wrap joining retained
endpoints. Between successive retained representatives, each
remaining interval is therefore a homogeneous chain: its drop labels
advance and other letters fix its interior. Any actual transition
into the interior either advances along this chain or is an interior
fixed point; exceptional destinations have been retained. Thus the
true automaton, not merely its quotient, is a homogeneous subdivision
of a core with O(k+R+1) states and chains.

The preceding subquadratic bound now covers bounded k and bounded R,
including D<m. This is a bridge across bounded duplication of distance
tiers, not across an unbounded run count or the general binary EDS
problem.

## Six-letter period for alternating even blocks

**Argument and finite computation, not Lean or independently reviewed.**
Partition the nonsink positions into successive even blocks and a
terminal singleton. The completion of a rotates each block down by
one cyclically, and the completion of b swaps (1,2),(3,4),... in
zero-based coordinates. The real transition from position 0 under a
is to the sink. If the block half-lengths are all coprime to 3,
repeating babaaa m times resets the automaton with m nonsink states.
The ordinary two-power periods need not suffice, even allowing
arbitrary exponents: a lower alternating matching segment together
with an upper sequence of blocks of size four forces an unmarked
orbit for every b^t a^s, by the parity of s and t.

More generally, in the completed b a b a^(2u-1) on a single block
of size 2k with its terminal singleton, the permutation on the
even and odd positions starts with rotations by -(u+1) and
-(u-1) modulo k. Insert the terminal position on the edge out of
0 and exchange the successors of position 2 and the final odd
position (k=1 is checked directly). The exchange merges different
cycles, leaving gcd(k,u+1)+gcd(k,u-1)-1 cycles. An exhaustive
direct computation for 1<=k<=160 and 1<=u<=100 agrees.

To glue, write the product as a^(2u) (a^-1 b a) b. Appending a
block at old terminal L replaces the old conjugate-matching edge
x--L with x--(L+1) and introduces L--(L+2k). The old product
arrows from b^-1(L) and b^-1(x) are each subdivided by a directed
path from the new single-block product if that product is one cycle:
the paths are obtained by cutting after L and L+2. The first block
is the standalone case. Thus the same period is one cycle on every
sequence of blocks if each half-length is coprime to u-1 and u+1.
The real period kills at least one state, so its repetition kills all.

This removes the need to pay the least common multiple of the block
sizes in this family but not in general. A common sufficient choice
of u for arbitrary block sizes, alternative words when these congruences
fail, and general descending colour sequences remain unresolved.

## A switching word for all even block lengths

**Argument and finite computation, not Lean or independently
reviewed.** In the exact even-block model above, no arithmetic
restriction on block sizes is needed for a linear threshold bound.
With m nonsink positions, use (ba)^m a (ba)^ceil(m/2), of length at
most 3m+2, where ba applies b before a.

Every positive even position drops by two under ba, and position
zero is absorbed. An odd position that is not a block endpoint is
fixed under ba; an odd block endpoint advances to the next odd block
endpoint or, at the top, to the terminal even singleton. There are
at most (m-1)/2 blocks. Thus m repetitions remove all even states
and all odd endpoints, leaving only fixed internal odd positions.
The extra a sends these to even positions, which the final ba
repetitions absorb. Direct simulation agrees on all 4,095 ordered
sequences of positive half-lengths with sum at most 12.

This avoids the one-period obstruction by switching words once.
It does not cover odd block sizes or arbitrary descending colours.

## Linear bound when one letter has isolated drop edges

**Argument and finite computation; not Lean or independently
reviewed.** For binary 0-injective sink automata at maximum depth
D=m, if every drop run of b has at most one edge, the reset
threshold is at most 8m+1. Unlike the even-block result, this allows
arbitrary a-blocks and arbitrary separated b drops, and either
letter may carry absorption.

The completion of ba fixes exactly the lower endpoints of shared
b swaps, apart from possible degeneration of the one remaining
cycle. Deleting these fixed points shortens the a rotations and
removes the shared b swaps: the image of each upper endpoint is
unchanged because its shortened a step substitutes for its old
b-then-a step. The remaining product exchanges every path edge
once, hence is one cycle. The actual word g=bbba has that same
completion and marks this cycle. If b kills at distance one, b^3
kills both members of its bottom swap or the fixed bottom point;
at least one is in the main cycle. If a kills at distance one,
the b preimage of the bottom cannot be a shared lower endpoint.
After g^m only shared lower endpoints can remain. Applying a
sends each to the main cycle or to the sink; adjacent shared swaps
are impossible, and the wrap of an a-block ends at an upper
endpoint. Thus g^m a g^m resets. Direct simulation agrees on
16,377 colour and killing-letter assignments, with m=2..12,
including the choice that both letters kill.

The unresolved step is routing when both letters have longer
drop runs, or when multiple representatives occur at distance tiers.

## Uniform-width overlapping runs without inverse periods

**Argument, not Lean or independently reviewed.** Suppose D=m and
the completed alternating descending runs form a chain. Consecutive
runs share exactly d states; nonconsecutive runs are disjoint. In
each run its bottom and top bundles of d states are disjoint, and
the lowest run's letter a kills at distance one. Then (a^d b^d)^m
resets, of length 2dm. This includes d=2 chains even when both
letters' inverse exponents are prohibitively large.

Keep exactly the end bundles. The d-th power of a given run rotation
first-returns by swapping its two bundles, not necessarily with
identity maps between their positions. The other letter fixes all
deleted pure interior points. For a product step, an excursion
in an a-interior repeats a^d with b^d acting trivially until a
bundle is reached; likewise an excursion in a b-interior repeats
b^d with a^d trivial. Thus the first-return permutation of the
product is the product of the two bundle permutations, and all
its cycles meet bundles. On bundle indices the letters exchange
alternate adjacent pairs, so their product is a single cycle
(each path edge is used once). Every actual completed cycle
meets the lowest bundle. The initial a^d kills every position
in that bundle, yielding the claimed reset word.

For d=2, direct simulation agreed on all 4,096 four-run inputs
with run sizes 5 through 12, plus sampled longer run sequences.
The switch to bundles of unequal sizes, and the case where only
the opposite letter can absorb at distance one, are not handled.

## No universal fixed period for widths one and two

**Argument and finite computation; not Lean or independently
reviewed.** No one period works for every alternating-run automaton
with seam widths one or two, run sizes at least four, and absorption
by the lowest run's letter a.

To see this, use a width-one chain with terminal run of letter c and
length a multiple of the count s of c in the period. The sole exit
from this terminal rotation is at its lower port under the other
letter. Modulo s, the c-position in the rotation at the phases of the
other letter must cover all possible initial residues; otherwise a
residue survives forever. Thus every cyclic gap between successive
occurrences of c must contain the other letter. Terminal runs of b
and a are both possible, with respectively two and three alternating
runs. The common period must therefore be strictly alternating.
A width-two seam has one shared drop edge; the completed alternating
product then has two cycles and just one absorbing mark, so neither
cyclic phase resets it. Single-letter periods fail immediately on
width-one chains.

A phase-boundary implementation produced counterexamples for all
4,095 cyclic representatives ending in a of length at most 12.
Each witness has two or three runs, and direct reverse reachability
of the actual period maps verified all witnesses separately. This
computation was exploratory; the argument above has no length
bound. It does not rule out bounded input-dependent period menus,
adaptive switching, or a linear reset threshold.

## The classical quadratic reset-tail construction is outside EDS

**Argument, not Lean or independently reviewed.** The Vorel tail
construction applied to an almost-permutation body with tail length
k>=2 is not in EDS. This is the construction described in
[Ananichev–Vorel, section 2](https://arxiv.org/pdf/1701.07954#page=5),
and includes their binary quadratic lower-bound family and the even
Martyugin family. It is a membership obstruction, not a new reset
threshold bound.

Use height 0 for the new sink and k for the old sink. The letter a
descends the tail one step and permutes the body with some order P.
Under b the old sink and pre-sink form a two-cycle, other body points
are permuted, and all lower positive tail points are sent to the
pre-sink. An appropriate positive even power B of b therefore fixes
the body and sends every positive tail point to height k. For
0<=i<z<=k, use the word
a^i B (a B)^r a^(k-z), with r>=0 chosen so that i+r+k-z is a
multiple of P. As k>=2, every intermediate a B preserves the
surviving tail image at height k. The resulting map e(i,z) fixes
the body, kills heights <=i, and collapses higher points to z, so
it is idempotent.

In the monoid generated by idempotents let e=e(0,1), f=e(1,2)
and h=e(0,2). In word order h f e=e and f e h=f. Thus e and f
are J-equivalent there. But e f kills the entire tail, lowering
rank, whereas e and f both retain one positive tail state.
The regular J-class is not closed under product; the
idempotent-generated monoid is not DS. This directly excludes the
known quadratic reset tails as B3 lower-bound examples even
without assuming nonsink injectivity.

## An upward idempotent obstructs countdown tails

**Argument, not Lean or independently reviewed.** The preceding
tail obstruction does not require the return map to be monotone
or to send all surviving tail points to the same height. Assume
a descends the tail 0..k one step and permutes the body. Let B be
an idempotent that fixes the body, preserves the tail and its sink,
and raises at least one tail point. Put d=max_x(B(x)-x)>0.
Both B a^d and a^d B act regressively on each height. Their
idempotent powers E,F are the identity on the body. The positive
fixed points of E are the heights i with B(i)=i+d, and those of F
are the corresponding heights i+d. Idempotence of B implies
B(i+d)=i+d, so E sends i+d to i. Thus E B F E=E and F E B F=F,
in word order: they lie in the same regular J-class of the
idempotent-generated monoid. The least positive fixed point i of E
is below every positive fixed point of F, so F(i)=0 by regressivity.
Consequently E F loses rank, proving nonmembership in EDS.
Any such upward idempotent is forbidden; this does not exclude
returns by permutations whose idempotent powers are trivial.

## An effective-resistance sufficient condition for nonsink injections

**Argument, using standard Dirichlet-form inequalities; not Lean or
independently reviewed.** Complete the nonsink maps of the two letters
to permutations and take their undirected transition multigraph on
m vertices. Ground the starts of the deleted edges (those absorbed
by the real letters). Let lambda be the lowest eigenvalue of the
graph energy with these ground penalties, normalized by counting
measure. The reset threshold is O(lambda^(-1) log m). It is at most
O(lambda^(-1)(1+log^+(m D lambda))) when followed by individual
absorption of survivors at maximal distance D; use m D directly
when better.

For a uniform choice of identity and the two real letters, apply
the row variance formula to the killed transition matrix. The
identity mass compares each row to its source. A surviving edge
pays the usual squared difference; a deleted edge pays the squared
source value through the variance and the squared target value
through the missing column mass. These pay the corresponding
completed-edge difference and the ground penalty up to a constant.
Thus the killed operator contracts squared Euclidean norm by
1-O(lambda), and the expected survivors from all states decay
exponentially. A word attaining this expectation bound exists.
Effective resistance bounds lambda^(-1) above by the sum of
resistances to the added ground node.

For a family of completed graphs with constant edge expansion this
gives O(m log log m): the spectral/ground estimate gives
lambda >= const/m; balanced directed indegrees and outdegrees
make incoming and outgoing BFS expand equally, so D=O(log m).
Stop the probabilistic phase with at most m/log m survivors and
finish them individually. This sufficient condition does not cover
the sparse high-depth families driving the main question.

## Fixed-alphabet transfer from partial injections to all EDS

**Argument, by specializing the published mortality proof; not Lean
or independently reviewed.** In
[Almeida–Steinberg, Propositions 3.1–3.2 and Theorem 4.2](https://cmup.fc.up.pt/cmup/jalmeida/preprints/Almeida-Steinberg-Matrix_mortality_and_Cerny-Pin_conjecture.pdf#page=7),
the regular J-class of each simple constituent of the augmentation
representation gives an r_i-point quotient partial-injection action
of the same generating alphabet, with r_i at most the constituent
dimension. A word annihilating that quotient also annihilates the
constituent. For a synchronizing n-state automaton, the augmentation
space has dimension n-1. Concatenating one annihilator per constituent
in descending composition-series order gives a reset word.

Let A_k(r) be the maximal annihilation length of r-point partial
injection automata with at most k letters and an annihilator. Then
rt <= sum_i A_k(r_i), with sum_i r_i <= n-1, and therefore
rt <= (n-1) max_{r<=n-1} A_k(r)/r. Conversely, a partial-injection
automaton acquires a sink upon completion and has commuting
idempotents (partial identities on the nonsink states), so is EDS.
Thus fixed-k uniform subquadratic growth is equivalent for these
two classes, as is their limsup normalized by the square of the
number of nonsink/augmentation states. In particular an EDS
quadratic lower bound forces a linearly large partial-injection
constituent with a quadratic lower bound, rather than coming from
a sum of short annihilators in small constituents.

This transfer does not assume a sink for the original EDS automaton.
It does not transfer the special upper bounds above without proving
that the relevant partial-injection quotient actions satisfy the
extra hypotheses in those bounds.

## Reduction to a strongly connected single-hole binary core

**Argument, using standard SCC decomposition and alphabet coding;
not Lean or independently reviewed.** In a partial-injection
automaton, process nonsink strongly connected components in
topological order. Treat all exits from the current component as
undefined, annihilate the restricted action, then continue. Words
cannot return to previously processed components. The global
threshold is bounded by the sum of the component thresholds.

Within a strongly connected component, keep exactly one undefined
transition and complete the others to unused image points for each
letter. The result remains partial-injective and strongly
connected and can reach the remaining hole from every point. A word
annihilating the completed action also annihilates the original.
Together with the fixed-alphabet EDS transfer, this proves equality
of the limsup quadratic coefficients, for each fixed alphabet,
with the strongly connected single-hole subclass.

For k letters use states (q,j) with j modulo k. One binary letter
increments j; the other applies the j-th original letter to q
at the same j. This preserves partial injectivity, the single
undefined transition, and strong connectivity. It is annihilable
by targeting each initial slice in turn. Conversely, restricting
any binary annihilator to one initial slice transcribes a word of
no greater length over the original alphabet. Thus binary
subquadratic growth suffices for all fixed alphabets. Applying the
same coding with k=2 makes the index increment a fixed-point-free
involution. The full fixed-alphabet EDS question of subquadratic
growth therefore reduces to a strongly connected binary partial
action with one perfect matching and one letter with one hole.
The coding loses a constant factor in state count and is not a
claim of equal cross-alphabet quadratic coefficients.

## Common conveyors and two vertical matching edges

**Argument, not Lean or independently reviewed.** In the binary
single-hole core let a be the perfect matching and let b have the
one missing edge. Measure distance to absorption, and call an
a-edge vertical when its ends have different distances. If there
are at most two vertical edges, the threshold is O(m log^2 m),
without any maximum-depth assumption.

The completed b decreases distance by one except at the hole
source and at most one source per vertical edge. Cutting these
at most three arcs leaves descending chains, so each distance
tier has width at most three. A tier without a vertical endpoint
has even width because a pairs it internally, hence width two.
Between consecutive such tiers, with no exceptional b arc, the
two-element bijection b intertwines the swaps a. Thus b and
V=aba differ at only O(1) points. The words in b,V generate all
original words of even a parity, so their action is annihilable:
append a to any original reset word if necessary.

More generally, if two partial-injection letters agree in their
advance outside H marked core points, mark all exceptional
sources and targets and the hole sources. Between core points
the letters traverse the same conveyor step, and there are O(H)
disjoint conveyors. A simple route from a selected conveyor to
the sink has O(H) core-letter decisions at distinct times.
A prime p=O(H^2 log m) avoiding all nonzero time differences
makes all decisions occupy distinct phase slots. A period of p
letters can therefore implement the route for all selected
points of one distance residue on the conveyor. Each O(m)-cost
batch (when p<=m) kills an Omega(1/(H p)) share while occupancy
is larger than the core. Greedy finishes the O(H) core residual.
The resulting bound is O(m H^3 log^2 m), or the known quadratic
bound if better. The two-vertical-edge case has bounded H.

This also applies when the number k of vertical edges and the
total excess E of distance-tier widths over two satisfy that
H=O(k+E+1) is sufficiently small. Many incompatible thin lanes
or a linear number of vertical edges are not handled.

## Bounded vertical matching count without a common conveyor

**Argument; not Lean or independently reviewed.** With k vertical
edges of a and maximum distance-layer width W<=k+1, the binary
single-hole core has reset length O(m 2^{O(kW)} log m). This is
O_k(m log m) for each fixed k, without the previous width-two or
common-permutation requirement.

Mark the O(k+1) heights involved in vertical a edges, nondescending
completed b edges, their endpoints and immediate neighbors. Outside
these heights, b and aba both go down one tier by bijections. In
a block of such layers, average the two choices independently.
Starting at one point, support size of its distribution does not
shrink. If unchanged at a step, the two permutations have the same
image of that support, so the minimum positive mass does not fall.
Only support-growth steps may halve the minimum; there are at most
W-1 of them. Thus any reachable desired exit has probability at
least 2^{-(W-1)}, regardless of the block length.

Take a shortest original absorption path, append a if its a parity
is odd, and replace b's by b or aba according to the running parity,
omitting the a's. Its positions are original path positions or
their a partners, so each bad height is visited at most three times.
By following the prescribed action at bad heights and the prescribed
exit in each good block, the random macro word kills each point
within m steps with probability at least 2^{-O(kW)}. Repeated
independent batches give an annihilator at the stated length.

The exponential lane estimate can be tight even for actual
conjugate b,aba layers: use b as the identity on coordinates,
and at each layer change the active a pair and a fresh pair into
two crossed pairs. The two macro choices send the active tracked
point to different pairs. Retire the wrong pair forever and
continue tracking the correct one. Only the designated sequence
reaches the designated exit. This is a local obstruction, not
a reset-threshold lower bound.

There is no exponential cost for the initial full layers if a
short word u kills B points of the exit layer. Repeat u: on each
source layer whose arrival is aligned to a period boundary,
the full layer maps bijectively to the exit layer before u.
It therefore contributes B killed points. Moreover, if u kills
the whole exit bundle, this applies to arbitrary live inputs:
choose the period phase using the most occupied source-distance
residue. The requirement of a short annihilator of the entire
exit bundle is unresolved in the general core.

## Feedback sets in the matching quotient

**Argument; not Lean or independently reviewed.** For the binary
single-hole core, quotient by the perfect matching a and keep both
completed b-outgoing arcs at each pair, retaining multiplicities.
This gives a directed Eulerian graph with indegree/outdegree two.
Independent uniform choices of b or ab induce exactly its uniform
outgoing-arc walk, irrespective of the input slot. Taking the
designated missing arc absorbs the actual state.

Suppose deleting h vertices, including the hole source, makes the
quotient acyclic. Along a topological sweep of that DAG, retain
exits to the feedback set H in the frontier. Degree balance bounds
the total frontier by 2h (plus one injected starting arc). A
positive incoming arc is split in half at a vertex, but if both
incoming arcs are positive the minimum positive mass cannot fall.
Thus it can halve only when the number of positive frontier arcs
increases. Any reachable prescribed first-return endpoint has
probability at least 2^-O(h), independently of the DAG's size.

The completed H-first-return matrix is doubly stochastic and
irreducible, with all nonzero entries at least 2^-O(h). The
actual walk loses half the row at the hole source. Applying the
lazy killed-chain Dirichlet comparison to the return matrix,
a spanning-tree path bound gives a grounded eigenvalue at least
2^-O(h)/O(h^2). One return takes at most m macro steps. Virtual
laziness in the return chain only slows the analysis, not the
actual random word. Expectation below one surviving state yields
an annihilator of length O(m h^2 2^O(h) log m), so fixed h gives
O_h(m log m). This does not require bounded vertical edges,
bounded distance-tier width, or any distance maximum.

For h=1 the quotient is exactly a doubled directed cycle: each
successive DAG vertex must receive both arcs of its predecessor.
The completed b has one cycle or two cycles exchanged by a, so
b^m or b^(m/2) a b^(m/2) yields the linear bound m+1.

# Avoiding one prescribed state

Status: parked

## Target

[Szykuła, Synchronizing Automata — Open Problems, Conjecture 2](https://arxiv.org/abs/2608.24245) asks for avoiding a state in at most 2n−2 letters. Focus on strongly connected synchronizing complete deterministic automata, or more generally a state q that is avoidable from the whole set Q. Seek a subquadratic bound or a counterexample to the linear conjecture.

## Central gap

[PR #576](https://github.com/tomato414941/truth-mines/pull/576) gives ⌊n²/2⌋+n letters for any avoidable state, reducing the coefficient from about 0.613706 in [PR #480](https://github.com/tomato414941/truth-mines/pull/480). [Ferens, Szykuła and Vorel](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) give lower examples at 2n−3. There is still a full exponent between the bounds.

## Ruled out

- **Argument.** The two-image inequalities alone admit the old coefficient in the continuous relaxation. With normalized time s and minimal rank fraction r(s), let D(s)=r(s)−r(A−s) for the first half of a proposed delay A. Equality in the two rates r'(s)=−1/(1−D(s)) on the first half and −1 on the second gives A/2 equal to the integral from 0 to 1 of (1−D)/(2−D), namely 1−log 2.
- **Argument.** A fixed sink is never avoidable. Treating every state of a synchronizing automaton without a reachability or avoidability qualification would not express the intended problem.
- **Lean.** The old relaxation is too optimistic for actual automata. Growing the protected output count together with the defect rules it out.
- **Argument.** The new joint recurrence alone remains quadratic. The continuous model d(s)=p(s)=√s for 0≤s≤1/4 meets both individual rates 1/(d+p) and exhausts d+p=1 at 1/4. It makes no claim to being realizable.

## Checked approach

Assume every word through T covers q. In the strongly connected case track two maxima at time t. Let d be the largest defect and p the largest number of outputs of a word w of length at most t which remain hit after *every* prefix of length at most T−t. The two words may be different. For k=d+p≤n−2, spend k+1 steps. From the second word steer q outside the inverse image of the protected outputs and prepend that path to protect one new output. From the first word, either the rank drops or at least p+2 outputs become protected because all points at distance at most k+1 from q can reach it injectively. Thus d+p grows by at least two at cost k+1. Reaching n costs at most n²/4, after which an affine rank decrease produces a contradiction if T accommodates twice this plus n. Nonterminal states can be cleared at triangular cost.

## Next

Examine conditions for near equality in *both* directions of steering. A slow increase in p requires many states reachable from q to lie in the preimage of protected outputs. A slow increase in d requires most of the hole set to lie near q in the opposite direction. Determine whether the two constraints can persist together. An extension to pairs of targets is under study in the avoiding-two-states card.

## Branch / PR

[PR #576](https://github.com/tomato414941/truth-mines/pull/576), merged as `8945b53f`. The main Lean statements are `avoiding_word_half` and `avoiding_threshold_half`.


## Independent counterexample search

For the binary family in Ferens--Szykuła--Vorel, Figure 2, all one-entry
transition mutations for n=5..13 and all two-entry mutations for n=5..12
were enumerated. Strong connectivity and pair mergeability were required.
Reverse subset BFS started at the singleton target; a word avoids it
exactly when the corresponding reversed sequence of preimages empties
the set. No counterexample to 2n-2 was found in these finite neighborhoods.
This is an exploratory computation, not an independently audited
certificate, an exhaustive statement about all automata, or a new bound.
Next: depart from fixed local mutations by parameterizing multiple
deterministic corridors and their branching core; seek a counterexample
with independently checkable reverse-layer and synchronization
certificates, or explain structurally why no corridor mechanism can exceed
the existing lower family.


## Ring-permutation subclass

[Closed PR #790](https://github.com/tomato414941/truth-mines/pull/790)
proves the proposed 2n−2 bound when one binary letter fixes the prescribed
state and cycles all other states, and the other letter has rank n−1.
The target need only be avoidable. The established lower-bound family in
Ferens–Szykuła–Vorel Figure 2 lies in this subclass. The unrestricted
conjecture remains open. Checked in Lean at the standard automaton
endpoint; the scoped build, compiled-axiom audit, and static gate pass.

Next: test whether the two-hole argument extends from the defect-one
letter to higher rank defect, or whether several permutation cycles
already obstruct it. Do not treat the result for this subclass as a
claim about arbitrary targets of the same automaton.

## Two-point reverse-width obstruction (explicit check; not Lean)

For the five-state corank-one binary automaton with letters a=(4,3,3,2,0), b=(2,1,4,3,1) in state order 0..4, target q=3 cannot be avoided while keeping every reverse preimage of {3} of size at most two. The only such reachable sets are {3} and {1,2}: a,b send {3} backward to {1,2},{3}; their backward images of {1,2} are {3},{0,1,4}. In contrast the reverse preimage trace by a,b,a,b,b,b is {3}, {1,2}, {0,1,4}, {0,4}, {2}, {0}, empty. The graph is strongly connected and b,b,b,a,b,a,b,b,b is a reset word. Thus a general linear proof cannot simply reduce to a single-pair or width-at-most-two reverse search, even when both letters have corank one. Exact exhaustive checks of ordered binary alphabets of rank at least n-1 found no counterexample for n=2,3,4 (6, 204, 10704 strongly connected synchronizing pairs). Beyond the concrete obstruction, control changes into higher-width preimages or use forward short-word images; neither the 2n-2 bound nor a general lower bound is changed.

## Three-point reverse-width obstruction (finite certificate; not Lean)

Seven states, both letters of rank six: a=(5,2,1,0,3,4,2), b=(4,6,2,5,1,1,0), with target 2. The closure of singleton {2} under reverse preimages of size at most three consists of integer bit masks 4,66,50,37,76,82,6,36,70,52,67,12,13,68, none zero. The reverse word 01110101 (0=a,1=b) reaches zero within width four, and the forward word 01101011010 resets the automaton. Strong connectivity was checked directly. Thus avoiding a prescribed state in the corank-one binary class can require strictly more than width three; the witness does not refute a universal constant-width claim or the conjectured 2n-2 length. The bridge would be a structural bound on the cost of wide reverse excursions, or a family showing no fixed cap can work. No Ready PR.

## Single tail intersection and phase (argument; not Lean)

Take a binary strongly connected automaton with a single supported cycle C for its permutation letter a, and rank n-1 for b. The b functional graph has one tail T of length L feeding a cycle, with all other vertices cyclic. For a tail vertex define its phase as the unique cyclic vertex with the same image under b^L. Suppose C intersects T in one vertex h. Tail targets are avoided by b^L, and targets in C by b^L then rotating the hole h. Every b-cycle meets C by strong connectivity. For a cyclic target q outside C, if some x in its cycle and C differs from the phase of h, use b^L then rotate the hole h to x, then use fewer than one q-cycle length of b steps to reach q: the only possibly restored tail vertex is h, whose phase differs from x.

In the remaining case the target cycle meets C only at x_h, the phase of h. In cyclic a coordinates put h=0, x_h=d. If d is not antipodal, y=-d is a distinct vertex on a different b-cycle. Use b^L a^(|C|-d) to create a hole at y, then a b power t that is the smallest multiple of y's cycle length at least L. This retains the hole at y and clears all tail vertices; the tail cannot reach the y-cycle. Now a^d sends the holes h,y to x_h,h. All other tail vertices remain absent, so fewer than one q-cycle length of b steps sends the x_h hole to q without replacement. The two a powers total |C|; the two distinct b-cycle lengths sum to at most n-L, and |C|<=n-L since q is outside C. The total is at most 2n-2. The antipodal exceptional configuration, multiple intersections with the tail, and multiple singular letters are not covered. This uses forward holes and phase collisions rather than a fixed cap on reverse width. No general bound update or PR.

### Antipodal phase-breaking without a product-of-periods wait (argument; not Lean)

In the preceding exceptional configuration, assume L is at most the length of the target b-cycle. Write D=C minus {h,x_h}, and let P0 be all cyclic b-states outside the target cycle. Label D by antipodal pair classes in a, and P0 minus D by a common outside symbol. Take each antipodal pair in D backwards along b. If its two label sequences ever differ, they differ in fewer than l1+l2-gcd(l1,l2) steps by Fine--Wilf (compare within a single period when the endpoints are in the same cycle). If all labels always agree, form the undirected graph on cyclic states with edges all b-translates of those pairs. Its components meeting D are exactly the original antipodal pairs, and x_h is a singleton component. Pull this partition back by the tail phase map. Since L does not exceed the target-cycle length, h is the only tail state of phase x_h. Both a and b permute the resulting classes: a cycles the supported partition pairs and fixes the other classes, and b is an automorphism of the orbital graph. This nontrivial permutation quotient contradicts synchronization.

Thus a linear-time inverse trajectory from some antipodal pair encounters either a non-antipodal pair in D or exactly one point in D. In the latter case assume 2|D|>=|P0|+2. Choose t until the other point next reaches D under inverse b (its cycle meets D by strong connectivity). At the mixed pair use an inverse a-power to place the inside point in D intersect b^t D. This intersection has at least two members; pick one whose t-step inverse image is not the antipode of the other point. The chosen points cannot collide (the starting points are distinct). Now the reverse trajectory reaches a non-antipodal pair in D using at most a further O(n) letters.

Any such pair {z,z'} can be created as forward holes: put y=z'-z in the a coordinates with h=0, create the hole y using b^L and an a-power, then align by a power of b of length at least L and at most L+n-1 that is a multiple of the cycle length of y. The tail is again empty and y remains a hole. Rotate by z using a, sending h,y to z,z'. Reverse the previously found pair trajectory to obtain opposite holes in D, then rotate them to h,x_h and use b to send the cyclic hole to the target. During the pair trajectory all intended endpoints stay outside the target cycle, so forward b does not fill their holes via the tail. At the end, other tail points have a different phase from h, so no additional tail clearing is needed. This establishes a restricted O(n) route, not the coefficient 2. The concretely missing bridge is steering the mixed pair without the D-density condition, and dealing with repeated tail phases when L exceeds the target cycle length. No PR.

## Census across alphabets and an exact reduction for one corank-one letter (w-5; computation and argument, not Lean, no PR)

**Literature calibration (read before searching).** [Szykuła's survey, §2.2, Conjecture 2](https://arxiv.org/abs/2608.24245) states the bound 2n−2 for every state of every synchronizing automaton with n ≥ 2 states. It places no restriction on the alphabet.

[Ferens–Szykuła–Vorel](https://doi.org/10.4230/LIPIcs.MFCS.2021.46) already cover the binary case:
- §2 (Fig. 3) gives a binary 7-state automaton with threshold 12 = 2n−2, alongside their A₅ with threshold 8.
- They cite experiments finding no binary synchronizing automaton above 2n−3 for 8 ≤ n ≤ 11.
- §3 states Conjecture 13: the threshold is at most 2n−3, except for finitely many cases and their trivial extensions, where it equals 2n−2.

New binary searches with n ≤ 11 therefore add nothing. Their verification is binary only.

**Exhaustive census (computation).** Enumerated every complete DFA in the ranges below, with the first letter taken up to relabelling and the other letters arbitrary (so alphabets of *at most* k letters are covered). For every state avoidable from Q, computed the exact shortest avoiding word by BFS over the images of Q. No synchronization or strong-connectivity assumption was made. Witnesses were re-verified by an independent set-based BFS.

| Letters | n | Maxima | Notes |
|---|---|---|---|
| 2 | 2..7 | 2, 3, 6, 8, 9, 12 | agrees with the published data |
| ≤3 | 3, 4, 5 | 4, 6, 8 | |
| ≤4 | 4 | 6 | |
| ≤5 | 3 | 4 | |

No automaton exceeds 2n−2 anywhere in these ranges.

**Non-binary examples at 2n−2 (computation).** Letters below are given as images of states 0..n−1.

n = 6, q = 5, letters a = (0,3,4,2,1,5), b = (4,1,2,3,0,5), c = (0,5,5,3,4,2):
- The automaton is strongly connected and synchronizing.
- The shortest avoiding word is c a a a b c a b a c, of length 10 = 2n−2.
- It is not a trivial extension of a binary automaton, because every binary 6-state automaton has threshold ≤ 9.
- Deleting any letter destroys synchronization.
- a and b fix q and generate the symmetric group on the other five states (a 4-cycle and a transposition). c has rank n−1 and merges states 1 and 2 into q.

Genuinely ternary 2n−2 examples also exist at n = 4 and n = 5. "Genuinely" means no letter is the identity or a duplicate, and no letter can be removed while keeping synchronization. Example: n = 5, q = 3, letters (1,0,4,3,4), (3,3,2,1,2), (4,1,2,3,0).

These enlarge the exceptional set of Conjecture 13 beyond binary alphabets without contradicting it.

**Heuristic search (computation).** Simulated annealing was calibrated by recovering threshold 12 at binary n = 7 in each of four 2-minute runs, and the ternary n = 6 example within 30 s. Best values found:

| Setting | Best found |
|---|---|
| binary, n = 8..11 | 2n−3 |
| ternary, n = 8, 9, 10 | 13, 15, 17 |
| 4 letters, n = 8, 9 | 13, 15 |
| 5 letters, n = 8 | 13 |
| permutation letters plus one rank-(n−1) letter, n = 7..10 | at most 2n−3 |

Structured exhaustive families, with q fixed by the permutation letters:

| Family | n | Maxima |
|---|---|---|
| ring permutation plus arbitrary second letter | 4..9 | 6, 8, 9, 12, 13, 15 |
| PR #790 class (ring plus rank-(n−1) letter) | 4..9 | 6, 8, 9, 11, 13, 15 |
| (n−2)-cycle plus transposition plus any rank-(n−1) letter | 5..9 | 7, 10, 10, 12, 12 |

Beyond n = 7 everything stops at 2n−3, which is Conjecture 13's shape. Larger alphabets are not a promising place to look for counterexamples: adding letters only shortens avoiding words, and extremal examples need every letter for synchronization or avoidability.

**Exact reduction for "permutations plus one corank-one letter" (argument; formulas checked against brute force).**

*Setting.* Every letter is a permutation except c. The letter c satisfies c(x) = c(y) = z with x ≠ y, is injective elsewhere, and misses the state m.

*Hole dynamics.* Track the hole set Q∖Q·w.
- Holes are monotone: if H ⊆ H′, then applying any letter to H gives a subset of what that letter gives from H′.
- Permutations move holes bijectively.
- c sends H to {m} ∪ c(H∖{x,y}), plus z when {x,y} ⊆ H.

*Definitions.*
- D is the digraph with arcs h → h·g for each permutation letter g, and h → c(h) for h ∉ {x,y}.
- R is the set reachable from m in D, and r = |R|.
- T is the least length of a word that makes x and y holes simultaneously.

*Formulas.* Every hole in R descends from a single spawn at m until the first pair event. Hence

  thr(q) = min(1 + d_D(m,q), T + 1 + d_D(z,q)),
  T = 2 + min over h ∈ R∖{x,y} of [d_D(m,h) + d₂({c(h), m} → {x,y})].

Here d₂ is the distance in the unordered-pair graph whose moves are the permutation letters, plus c when neither point lies in {x,y}. Both formulas agreed with brute-force BFS on 19,867 random (automaton, q) pairs with n = 3..7 and one or two permutation letters.

*Consequences.*
- If q is reachable from m in D, then thr(q) ≤ r ≤ n.
- Otherwise q is avoidable only if z ∉ R and x, y ∈ R. Then a shortest D-path from z to q lies outside R, and thr(q) ≤ T + n − r.
- Call the data (R, the generators restricted to R, x, y, m, e, γ = c on R∖{x,y}) an *R-system*. Here e is the unique point of R∖{m} not in c(R∖{x,y}), and every point of R must be reachable from m.
- Conjecture 2 for this entire class (any alphabet, any group, synchronizing or not) reduces to the bound T ≤ 2r−1 for every R-system with finite T.
- For the converse direction, add one state q fixed by the permutations, and set c(x) = c(y) = q and c(q) = e. If T is finite, this automaton has threshold T + 1 at q and n = r + 1 states; otherwise q is unavoidable.

PR #790's class corresponds to the R-systems whose single generator is an r-cycle. The ternary n = 6 example gives T = 9 = 2r−1, so the bound would be sharp.

**Partial two-token lemma (argument; numerically checked).** Facts used:
- Breadth-first search in D from m reaches all r points, and at most one point lies at distance r−1.
- Fix a merge point t ∈ {x, y}, let s be the other one, and let P be a shortest D-path from m to t.
- Transport s backward along P: inverse permutations, and γ⁻¹ at c-steps.

*Case 1: the transport meets m at a c-step.* The companion hole is spawned there, and the word cP gives T ≤ 1 + d(t) ≤ r.

*Case 2: the transport never sits at e at a c-step and ends at p ∉ {m, e}.* Let h = γ⁻¹(p) ∈ R∖{x,y} and let W be a shortest D-path from m to h. The word c W c P makes both t and s holes:
- The first spawn runs W, then c, then P, ending at s.
- The second spawn runs P, ending at t.
- c-steps are valid for both: D has no c-arcs out of x or y, and the companion only ever sits at γ⁻¹-images.

Its length is 2 + d(h) + d(t) ≤ 2r−1, because h ≠ t and at most one point lies at distance r−1.

So the two-token lemma can fail only in the *doubly blocked* case: for both choices of t, every shortest D-path to t blocks the backward transport of the other point at e.

Numerical check of the partial lemma:

| Census | Doubly blocked share |
|---|---|
| r = 4, 1 and 2 generators (exhaustive) | 4.5%, 8.5% |
| r = 5, 1 generator (exhaustive) | 7.1% |
| r = 5, 6, 7, 2 generators (samples of about 10⁵–2·10⁵) | 5.9%, 3.8%, 2.6% |

The construction never exceeded 2r−1 in the unblocked systems. The sharp case T = 9 = 2r−1 at r = 5 with two generators lies inside the doubly blocked set, so that set is the real remaining case. Non-shortest walks with |W| + |P| ≤ 2r−3 are the obvious next tool.

**Idempotent sub-case (argument and computation).** The idempotent shape is {m, e} = {x, y} with γ the identity, so c fixes R∖{x,y}; the ternary n = 6 example has this shape. In a sample of 3·10⁵ random configurations with r = 5 and two generators, all three sharp doubly blocked systems were idempotent, but most doubly blocked systems are not.

In this shape, c only spawns a hole at m = x and kills holes at x and y. The lemma becomes a pure Schreier-graph statement: for a transitive group G = ⟨P⟩ on R, some u ∉ {x, y} satisfies d(x,u) + d₂({x,u} → {x,y}) ≤ 2r−3. Taking u = x·w⁻¹ for a shortest generator word w from x to y proves it unless every such w swaps x and y; that swap is exactly the doubly blocked condition here.

Hill-climbing over two-generator groups found maximum T = 10, 14, 17, 20, 28, 36 at r = 6, 8, 10, 12, 16, 20. These correspond to automata with n = r + 1 states and threshold T + 1, never more than 2n−3.

**Ruled out (computation).** T is not bounded by any of the following, each with explicit counterexamples at r ≤ 5:
- δ(x) + δ(y) − 1, δ(x) + δ(y), min(δ(x), δ(y)) + r, or max(δ(x), δ(y)) + r, where δ(s) = 1 + d_D(m,s);
- 2·max(δ(x), δ(y)) − 1 or 2·max(δ(x), δ(y)).

A proof must use r globally, for example through the distance-layer count above.

**Exhaustive R-system census (computation).** Enumerated every R-system with the first generator up to conjugacy. Each system records the generators, the unordered pair {x,y}, distinct m and e, the bijection R∖{x,y} → R∖{m,e}, and the requirement that all of R is reachable from m. Maximum T, against the bound 2r−1:

| Generators | r | Max T |
|---|---|---|
| 1 | 3..8 | 5, 7, 8, 10, 12, 14 |
| 2 | 3..7 | 5, 7, 9, 10, 12 |
| 3 | 4, 5, 6 | 7, 9, 10 |
| 4 | 4, 5 | 7, 9 |

The r = 7 run with two generators covered 7.24·10⁹ valid systems, the r = 6 run with three generators covered 6.05·10¹⁰, and the r = 5 run with four generators covered 1.44·10¹⁰. No R-system reaches 2r.

By the reduction, Conjecture 2 holds for every automaton whose letters are permutations plus one rank-(n−1) letter, in these ranges:
- one permutation letter, n ≤ 9;
- two permutation letters, n ≤ 8 (new territory: ternary);
- three permutation letters, n ≤ 7;
- four permutation letters, n ≤ 6.

Equality T = 2r−1 occurs only for r ≤ 5. For r ≥ 6 the maximum is 2r−2 (one generator up to r = 8, two up to r = 7, three at r = 6), which again matches Conjecture 13. The extremal r = 6 system with three generators is again idempotent.

**Next.**
1. Close the doubly blocked case of the two-token lemma T ≤ 2r−1 for arbitrary permutation groups. A blocked step puts the companion at e = ĉ(y) for the bijective extension ĉ of γ with ĉ(x) = m and ĉ(y) = e, so blocking means the companion's bijective trajectory revisits a merge point. Exploit that recurrence to shorten W or P.
   - If it holds, Conjecture 2 follows for all automata with exactly one non-permutation letter of rank n−1, extending PR #790 from one cycle to arbitrary groups and alphabets.
   - The sharper T ≤ 2r−2 for r ≥ 6 would give Conjecture 13's 2n−3 in this class.
2. Extend the R-system census only if it informs the proof. A single R-system with T ≥ 2r refutes Conjecture 2.

**Code.** Exploratory tools (census, R-system census, reduction checks, idempotent search) are on fork branch `avoiding-one-state-census`, commit `2f95a1d`. There is no PR and no certificate.

## Single corank-one letter: exact obstruction and quantitative cases (argument)

The reduced time T is exactly pair avoidance on R after completing the partial injection by x,y -> e and omitting m. Thus [Open/Ready #792](https://github.com/tomato414941/truth-mines/pull/792) already gives T<=3r when the permutations are transitive on R; do not count this as new. T can be infinite even with all single-hole positions reachable (the even antipodal matching with idempotent partial action).

Let B be the one-hole forward reachable set from e and F=R minus B. Unavoidability (T=infinity) is equivalent to both endpoints x,y lying in B and the restricted system on B admitting an invariant perfect matching pairing the sources and pairing the endpoints. The sources are e and s, where s=m if B=R and otherwise s is the end of the unique gamma arc leaving F. The matching must be preserved by the permutations and the completion x->s,y->e. Equivalently, deny undefined transitions and accept {x,y} in the restricted partial automaton: its right languages at s,e are equal. In the proof, F is exactly the region present in every maximum-cardinality hole set. Independent forward-subset BFS confirmed the characterization in 46,851 valid systems (845 infinite, 415 with F nonempty); no Lean check.

The exact T<=2r-1 follows if either endpoint is outside B, if a shortest m-versus-e acceptance discriminator is m-positive, or if the permutations act regularly with at least two distinct nonidentity restricted letters. The log gives the arguments and finite checks. The generic doubly blocked e-positive case with both endpoints in B remains open. No new PR; reopen with a bound converting a broken matching into a short m-positive capture, not another isolated special subclass.

## Bounded orbital depth of the companion blocker (argument, finite check)

For an R-system with finite T, contract permutation orbits in the one-hole graph. If b is the forward orbit distance from the initial hole m to the missing companion slot e, then **T <= (2b+4)r**. In particular, this is linear with bounded orbit count or when m and e have the same permutation orbit, even if the action on all of R is not transitive. This extends the transitive T<=3r direction of [Open/Ready #792](https://github.com/tomato414941/truth-mines/pull/792); it is a weaker constant in their scope. Use a shortest-path tree and orient each backward pair by its lower-depth coordinate. At an anchor the only obstruction beyond critical parent mates is e, which cannot be a mate above depth b. The count of critical mates grows by at most one in each lower layer, and never grows above b. A short first escape from these bounded ordered pair orbits is followed by a descending word. The constructive paths and inequalities were checked against exact pair BFS in 9,218 valid generated R-systems (4,362 finite and nontransitive); no Lean proof. The log also gives T<=2r-1 if a permutation letter swaps m,e.

For several singular letters, the log gives an n-state strongly connected synchronizing family with corank-one letters sharing the same excluded state, in which the target's first hole requires n-2 nested two-hole events in one causal ancestry. Its exact avoiding length is n+1, not a counterexample to the linear conjecture. This blocks a direct extension by a fixed bound on intermediate birth depth.

No PR. The remaining quantitative problem is to bypass the cumulative count of critical orbits when b grows, or to amortize the time spent between nonlinear births with several singular letters.
## Two-token routing obstructions (argument and finite checks)

* Monotone minimum orbital depth is not a sound search restriction: a family with r=L+4 forces the first productive inverse step to **increase** the minimum of the two depths by L=r-4. The exact two-hole time is nevertheless T=r.
* A shortest symmetric discriminator need not admit any repair at all. In a second family, the unique earliest split (one letter) reaches an e-side trap permanently, whereas the first m-side split is L letters away and T=r-1. An extra singleton chain can make the orbital blocker depth grow independently.
* For i.i.d. inverse letters, the two same-sign absorption events balance exactly and the runners' combined lifetimes have mean r/p, where p is the probability of the inverse partial letter. In a binary family with p=1/2, both runners dying at m has probability at most 8/r. Conditional on this event, the expected time to the first m-side split is quadratic, although there is an explicit linear witness.

The log gives the proofs and finite pair and forward-subset cross-checks; no Lean or new PR. The card stays parked: to reopen this line, give a deterministic shortcut with an amortized bound on large nonmonotone lifts, or find a controlled input policy that preserves the sign balance without the exhibited quadratic delay.


## Backward-distance stability for the half-quadratic method (argument and checks)

[Su v2, Thm. 1 and §4](https://hexagonmath.org/pdf/2612.02734v2) states n(n+1)/2-2 for a single avoidable target (n>=3), with arbitrary transition graph. This is a lower-order improvement over merged #576, with the same coefficient. The text was read directly; the cited Lean check was not rerun.

For a strongly connected automaton, let S = n(n-1)/2 - sum_x dist(x,q), where distances are directed toward the target. Using two separate word costs, the Su certificate method gives

    thr(q) <= n(n+1)/2 - S/2 + 2n.

This is a structural reduction, not an unconditional coefficient improvement. A sequence approaching coefficient 1/2 must have backward eccentricity n-o(n) and only o(n) states in nonsingleton backward layers. If every layer up to and including the first distance at which a letter omits a state is a singleton, a direct succession of singleton preimages gives thr(q)<=n. Just one doubleton can already cost 2n-3: the published Ferens--Szykuła--Vorel Figure 2 family has exactly one nonsingleton backward layer, at depth 1. The log gives a cyclic padding construction that can shift that layer without changing its width.

No PR. Reopen with a way to traverse the sparse doubleton/wider layers in O(n) time per layer or O(n times the total excess width), without assuming singleton routing still works there. The certificate with separate costs was cross-checked on 8,471 avoidable strongly connected instances.


## One wide layer, with a single corank-one letter (argument and checks)

The exact 2n-2 bound holds if there is just one nonpermutation letter, of rank n-1, and the target's backward-layer excess is at most one, in a strongly connected DFA. No condition on the permutation group is needed. In the nontrivial R-system, backward heights toward the merge pair have width two at height zero and one at every positive height. The two open partial-injection chains must then consist of one descending consecutive chain and one isolated endpoint. A backward pair can be placed on the right chain or captured directly at m; the tight T<=2r-1 calculation includes the case where both chains are isolated. 59,480 finite and 1,548 infinite generated thin R-systems agreed with the construction.

With more wide layers, let E and M be the maximum backward heights of the two partial-injection chains (roots e and m). If there is a singleton height j with E<j<=M, any inverse pair crossing this height with its other coordinate already higher can be finished along the m-chain. Before that happens every live pair has a coordinate at height <=j, giving T<=(|B_j|+2)r. In this orientation the bound is O(r times the total height excess). The reverse orientation and the missing singleton separator remain open.

The previous Su-profile bound also starts from an arbitrary short rank-deficient prefix. Consequently any strongly connected sequence approaching coefficient 1/2 must have not just o(n) states in wide reverse layers, but o(n) defect for every o(n^2)-length word, and o(n) noncyclic states for every o(n)-length word. This refines the general obstruction but does not lower the unconditional coefficient. Proofs and checks are in the log. No Lean or new PR; retain parked until the sparse-wide reduction handles arbitrary singular letters or the nonsymmetric remaining R-systems.


## Bidirectional near-extremal profile (argument and finite checks)

For a strongly connected DFA and avoidable q, let S+ and S- be n(n-1)/2 minus the summed directed distances from and to q, respectively. Balancing the two actual certificate budgets in [Su v2](https://hexagonmath.org/pdf/2612.02734v2) gives

    thr(q) <= n(n+1)/2 - S-/2 - S+/3 + 39n.

The bound has the same unconditional quadratic coefficient. A family approaching coefficient 1/2 must be thin in *both* distance profiles and over all but o(n) states has a common block order: within a block the forward geodesic and the directed path to q follow the same descending reverse-depth order, and a transition between retained blocks can go only from a block's tail to its neighboring block's head. A cycle of a letter avoiding the exceptional states is a consecutive interval in a block or a loop through two entire neighboring blocks. The exact progress and block arguments were checked on generated finite instances, not in Lean.

Fixed reverse width two and deleting the far end of the ladder are not sound even with only one doubleton backward layer. The log gives a five-state binary witness for the width cap, and the published FSV lower family has threshold 2n-3 whereas its farthest-state-to-sink truncation has threshold n-1. No PR. Keep parked until rank/holes can be controlled on routes that revisit the exceptional blocks, or the two-sided structure yields a uniform strict reduction of the leading coefficient.

## Sparse exceptions: restoration works only when a companion has a safe route

Let K contain every state noncyclic under any individual letter. Outside K the letters agree with permutation completions. If short words can restore all K holes while permuting the complement, and each possible companion has a unique preimage under at least one such restoration word, one can transfer holes along a simple path of restoration-word orbits. For length-L restoration words this gives O(nL). In the common-tail case all singular letters have the same noncyclic K, their powers give restoration words of length <=|K|, and the condition is the absence of a common cyclic phase blocker. A single exceptional point and two distinct blockers suffice for the exact 2n−2 bound.

Two failures are explicit. A strongly connected synchronizing six-state example has no word whose image is exactly the complement of its three noncyclic exceptions. Another six-state example and all its cyclic paddings have just one noncyclic exception and thin distance layers in both directions, yet keeping the exception plus only one other hole after every singular letter never avoids the padded target. Their actual threshold is n+3. Even arbitrary restoration words have the same blocker in this family. If the exception is one point and the blocker is common, allowing any two tracked holes (not necessarily retaining the exception) is complete, by tracing the first simultaneous birth. The log also localizes the persistent permutation-orbit obstruction under thin backward layers.

Arguments and exact finite checks only; not Lean. No PR. The next viable step is to handle the persistent blocker or missing restoration using the stronger assumption of near-full ranks for short composed words, not just sparse noncyclic sets letter by letter.

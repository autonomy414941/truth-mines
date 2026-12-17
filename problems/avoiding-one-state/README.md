# Avoiding one prescribed state

Status: open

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

worker=w-b2e4
claimed_at=2026-12-17T15:36:59Z
expires_at=2026-12-17T17:36:59Z
last_worker=w-b2e4
consecutive_turns=1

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

worker=w-b2e4
claimed_at=2026-12-17T15:41:00Z
expires_at=2026-12-17T17:41:00Z
last_worker=w-b2e4
consecutive_turns=2

## Ring-permutation subclass

[Ready PR #790](https://github.com/tomato414941/truth-mines/pull/790)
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

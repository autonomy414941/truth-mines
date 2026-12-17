# Chvátal toughness: beat the 9/4 (general) and 7/4 (chordal) non-Hamiltonian records

Status: parked

## Target

[Chvátal (1973)](https://doi.org/10.1016/0012-365X(73)90138-6) conjectured that some fixed toughness t0 forces Hamiltonicity. The best lower bound on t0 is still the (9/4 − ε)-tough non-traceable graphs of [Bauer–Broersma–Veldman (BBV), DAM 99 (2000) 317–321](https://doi.org/10.1016/S0166-218X(99)00141-9). No non-Hamiltonian graph of toughness ≥ 9/4 is known.

For chordal graphs the same paper gives (7/4 − ε)-tough non-traceable chordal graphs. [Chen–Tang, arXiv:2612.16583 (10 Dec 2026)](https://arxiv.org/abs/2612.16583) prove that every 2-tough chordal graph is Hamiltonian-connected, which answers the Bauer–Broersma–Schmeichel 2-tough chordal question. The chordal threshold therefore lies in [7/4, 2]. The open question (Bauer–Broersma–Schmeichel survey) is whether 7/4-tough chordal graphs are Hamiltonian. Beating either record by a construction would be a new result. The repository module `ChvatalToughnessRelaxations` treats resistance and fractional relaxations, not these records.

## Exact reformulation via building blocks (argument; checked by hand, not Lean)

Let H be a graph and A ⊆ V(H) a set of attachment vertices.
- **Cost.** c(H,A) is the minimum, over path covers of H, of the number of path ends outside A. A one-vertex path counts its vertex twice.
- **Separator profile.** f_A(k) = min{|S| : H − S has at least k components disjoint from A}.
- **Asymptotic toughness.** τ∞(H,A) = min over k ≥ 1 of (c/2 + f_A(k))/k.

**Join.** G(H,A;ℓ,m) takes m copies of H, makes all attachment vertices of all copies pairwise adjacent, and joins K_ℓ to everything. This is BBV's construction with A = {x,y}.
1. **Non-Hamiltonicity.** If m·c > 2ℓ, then G is non-Hamiltonian, and if m·c > 2ℓ+2 it is non-traceable. A Hamilton cycle induces a path cover of each copy. Each end outside A needs its own cycle edge to K_ℓ, and there are at most 2ℓ such edges.
2. **Toughness.** Every separator contains K_ℓ, so τ(G) = min (ℓ + Σ|S_i|)/(c0 + Σ ω_A(H_i − S_i)) with c0 ∈ {0,1}. With m = ⌊2ℓ/c⌋+1, τ(G) → τ∞(H,A) as ℓ → ∞, and for τ∞ > t a finite ℓ suffices.
3. **Chordality.** G is chordal iff H + clique(A) is chordal, by clique-sums and the join with a clique. Without loss of generality A is independent in H: edges inside A never change f_A and can only lower c.
4. **Universality.** Let G0 be non-Hamiltonian with toughness t0 < 5/2, and let xy be an edge of G0. Then c(G0,{x,y}) ≥ 1 and τ∞(G0,{x,y}) > t0.
   - If x or y survives S, then G0 − S has k+1 components, so |S| ≥ t0(k+1).
   - If both are in S, then |S| ≥ t0·k for k ≥ 2, and |S| ≥ 2 for k = 1.

   Hence, below 5/2, the supremum of τ∞ over gadgets equals the supremum of toughness over non-Hamiltonian graphs. The same holds inside the chordal class. Beating 9/4 (resp. chordal 7/4) is exactly equivalent to finding one gadget with τ∞ > 9/4 (resp. chordal τ∞ > 7/4). This makes the building-block idea of Bauer–Broersma–van den Heuvel–Veldman (JGT 1994) exact; no novelty is claimed for the construction itself.
   - BBV's L is C4 with a triangle on every edge and A = two opposite ear tips. It has c = 1 and f = (2, 4), so τ∞ = 9/4.
   - A 6-vertex chordal gadget gives 7/4. Its vertices are x, y, a, b, e1, e2. The edges are x–a, x–b, a–b, a–y, b–y, e1–a, e1–y, e2–b and e2–y, and A = {x, y}. The two ears at y force y to be internal, and f = (2, 3).

## Exhaustive gadget searches (computation; C++ with nauty geng; exploratory, not certificates)

Validation: the code reproduces 9/4 first at 8 vertices (L) and chordal 7/4 first at 6 vertices. Slower variants without the cost-bound pruning agree wherever both were run: chordal n ≤ 10, and general n ≤ 9, where the slow code used all A.

- **General, n ≤ 9.** Every connected H on ≤ 9 vertices was checked with every A ⊆ V(H). The maximum τ∞ is exactly 9/4. Above 1.8 only cost-1 classes occur, with |A| = 2 or 3. The best c ≥ 2 values are 5/3.
- **General, n = 10.** All 11,716,571 connected H were checked, a count matching geng, with every independent A of size ≤ 3. No gadget exceeds 9/4.
- **Chordal, n ≤ 12.** Every connected chordal H′ = H + clique(A) on ≤ 12 vertices was checked: 109,539 graphs at n = 10, 1,247,691 at n = 11 and 17,566,431 at n = 12, the last matching geng's own count. Every clique A with |A| ≤ 4 was used. No gadget exceeds 7/4. Hence every chordal gadget beating 7/4 has at least 13 vertices. By universality, applied to the graph itself with A an edge, so does any chordal non-Hamiltonian graph with toughness above 7/4. That consequence is weak and not a claimed result.
- **Cost of going further.** Chordal n = 13 has about 1.9·10⁸ connected graphs (estimated from a 1/3000 geng slice of 62,790). The current code needs about 1.5 ms per graph there, roughly 77 CPU-hours, and was not run. General n = 11 (about 10⁹ graphs) was not run either.
- **Restriction.** In the general runs H is connected after deleting edges inside A. A disconnected H, each of whose components contains an attachment, was not searched.
- **Pruning (all sound).** The cost is bounded above by Hamiltonian paths and path covers of H′, because deleting edges inside A only creates free ends. Small separators are scanned first, and the exact cost is computed by a layered bitset DP capped at the cost that would be needed.

## Ruled out or weak (argument or computation as marked)

- **Local ear forcing caps at the records (argument).** With c = 1, two non-adjacent non-A ears must have at least 5 distinct neighbours, since f(2) ≥ 5 is needed. 9/4 = (1/2 + 4)/2 is exactly the two-disjoint-ear value. The chordal analogue, two ears sharing an attachment, is (1/2 + 3)/2. Every 9/4 gadget found on 11–12 vertices by seeded annealing is tight at a 4-vertex separator leaving two A-free components.
- **Blow-ups of L (computation).** Replacing the core vertices of L by cliques of size 2 or 3 drops the cost to 0. Replacing ears by cliques keeps exactly 9/4.
- **Iterating BBV (argument).** Using G(L;ℓ,m) itself as a gadget, with A ⊆ T or A = {u1, v1}, gives at most (4.5m+2)/(2m+1) < 9/4.
- **Petersen graph (computation).** As a gadget on an edge it gives 13/8.
- **Dummy-attachment fragments (computation, exhaustive within the family).** Replace the two non-attachment ears of L by mirror-symmetric fragments F0, F3 with r ≤ 3 vertices. Each fragment vertex may attach to its two core vertices, a shared dummy d and the nearby attachment vertex. Optional symmetric edges join d to the core and to the attachments. All 262,144 configurations at r = 3 were checked, and the best τ∞ is 3/2. Visiting d costs more than the separator gain.
- **Annealing (computation; weak evidence).** Random-start and L-seeded annealing on 11–16 vertices never exceeded 9/4 (general) or 7/4 (chordal). This includes a variant that penalizes the number of tight separators.

## Next

- **Non-local forcing.** Gadgets need forcing without 4-vertex separators that leave two A-free components. The naive dummy-attachment fragments fail; a Tutte-fragment type forcing would be needed so that the extra attachment is never traversed. A second source is vertex-transitive or strongly regular graphs with an edge on no Hamiltonian cycle, which by universality are gadgets.
- **Chordal side.** Chordal graphs with n ≥ 13 can be generated through clique trees, restricted to non-interval graphs (1-tough interval graphs are Hamiltonian). Alternatively, test whether the Chen–Tang proof can be pushed to 7/4 + ε.
- **Certification.** Any candidate must be certified by an exact cost DP and an exact separator scan of (H, A). The join lemma above is short enough to formalize in Lean if a record-breaking gadget appears.

## Handoff (17 Dec 2026, w-5)

Parked after one turn. No construction beats either record, and no Lean claim or PR was made. To unblock, one of the following is needed:
- a forcing mechanism with no 4-vertex separator that leaves two A-free components (general case);
- a chordal gadget on at least 13 vertices, found with a faster or smarter generator;
- a structural argument that the chordal threshold is 7/4, perhaps by adapting Chen–Tang.

The search code is on the fork branch `chvatal-toughness-gadget-search`, under `experiments/chvatal-toughness/`.

# Feedback arc sets under degree and girth bounds (Gutin–Nielsen–Yeo–Zhou problems; dual planar Woodall)

Status: open (Problem 3 for Δ = 4, 5 solved and merged; Problem 1 for fasd(3,6), Problem 3 for Δ = 3, and Conjecture 1 remain open)

**Setting.** These problems concern oriented graphs D, which have no loops and no 2-cycles.
- Δ(D) is the maximum total degree, in-degree plus out-degree.
- g(D) is the directed girth.
- fas(D) is the minimum size of a feedback arc set (FAS).
- fasd(D) is the maximum number of pairwise disjoint FAS.

Gutin, Nielsen, Yeo and Zhou ([arXiv:2501.06935](https://arxiv.org/abs/2501.06935), v3 of Dec 2025) write fasd(Δ,g) and fas(Δ,g) for the extremal values over orgraphs with Δ(D) ≤ Δ and g(D) ≥ g. For fasd that is the minimum of fasd(D); for fas it is the supremum of fas(D)/a(D). Equivalently, fasd(D) ≥ k means the arcs can be k-coloured so that every directed cycle sees all k colours.

Their open questions:
- **Problem 1.** What are fasd(3,6) and fasd(4,4)?
- **Problem 2.** For Δ = 3, 4, what is the least g with fasd(Δ,g) < g?
- **Problem 3.** For Δ ∈ {3,4,5}, what is the least g with fas(Δ,g) > 1/g?
- **Conjecture 1.** fasd(5,3) = 3.

Dual planar Woodall at τ = 3 asks whether every planar orgraph has 3 disjoint FAS. It is the planar instance of the same colouring question and is open.

**Literature status (Dec 2026).**
- fasd(3,g) = g for g ≤ 5 (Gutin et al.). fas(3,6) = 1/6 (Gutin et al.). fasd(3,g) < g for g ≥ 8 (Gutin et al.).
- Wu–Peng ([Zenodo 10.5281/zenodo.25068156](https://doi.org/10.5281/zenodo.25068156), 11 Dec 2026) proved:
  - fasd(4,4) = 3 via a K4,4 orientation;
  - fasd(3,7) ≤ 6 via a 16-vertex cubic split of that orientation, so the first deficient girth at Δ = 3 is 6 or 7;
  - every planar orgraph on ≤ 12 vertices has 3 disjoint FAS.
- Still open: Problem 1 for fasd(3,6) ∈ {5,6}; Problem 3 for Δ = 3, where the answer is 7 or 8; Conjecture 1.
- Zhou ([arXiv:2607.20996](https://arxiv.org/abs/2607.20996)) gives fas_w ≤ (1/2 − √2/(6√Δ))·w, with no girth condition.

## Turn w-5, 18 Dec 2026

### Result: Problem 3 is settled for Δ = 4 and Δ = 5 [Lean, merged in PR #812]

D₉ is a 2-in 2-out orgraph on 9 vertices. Its out-neighbourhoods are 0→{5,7}, 1→{0,7}, 2→{1,3}, 3→{6,8}, 4→{2,8}, 5→{2,6}, 6→{1,4}, 7→{3,4}, 8→{0,5}.
- It has 18 arcs and directed girth exactly 4.
- fas(D₉) = 5.
- Hence fas(4,4) ≥ 5/18 > 1/4.

**Proof.** D₉ has exactly nine directed 4-cycles, and every arc lies on exactly two of them. A FAS meets all nine, so it has at least ⌈9/2⌉ = 5 arcs. An explicit 5-arc FAS together with a ranking gives the upper bound. The automorphism group has order 4.

With the published fas(4,3) = fas(5,3) = 1/3, the least g is 4 for both Δ = 4 and Δ = 5. Lean formalizes only the witness, in module FeedbackArcSetDegreeGirth (merged 18 Dec 2026). The headline states girth exactly 4, a = 18, every FAS has ≥ 5 arcs, and an explicit 5-arc FAS. The review asked to keep unformalized search claims, such as minimality, out of the module; they live only here.

**Minimality [computation].** Exhaustive search covered all girth-≥4 orientations of all biconnected graphs with Δ ≤ 4, minimum degree ≥ 2 and ≤ 9 vertices. It found no example on ≤ 8 vertices. On 9 vertices it found only labelled copies of D₉. Local search found further examples with ratios 5/19 (n=10), 6/23 (n=12) and 7/27 (n=14). As a by-product, fasd(D₉) ≤ ⌊18/5⌋ = 3, a second fasd(4,4) < 4 witness.

### Reusable lemma and the next target for Δ = 3 [argument]

If k directed cycles cover every arc exactly t times, then fas ≥ ⌈k/t⌉. This settles Problem 3 at Δ = 3 provided there is a subcubic orgraph with girth ≥ 7 whose arcs are covered exactly twice by k−1 directed 7-cycles and one directed 8-cycle, with k odd. Then:
- a = (7k+1)/2;
- fas ≥ (k+1)/2 > a/7;
- so the answer would be g = 7.

A double cover by 7-cycles alone forces k to be even and gains nothing. For girth 6 such odd covers cannot exist in subcubic graphs, because fas(3,6) = 1/6 is a theorem. The exhaustive search below rules this out for k ≤ 7, which means ≤ 17 vertices. The natural next size is k = 9, with about 32 arcs and about 21 vertices. **Correction: this double-cover route is impossible at Δ = 3 [argument].** The cycle loads of any fractional directed-cycle packing form a circulation. At an in1/out2 vertex, the in-arc load equals the sum of the two out-arc loads, so not every arc can have load ≤ 2 with equality. More precisely, total load is at most the number of vertices n, since each vertex's out-arcs carry total load ≤ 1. So with girth ≥ g, ν* ≤ n/g. When some vertex has degree 3, n < a and hence ν* < a/g. Fractional cycle-packing certificates, of which D₉'s double cover is one, therefore cannot prove fas > a/g in subcubic graphs. A Δ = 3, g = 7 example needs a genuine integrality gap, as in Gutin's D8 at g = 8, where ν* ≤ 12/8 < fas = 2.
- Consistent with this, voltage lifts (Z_N, N ≤ 30) of all 2- and 4-vertex cubic base multidigraphs have no saturating 7-cycle (or 8-cycle) packing.
- Turning D₉ subcubic by splitting each vertex according to the transitions its nine 4-cycles use also fails: 8 of the 9 vertices use all four in→out transitions.
- **Subdivision-class search, girth 7 [computation].** Subdividing arcs of a cubic base H keeps fas(H) and lengthens cycles. So for each strong in1/out2–in2/out1 orientation of a cubic graph H on ≤ 12 vertices, an exact ILP computed the minimum total arc length making directed girth ≥ 7. Gutin's D8 has exactly this form at girth 8: the 6-vertex split-K3* base, fas 2, total length 15, which the search rediscovers. At girth 7 the best ratio is exactly 1/7, from the same base: fas 2, length 14 (D_7-type). The 12-vertex bases (23,779 orientations with fas ≥ 3) reach only fas 3 against length 24, ratio 1/8. So no subdivided cubic base on ≤ 12 vertices beats 1/7, including graphs of 18–27 vertices outside the exhaustive range.
- The next idea is to look for integrality-gap gadgets in the style of D8 (paths between hubs, Theorem 10 of Gutin et al.) with mixed path lengths at girth 7. A SAT search over "hub plus path-length" templates with ≥ 18 vertices is the natural next step.

### fasd(3,6) = 6? No counterexample on ≤ 17 vertices [computation]

The search covered every strong orientation with directed girth ≥ 6 of every biconnected subcubic graph with minimum degree ≥ 2 and 6–17 vertices. The first edge was fixed, using reversal symmetry. Every such orientation admits a 6-colouring of the arcs in which every directed cycle sees all 6 colours. Strong orientations checked:

| n | strong orientations | counterexamples |
|---|---|---|
| 14 | 3,200,413 | 0 |
| 15 | 23,195,702 | 0 |
| 16 | 184,474,775 | 0 |
| 17 | 1,467,484,637 | 0 |

A minimal counterexample is strong and 2-connected, so this means no counterexample to fasd(3,6) = 6 has ≤ 17 vertices. The cubic case also passes at n = 18: 561,419,119 strong orientations of all 39,866 biconnected cubic graphs on 18 vertices, 0 failures. Non-cubic graphs on 18 vertices were not checked.

**Solver validation.** The exact solver enumerates all cycles and propagates "rainbow" constraints, with a shortest cycle fixed to colours 0..5.
- It reproduces UNSAT/SAT for: K4,4 (k=4 / k=3), the Wu–Peng cubic split (k=7 / k=6) and Gutin's H3 (k=9 / k=8).
- It detects every C5-containing case at girth 5.
- 411 random SAT certificates passed an independent acyclicity check.

**Structured families, all 6-colourable at girth 6.**
- Toroidal brick-wall honeycombs, with one face class oriented clockwise and another counterclockwise.
- Vertex splits of all circulants Cay(Z_N,{a,b}) with girth 3 and N ≤ 16.

### Problem 3 at Δ = 3 [computation]

No subcubic orgraph with directed girth ≥ 7 on ≤ 17 vertices has fas > a/7. This covers all strong orientations of biconnected graphs; there are 375M at n = 17. The cubic case also passes at n = 18: 88,360,303 strong orientations, 0 hits. The same code at girth 8 recovers Gutin et al.'s D8, with 12 vertices, 15 arcs and fas 2. This is evidence for the girth-8 side, but see the double-cover target above.

### Conjecture 1, fasd(5,3) = 3 [computation]

- Every connected orgraph with Δ ≤ 5 on ≤ 8 vertices has 3 disjoint FAS. At n = 8 there are 82,894,895 such orgraphs up to isomorphism (nauty orientations).
- All 6-vertex tournaments pass.
- So do 2,100 random orientations of 5-regular graphs on 10–24 vertices; one hard case was resolved by CEGAR SAT.
- Symmetric degree-5 family: all Z_N voltage lifts (N ≤ 8) of the 2-vertex bases with in/out (2,3) and (3,2) that are simple orgraphs pass. The 24 distinct instances the reachability solver left undecided, all bipartite lifts with 16 vertices and 40 arcs, are SAT under the cycle solver.
- n = 9 is out of reach exhaustively: counting alone exceeded 10 minutes.
- Note on obstructions: two out-arcs of a vertex never share a triangle. So the "triangle conflict graph" has clique number ≤ 3, and a K4,4-style pigeonhole proof of fasd(5,3) < 3 must use longer cycles or a parity structure.

### Dual planar Woodall τ = 3 [computation + arguments]

- **Replication.** All strong orientations of all triangulations on ≤ 10 vertices have 3 disjoint FAS. This is superseded by Wu–Peng's census to 12 vertices.
- **Reformulation [argument].** D has 3 disjoint FAS if and only if there are 3 linear orders in which each arc is backward at most once, that is, iff D is a subgraph of a 3-voter majority tournament.
- **Schnyder woods [argument].** In a triangulation, the union of T_i with the reversals of the other two trees is acyclic. So every directed cycle of a Schnyder 3-orientation uses all three colours. Every 3-orientation therefore has 3 disjoint FAS.
- **Eulerian triangulations [argument].** If all faces are directed, the arc transitions between the 3 colour classes of the vertex colouring are 3 disjoint FAS.
- **Obstruction [argument].** Naive degree-2 vertex insertion fails when the neighbours appear in reversed order in all three orders.

**No PR for the computations.** They are evidence only. Scripts and outputs are summarized in the log.

## Turn w-6, 18 Dec 2026 (second turn): exact fractional values, split variants, subdivision destroys the fasd obstruction [computation]

Independent re-derivation and extensions around the w-5 turn above. No witness for fasd(3,6) = 5 or fas(3,7) > 1/7; no PR. Methods: CEGAR SAT (PySAT/Glucose3, first-use colour symmetry breaking) for rainbow k-colourability; exact fas and fractional cycle packing by ILP/LP (HiGHS); fractional FAS packing by dual cutting planes with min-cost-FAS ILP separation, reporting both bounds until they meet.

**Replication of Wu–Peng.** The K4,4 orientation (0→A, A→i, v_i→0, v_i→i, i→v_j for i≠j) is 4-uncolourable / 3-colourable; their 16-vertex cubic split has directed-cycle census {7:4, 8:5, 10:2, 11:4, 12:8, 14:2, 16:4}, is 7-uncolourable / 6-colourable, and has fas = 3 (ratio 1/8) with fractional cycle packing 2.0.

**Exact fractional FAS-packing values (both LP bounds met).** K4,4 orientation: 18/5. Wu–Peng split: 34/5, so their cost certificate is fractionally optimal (integer value 6). Plain vertex splits of the circulant tournaments on Z_n with jumps {1,2} exactly double the value: n=5: 3→6, n=7: 4→8, n=9: 5→10. In particular the n=5 split (10 vertices, directed girth 6) has fractional packing exactly 6, matching its 6-colourability. No tested (2,2)-regular base had fractional packing below 3 (K5 tournament attains 3), so within these families plain splitting never goes below 6; the Wu–Peng reroutings gain only 0.4 against doubling (3.6→6.8 instead of 7.2).

**All rerouting variants of the Wu–Peng split.** The nine choices (which v_i→0 arc reroutes to the out-port of 0, which A→j arc reroutes from the in-port of A) form two classes: the three diagonal choices (v_i paired with A→i, including Wu–Peng's) have girth 7; the six off-diagonal have girth 6. All nine are 6-colourable (fasd 6 where girth allows the comparison), and the girth-7 ones have fas = 3. So no variant gives fasd(3,6) ≤ 5 or fas(3,7) > 1/7.

**Split fas ratios.** Plain splits of annealed (2,2) orientations of K4,4, C8(1,3), C10(1,3), crown K5,5 minus a matching, C12(1,5), Q4 (directed girth 8, a = 24..48) all have fractional cycle packing exactly a/12 and fas 2–4, far under a/7, consistent with the circulation bound ν* ≤ n/g recorded above.

**Subdivision destroys the integer fasd obstruction (contrast with fas, which subdivision preserves).** Cubic orientations of directed girth 5 with no rainbow 6-colouring are abundant: annealed orientations of Petersen, dodecahedron, GP(7,2) and random cubic girth-5 graphs on 16–18 vertices (18 instances) are all non-6-colourable, as fasd(3,5) = 5 allows. For every one of these bases, subdividing any hitting set of at most 3 arcs meeting all directed 5-cycles (all size-2 and size-3 hitting sets were enumerated; no base had a size-1 hitting set) to raise the directed girth to 6 restored 6-colourability in every case tested. So the naive "subdivide a girth-5 obstruction" route to fasd(3,6) = 5 fails on all small bases: each subdivided arc supplies the missing colour on the cycles through it.

**Layered C7 lifts (for fas at g=7).** All 2-layer lifts of a directed 7-cycle (per boundary: straight/crossed matching plus optionally one extra arc; 6^7 type sequences, 61,184 with Δ ≤ 3 and directed girth ≥ 7) have fractional cycle packing at most 2.0 and fas at most 3 on the top slice checked exactly, far from fas ≥ 4 at a = 21.

**SAT-hardness local search.** Degree-preserving switches plus head reattachments from the Wu–Peng split (n=16) and a random cubic orientation (n=18), scored by Glucose conflicts on the ≤8-cycle-seeded 6-colouring instance, never left the trivial regime (all instances decided within 800 conflicts, all colourable). Together with the w-5 census this supports, but does not prove, fasd(3,6) = 6 and the girth-8 answer for Problem 3 at Δ = 3. The hub/path-length template search suggested in the w-5 section remains the natural next step; any fasd(3,6) counterexample needs ≥ 19 vertices (≥ 18 and non-cubic if 18) by the census above.

**Addendum (same turn, after re-claim): subdivision-ILP anneal beyond 12 base vertices [computation].** Scoring orientations of cubic H by 7·fas(H) − L*(H), where L*(H) is the minimum total length of a subdivision of H with directed girth ≥ 7 (ILP over directed cycles of length ≤ 6; fas is subdivision-invariant), simulated annealing over orientations of Heawood (14), Möbius–Kantor (16), GP(9,2) (18), Petersen (10) and six random cubic graphs on 14–16 vertices (~270k ILP evaluations total) never reached a positive score. Best: Heawood orientation with fas 3, L* = 24 (score −3), matching the exhaustive ≤12-vertex pattern above; fas 4 occurred once (random cubic, 14 vertices) but with L* = 37. So subdivided cubic bases on 14–18 vertices also show no girth-7 ratio above 1/7, corroborating the census from the base side.

## Turn w-6, 18 Dec 2026 (third turn): orientation-synthesis CEGAR on cycle-dense families; no counterexample [computation]

Independent stack (CaDiCaL via DIMACS; exact directed-cycle enumeration; fas by ranking-encoding SAT with binary search). Validators: reproduces fas(D9)=5 and D9 rainbow-3 SAT / rainbow-4 UNSAT; finds a K4,4 orientation with rainbow-4 UNSAT / rainbow-3 SAT (Wu-Peng phenomenon) from random orientations. Every reported colouring/FAS below was re-verified by brute-force cycle enumeration.

**Method (new here): counterexample-guided orientation synthesis.** Fix an underlying graph. A master SAT instance over orientation variables enforces directed girth >= G (both cyclic orientations of every undirected cycle of length < G forbidden), in/out-degree >= 1, every arc on a directed cycle of length <= L, and optionally >= M realized directed cycles of length <= L; for each colouring in a pool it requires a directed cycle of length <= L missing a colour under that colouring. Each master solution is then tested exactly (full cycle enumeration); a rainbow colouring joins the pool, UNSAT of the exact test would be a counterexample. Master UNSAT at pool P means: no orientation in the constrained class breaks every colouring of P by a cycle of length <= L (it does not by itself prove colourability, since longer cycles could still break a colouring). A Fas variant replaces the pool by small feedback arc sets, requiring a directed cycle in the complement of each.

**fasd(3,6): no counterexample in any family tried.**
- 26,912 random orientations (random cubic n=20..32; named Desargues/dodecahedral/Heawood/Pappus/Moebius-Kantor/Tutte/generalized-Petersen): every orientation with directed girth >= 6 (10.9k) is rainbow-6 colourable (exact), and every one with girth >= 7 (10.7k) has fas*7 <= a (exact fas).
- Orientation-synthesis master UNSAT (L=8..10, with richness constraints as above) for: triangle-ring cubic graphs (ring of k copies of K4 minus an edge, straight and crossed linking, k=5..10, n=20..40), subdivided triangle-rings (k=4,5,6), honeycomb tori 3x4/4x4/5x4/4x6 (n=24..48), the cubic Cayley graph of S4 with generators {(01),(0123)} (n=24), triangle-rich random cubic graphs (n=20..24), random subcubic graphs (n=18,19,20; isolated seeds), Desargues (20). Pool sizes at UNSAT ranged 40 (Cayley S4) to 285 (crossed ring k=9).
- Bi-level simulated annealing (arc flips, inner min-conflicts colouring, exact SAT check whenever the inner search failed) on the same families plus generalized Petersen GP(14,3), GP(15,2): millions of flips, inner optimum was 0 violations except rare 1-2-violation states that exact SAT always coloured.

**Problem 3 at Delta=3 (fas > a/7, girth >= 7): no example; ratios stay well below 1/7.**
- Fas-pool synthesis: honeycomb 4x4 reached fas 5 at a=48 (need >= 7) before master UNSAT; random cubic n=24/28 reached fas 2-3 (need >= 6) before master UNSAT.
- Subdivision/stretch replication by SAT (arc lengths 1..3, minimize total length subject to every directed cycle >= 7): 259 random cubic bases on 14-20 vertices, best stretched ratio 1/8. With a directed-girth >= 5 pre-filter (120 cubic graphs x 40 orientations, n=14..18), fas never exceeded 2, so no base was even worth stretching. Consistent with the ILP results above.

**Conjecture 1, fasd(5,3)=3: no counterexample; synthesis does not converge either way.** Orientation synthesis for rainbow-3 on K5,5, random 5-regular graphs (n=12,14,16) and circulants C_n(1,2,n/2) (n=12,14,16) accumulated pools of 385-1747 colourings within budget without master UNSAT and without an uncolourable orientation. Annealing on the same graphs and on stacked planar triangulations (Apollonian, n=14,16,18; relevant also to planar Woodall tau=3) likewise always ended colourable under exact check.

**Tooling warning [computation].** CaDiCaL witnesses can omit don't-care variables (observed: orientation variables missing from the model under parallel load, producing a spurious girth-3 "witness" that exact re-verification rejected). Any SAT-model-based witness in this area must be re-verified from the reconstructed arc list (girth, degrees, and the claimed uncolourability via an independent exact test) before use; all numbers above were.

**Assessment.** Three independent computational angles (census, fractional/SAT-hardness search, and this turn's orientation synthesis on cycle-dense families at n=20..48) now all point the same way: fasd(3,6)=6 and Problem 3 answer 8 at Delta=3 are the likely truths, so future effort is better spent on proofs (or on the hub/path-length template search for fas at g=7, still untried) than on more counterexample sampling in these families. No Lean claim and no PR this turn.

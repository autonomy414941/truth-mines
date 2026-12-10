# Diameter of six-dimensional polytopes with thirteen facets: 414 of 486 cases refuted

Write $\Delta(d,n)$ for the largest diameter of the graph of a $d$-dimensional polytope with $n$
facets. The Hirsch conjecture asked whether $\Delta(d,n)\le n-d$. It is false in general, but it
holds for $n-d\le 6$, and for $n-d=7$ it was known in dimensions up to 5. In dimension 6,
$\Delta(6,13)\in\{7,8\}$, and Bremner, Deza, Hua and Schewe reduced $\Delta(6,13)=7$ to showing
that no simple 6-polytope with 13 facets has two vertices at distance exactly 8 on no common
facet. This experiment splits that into 486 path types and refutes 414 of them; 72 remain.

**Results.** Every refutation below ends in an unsatisfiability proof checked by cake_lpr, a proof
checker verified in HOL4.

1. All 10 path types of $(6,12,7)$ and all 3,059 of $(5,12,8)$ are refuted. This rechecks the
   published bounds $\Delta(6,12)\le 6$ (Bremner and Schewe) and $\Delta(5,12)\le 7$ (Bremner,
   Deza, Hua and Schewe) with checked proofs.
2. 414 of the 486 path types of $(6,13,8)$ are refuted. The other 72, listed by
   [check_certificates.py](check_certificates.py), are the hardest: in every attempt each ran for
   more than three hours without a checked proof, either because it was stopped or because the
   checker ran out of memory.

**What the remaining 72 types would give.** If they are refuted too, then $\Delta(6,13)=7$, and:

1. Every polytope of dimension $d\le 6$ with $d+7$ facets has diameter at most 7, the Hirsch
   bound. The bound is attained for $d=5$ and $d=6$.
2. $\Delta(7,14)\le 8$, so every polytope with seven more facets than its dimension has diameter
   at most 8. The current bound is 9.
3. The $d$-step conjecture for $d=7$, $\Delta(7,14)=7$, holds exactly when no simplicial
   7-polytope with 14 vertices has two disjoint facets at distance exactly 8. A shortest path
   between such facets would have one of the 20 types in
   [paths/d7-n14-k8.txt](paths/d7-n14-k8.txt).

## Where the problem stood

| $n-d$ | known before this experiment | source |
| ---: | :--- | :--- |
| $\le 5$ | Hirsch bound holds | Klee and Walkup (1967) |
| $6$ | Hirsch bound holds: $\Delta(6,12)=6$ | Bremner and Schewe, [arXiv:0809.0915](https://arxiv.org/abs/0809.0915v3), Exp. Math. 20 (2011) |
| $7$ | $\Delta(4,11)=6$; $\Delta(5,12)=7$; $\Delta(6,13)\in\{7,8\}$; $7\le\Delta(7,14)\le 9$ | Bremner and Schewe; Bremner, Deza, Hua and Schewe, [CCCG 2011](https://cccg.ca/proceedings/2011/papers/paper44.pdf) and [Optim. Methods Softw. 28 (2013)](https://doi.org/10.1080/10556788.2012.668906) |
| $8$ | $\Delta(4,12)=7$ | Bremner, Deza, Hua and Schewe |

The upper bounds for $\Delta(6,13)$ and $\Delta(7,14)$ in the table follow from $\Delta(5,12)=7$
and the inequality $\Delta(d,2d+j)\le\Delta(d-1,2d+j-1)+\lfloor j/2\rfloor+1$ for $0\le j\le 3$
of Klee and Walkup, which Bremner, Deza, Hua and Schewe quote as Property 1. In the CCCG paper
they add that $\Delta(6,13)=7$ would follow "if the still underway computations for remaining
8-paths keep on showing unsatisfiability for $(d,n)=(6,13)$"; its abstract, like Hua's 2010
abstract ([CMS summer meeting](https://www2.cms.math.ca/Events/summer10/abs/pdf/co-wh.pdf)),
speaks of "strong evidence that $\Delta(6,13)=7$". The journal version determines
$\Delta(4,12)=\Delta(5,12)=7$ and states the bounds $\Delta(6,13)\le 8$ and $\Delta(7,14)\le 9$,
but no further exact value.
Francisco Santos's survey [arXiv:1307.5900v1](https://arxiv.org/pdf/1307.5900v1) (Theorems 4.1
and 4.5 in the PDF; the HTML rendering numbers them differently) lists every pair $(d,n)$ for
which $\Delta(d,n)$ was known in 2013; $(6,13)$ and $(7,14)$ are not among them.
Neither the search recorded in [prior-work.md](prior-work.md) (arXiv, OpenAlex, Hexagon, Zenodo,
GitHub, the Palomar registry, isitsolved.com and watched repositories of other automated
result searches) nor the 25 works that OpenAlex listed on 6 December 2026 as citing
either Bremner paper (filter `cites:W2048994963|W2086847284`, saved in
[citing-works.tsv](citing-works.tsv)) contains a later determination. Earlier that day the same
filter also returned the CCCG version itself and a 2010 German account of Santos's counterexample.

From above, the $d$-step conjecture $\Delta(d,2d)\le d$ fails for $d=43$
([Santos](https://arxiv.org/abs/1006.2814v3)), $d=20$
([Matschke, Santos and Weibel](https://arxiv.org/abs/1202.4701v2)) and $d=19$ (Świrszcz et al.,
[arXiv:2502.05199](https://arxiv.org/abs/2502.05199v1), from a 5-prismatoid with 24 vertices and
width 6). A Hexagon preprint by Venkatesh
([hexagon:2611.01335v2](https://hexagonmath.org/2611.01335v2), declared primarily AI-generated)
gives counterexamples with $d=14$ and $d=15$. [Chen and Wiebe](https://arxiv.org/abs/2611.38348v1)
showed that none of the 4,091 topological prismatoids of Criado and Santos, candidates for
counterexamples in lower dimension, is realizable. The search found no smaller counterexample and
no proof for $d\ge 7$. As far as it shows, the $d$-step conjecture is open for $7\le d\le 13$ if
the $d=14$ example stands, for $7\le d\le 14$ if only the $d=15$ example stands, and for
$7\le d\le 18$ otherwise. This experiment does not change this range.

## Method

### Reductions

All polytopes are bounded. $\Delta(d,n)$ is attained by a simple polytope (perturb the facet
inequalities), and polarity turns a simple $d$-polytope with $n$ facets into a simplicial
$d$-polytope with $n$ vertices whose graph becomes the facet-ridge graph: facets are adjacent when
they share $d-1$ vertices. Two vertices of the simple polytope lie on no common facet exactly when
the two polar facets share no vertex.

1. *(Klee and Walkup)* $\Delta(d,d+m)\le\Delta(m,2m)$ for all $d$ and $m\ge 1$; see Kim and Santos,
   [arXiv:0907.1186](https://arxiv.org/abs/0907.1186v2), Theorem 3.2.
2. *(Monotonicity)* $\Delta(d,n)\le\Delta(d,n+1)$. Cutting off a vertex $w$ of a simple polytope
   by a hyperplane close to it adds one facet and replaces $w$ by a simplex; contracting that
   simplex gives back the old graph, and contraction does not increase distances, so two vertices
   other than $w$ are at least as far apart as before.
3. *(Bremner, Deza, Hua and Schewe, Lemma 1)* If $\Delta(d-1,n-1)<k$ and no simple $d$-polytope
   with $n$ facets has two vertices at distance exactly $k$ that lie on no common facet, then
   $\Delta(d,n)<k$. *Proof.* If $u,v$ are at distance at least $k$, let $w$ be the vertex at
   distance $k$ from $u$ on a shortest path to $v$. If $u$ and $w$ lay on a common facet $F$, then
   $F$ is a simple $(d-1)$-polytope with at most $n-1$ facets whose graph is a subgraph, so by 2
   their distance would be at most $\Delta(d-1,n-1)<k$.
4. *(Klee and Walkup, quoted as Property 1 by Bremner, Deza, Hua and Schewe)*
   $\Delta(d,2d+j)\le\Delta(d-1,2d+j-1)+\lfloor j/2\rfloor+1$ for $0\le j\le 3$.
5. *(Wedge, Klee and Walkup)* $\Delta(d,n)\le\Delta(d+1,n+1)$.

### The computation

Fix $(d,n,k)$. Suppose a simplicial $d$-polytope $Q$ with $n$ vertices has two disjoint facets at
distance exactly $k$ in the facet-ridge graph. Move the vertices slightly so that no $d+1$ of them
lie on a hyperplane; facets of a simplicial polytope survive small perturbations, so the
facet-ridge graph does not change. Then:

- The signs $\chi(B)=\operatorname{sign}\det\bigl((1,p_b)\bigr)_{b\in B}$ of the
  $(d+1)$-subsets $B$ of vertices are all nonzero and satisfy the three-term
  Grassmann–Plücker relations: for a $(d-1)$-set $S$ and points $a,b,c,e$ outside it, the three
  products $\chi(Sab)\chi(Sce)$, $-\chi(Sac)\chi(Sbe)$, $\chi(Sae)\chi(Sbc)$ are not all equal,
  because the corresponding products of determinants sum to zero.
- A $d$-set $T$ is a facet exactly when $\chi(T,x)$ has the same sign for every vertex $x\notin T$.
- A shortest path $P_0,\dots,P_k$ between the two facets consists of facets, consecutive ones share
  $d-1$ vertices, ones at index distance at least 2 share at most $d-2$ (otherwise there is a
  shortcut), and $P_0\cap P_k=\emptyset$.

Relabel the vertices so that the vertices of $P_0$ are numbered $0,\dots,d-1$ in the order in
which they first leave the path and the others $d,d+1,\dots$ in the order in which they first
enter it. The
result, or the result for the reversed path, is one of the *path types* listed in
[paths/](paths). For a type, [encode_path.py](encode_path.py) writes a CNF formula with a
variable for each sign $\chi(B)$, a variable "$T$ is a facet" for each $d$-set, and variables
"$T$ is within distance $j$ of $P_0$" for $j<k$. Its clauses say: the three-term relations hold;
a $d$-set whose signs agree is a facet; the $d$-sets of the path are facets; $P_0$ has the other
points on its positive side (reversing all signs keeps everything else); reachability spreads from
$P_0$ across shared $(d-1)$-sets to facets; and $P_k$ is not within distance $k-1$. The signs,
facets and distances of $Q$ satisfy every clause. So if every type gives an unsatisfiable formula,
no such $Q$ exists.

With the argument `ridges` the writer adds three families of clauses that also hold for $Q$: a
facet has every other vertex strictly on one side; each $(d-1)$-subset of a facet lies in a second
facet; and no $(d-1)$-set lies in three facets. The last two hold because the boundary of a
simplicial polytope is a pseudomanifold: every ridge lies in exactly two facets. This formula has
more clauses, so refuting it also rules out the type, and the solver refutes it faster (twice as
fast on type 60 of $(6,13,8)$). The certificate tables record which formula each type was
refuted with (`encoding` is `base` or `ridges`).

The formulas are unsatisfiable for

| $(d,n,k)$ | types | role |
| :--- | ---: | :--- |
| $(6,12,7)$ | 10 | reproduces $\Delta(6,12)\le 6$ (Bremner–Schewe), with $\Delta(5,11)=6$ |
| $(5,12,8)$ | 3,059 | reproduces $\Delta(5,12)\le 7$ (Bremner–Deza–Hua–Schewe), with $\Delta(4,11)=6$ |
| $(6,13,8)$ | 414 of 486 | new; all 486, with $\Delta(5,12)=7<8$, would give $\Delta(6,13)\le 7$ |

and Reduction 3 turns each of the first two lines into the stated bound. For $(6,13,8)$ only the
published value $\Delta(5,12)=7$ would be needed besides the formulas.

### What all 486 types would give

$\Delta(5,12)=7$ and Reduction 5 give $\Delta(6,13)\ge 7$. If all 486 formulas of $(6,13,8)$
are unsatisfiable, Reduction 3 with $\Delta(5,12)=7<8$ gives $\Delta(6,13)\le 7$, so
$\Delta(6,13)=7$. The three consequences stated at the top follow from that value as below.

*Corollary 1.* For $d\le 6$, Reduction 5 gives $\Delta(d,d+7)\le\Delta(6,13)=7$. The values
$\Delta(5,12)=\Delta(6,13)=7$ attain it.

*Corollary 2.* Reduction 4 with $d=7$, $j=0$ gives $\Delta(7,14)\le\Delta(6,13)+1=8$, and
Reduction 1 gives $\Delta(d,d+7)\le\Delta(7,14)$ for every $d$. Bremner, Deza, Hua and Schewe
noted that $\Delta(6,13)=7$ would give $\Delta(7,14)\le 8$ in this way.

*Corollary 3.* The 7-cube gives $\Delta(7,14)\ge 7$, so $\Delta(7,14)\in\{7,8\}$. If
$\Delta(7,14)=8$, Reduction 3 with $k=8$ and $\Delta(6,13)=7<8$ gives a simple 7-polytope with
14 facets and two vertices at distance exactly 8 on no common facet; its polar has two disjoint
facets at distance exactly 8, and a shortest path between them has a type in
[paths/d7-n14-k8.txt](paths/d7-n14-k8.txt), whose completeness is checked like the others below.
Conversely, two disjoint facets at distance 8 give $\Delta(7,14)\ge 8$.

## How the computation is checked

- **The list of path types is complete.** [enumerate_paths.py](enumerate_paths.py) lists one
  representative per type. Each labelled path with $P_0=\{0,\dots,d-1\}$ comes from exactly one
  directed canonical form $c$, in $d!\,(n-d)!/(n-u(c))!$ ways where $u(c)$ counts the vertices
  used, so the list predicts the number of labelled paths. A separate brute-force counter in C,
  [count_labelled_paths.c](count_labelled_paths.c), which uses no canonical forms, counted them.
  The two numbers agree for every case: 10,368,000 labelled paths for $(6,12,7)$,
  3,395,952,000 for $(5,12,8)$, 3,458,246,400 for $(6,13,8)$ and 1,016,064,000 for $(7,14,8)$
  ([labelled-counts.txt](labelled-counts.txt)).
- **The formulas are the intended ones.** [encode_path_second.py](encode_path_second.py) was
  written from a written specification without the first writer's code, and so were its ridge
  clauses, later. Both writers produced byte-identical files for every certified type, in the
  encoding recorded for it.
- **Every refutation has a checked proof.** CaDiCaL 3.1.0 solved each formula and
  wrote an LRAT proof, which [cake_lpr](https://github.com/tanyongkiam/cake_lpr) (commit
  `033aad5`), a checker compiled by CakeML from a proof verified in HOL4, accepted with the output
  `s VERIFIED UNSAT` ([certificates/](certificates)). The solver is not trusted. cake_lpr keeps
  every clause index a proof adds, so its memory grows with the length of the proof. The first
  types had their proofs streamed into a checker with a 2 GiB heap while the solver ran. Proofs
  of 23 of the longest types (21 of $(6,13,8)$, 2 of $(5,12,8)$) were rejected because the
  checker ran out of heap; after that, proofs were compressed to disk and checked after solving,
  a few at a time per machine, with larger heaps (up to 16 GiB), and 7 of the 23 were then
  accepted.
  The accepted proofs took 236 hours of solving and checking in all (0.2 for $(6,12,7)$, 52 for
  $(5,12,8)$, 185 for $(6,13,8)$), on three shared machines and several rented cloud machines.
  The slowest accepted type, 42 of $(6,13,8)$ in the base encoding, took 4.5 hours. Rejected
  and stopped runs are not counted; the certificate tables keep only the accepted row of each
  type. A first run checked the proofs with `lrat-check` from drat-trim; it was discarded, because
  `lrat-check` at commit `2e3b2dc` accepts an empty clause whose hints reach no conflict
  ([drat-trim issue 42](https://github.com/marijnheule/drat-trim/issues/42)).
- **Controls.** On random integer polytopes with exact rational determinants
  ([verify_real_polytopes.py](verify_real_polytopes.py)): the true signs, facets and distances
  satisfy every clause, and the path's type is in the list; a walk that is not a shortest path
  violates exactly the final clause; a path through a non-facet violates a clause; random signs
  violate a Grassmann–Plücker clause; the true assignment satisfies the ridge clauses, and marking
  one facet as a non-facet violates one of them. [checker_controls.sh](checker_controls.sh): a formula of
  $(6,12,7)$ without its final clause is satisfiable; cake_lpr accepts the solver's proof of the
  full formula and rejects it with the last line removed, with the empty clause's hints cut to the
  first one (the case of drat-trim issue 42), with a literal of a derived clause negated, and
  against the formula with a literal of a used clause negated; it rejects empty-clause proofs for
  a satisfiable formula. The script fails if a corruption leaves the file unchanged, and it checks
  the solver's model against every clause of the satisfiable formula.

**What the results rest on.** For each refuted type: the soundness of the encoding (including the
pseudomanifold property behind the ridge clauses), the two CNF writers, cake_lpr with the CakeML
toolchain, and
[certify.sh](certify.sh), which writes a row only for the file it hashed and handed to the solver
and to cake_lpr (each run works in its own fresh directory) and accepts only when cake_lpr's
output is exactly `s VERIFIED UNSAT` with nothing on stderr. The rechecked bounds also use the
path enumeration (cross-checked by the brute-force count) and Reductions 2 and 3;
$\Delta(6,13)=7$ would also use Reduction 5 and the published value $\Delta(5,12)=7$, and the
corollaries Reductions 1 and 4. In Lean 4
([`../../TruthMines/FewFacetPolytopeDiameter/`](../../TruthMines/FewFacetPolytopeDiameter/README.md)),
the three-term Grassmann–Plücker determinant identity, universal uniform-chirotope ridge uniqueness,
strict supporting-hyperplane realization, CNF encoding soundness (including `ridges`), canonical
path-type enumeration completeness (with kernel counts for $d=2\dots 7$), Reduction 3, and pure-RUP
refutations of all $d\le 5$ ($d$-step) types are formally proved; the large LRAT certificates for
$(6,12,7)$, $(5,12,8)$ and $(6,13,8)$ remain checked externally by `cake_lpr`.

## What remains

**The last 72 types of $(6,13,8)$.** Of the 414 refuted types, 268 took under ten minutes, 88 up
to an hour and 58 longer; the remaining 72 each ran for more than three hours without a checked
proof. Two things limit them: time, and the checker's memory, which grows with the proof. CaDiCaL
writes about a quarter of a megabyte of compressed LRAT per second, so a ten-hour run leaves about
9 GB of proof for cake_lpr. Splitting a formula into cubes trades total time for parallel time.
On type 1 of $(6,12,7)$, march_cu at depth 8 gave 241 cubes, and adding each cube's literals as
unit clauses gave formulas that took 4,004 seconds in total, against 451 for the whole formula,
but none took more than 59 seconds; the formula with every cube negated took 0.9 seconds
([speedup-attempts/time_lookahead_cubes.sh](speedup-attempts/time_lookahead_cubes.sh)). A checked
proof for each of these formulas would refute the type with short proofs that check separately.
How the overhead behaves on the hard types was not measured.

**The $d$-step conjecture for $d=7$.** Given $\Delta(6,13)=7$, Corollary 3 says that
$\Delta(7,14)=7$ holds if none of the 20 path types of $(7,14,8)$ is realized.
Unsatisfiable formulas for all 20 would prove it with the same encoding. A satisfiable one would
not disprove it, since a satisfying assignment is a sign pattern, not a polytope.

We did not finish these formulas. Solver times grow steeply with the dimension
([solver-timings.tsv](solver-timings.tsv), wall-clock seconds on shared machines): the hardest
of the four $(5,10,6)$ formulas takes 0.2 seconds, and type 1 of $(6,12,7)$ takes 580 seconds,
or 670 with the proof checked; with the ridge clauses the ten $(6,12,7)$ types took 3 to 461
seconds each, checks included. Nine of the twenty $(7,14,8)$ formulas ran for 1 to
2.4 hours without finishing and were stopped. On type 1 of $(6,12,7)$ we tried three changes, with
the scripts in [speedup-attempts/](speedup-attempts) and the `ridges` option:

- Fixing eight random signs not tied to the path splits the formula into 256 cubes. Eight cubes
  drawn at random took 74 to 260 seconds each, 137 on average, so all 256 would take about ten
  hours, against under ten minutes for the whole formula. This is an estimate from eight samples.
- Clauses for the known diameters of links of faces did not help; the solver had not finished
  after 663 seconds. The facets containing a face with $s$ vertices form a $(d-s)$-polytope whose
  diameter is known from smaller cases.
- With the ridge clauses it took 451 seconds. On type 60 of $(6,13,8)$, run side by side, they
  halved the time (1,156 against 2,341 seconds), so the later $(6,13,8)$ types were certified with
  them. CaDiCaL's `--unsat` setting made no difference (658 against 672 seconds).

On random real polytopes the true assignment satisfies the link-diameter clauses
(`control_link_lemmas.py`).

## Files

| file | content |
| :--- | :--- |
| [enumerate_paths.py](enumerate_paths.py) | path types up to relabelling and reversal |
| [paths/](paths) | the types, one per line, for each $(d,n,k)$ |
| [count_labelled_paths.c](count_labelled_paths.c) | brute-force count of labelled paths |
| [labelled-counts.txt](labelled-counts.txt) | its output for the four cases |
| [encode_path.py](encode_path.py), [encode_path_second.py](encode_path_second.py) | the two CNF writers |
| [certify.sh](certify.sh), [certify_all.sh](certify_all.sh) | solve one type or a whole case, then check the LRAT proof with cake_lpr |
| [certificates/](certificates) | one row per refuted type: CNF hash, writer agreement, solver and checker results, seconds |
| [verify_path_types.py](verify_path_types.py) | reproduces the type lists, checks them, compares counts |
| [verify_cnf_writers.py](verify_cnf_writers.py) | compares the writers and certificate hashes on a sample (`--full D N K [FIRST LAST]` for all recorded types or a range) |
| [verify_real_polytopes.py](verify_real_polytopes.py) | positive and negative controls on real polytopes |
| [checker_controls.sh](checker_controls.sh) | controls for the solver and cake_lpr (needs both on `PATH`) |
| [solver-timings.tsv](solver-timings.tsv) | the timings quoted in the section on what remains |
| [speedup-attempts/](speedup-attempts) | the cube sampler, the lookahead-cube timing and the link-diameter clauses timed there, with a soundness control |
| [citing-works.tsv](citing-works.tsv) | works OpenAlex lists as citing either Bremner paper, 6 December 2026 |
| [check_certificates.py](check_certificates.py) | every row records an accepted proof, the reproduced cases are complete, and lists the types of $(6,13,8)$ still open (the proofs are not stored) |
| [verify_trimmed_rup_five_step.py](verify_trimmed_rup_five_step.py) | cross-checks all 12 canonical path-type counts and all 55 trimmed pure-RUP $n-d\le 5$ certificates in [`../../TruthMines/FewFacetPolytopeDiameter/`](../../TruthMines/FewFacetPolytopeDiameter/README.md) against [encode_path.py](encode_path.py) and [enumerate_paths.py](enumerate_paths.py) |

## Reproducing

The Python verifiers run in a few minutes in total. Replaying the certificates needs `cadical`,
`cake_lpr`, `zstd` and `flock` on `PATH`, disk space for the compressed proofs waiting for their
check, and about 240 core-hours for the accepted proofs. `CHECKERS` sets how many checks of one
case run at once in one working directory (default 1), and `CAKE_LPR_HEAP` the heap of each in
MiB (default 8192):

```
gcc -O2 -o count_labelled_paths count_labelled_paths.c
./count_labelled_paths 6 13 8 fixed
./certify_all.sh 6 13 8 8 work ridges
```

`certify_all.sh` takes the encoding as its last argument; the certificate tables record the one
each type was refuted with, and `verify_cnf_writers.py --full 6 13 8` regenerates the formula of
every recorded type in its recorded encoding and compares its hash.

## Prior work

See [prior-work.md](prior-work.md) for the search record. The method follows Bremner and Schewe
and Bremner, Deza, Hua and Schewe: classify shortest end-disjoint facet paths, encode as a
satisfiability problem the existence of signs obeying the three-term Grassmann–Plücker relations
in which the path is a shortest path between facets, and refute every case. These sign maps are
uniform chirotopes; the formula does not ask the points to be vertices, so it is weaker than
asking for a matroid polytope, which only strengthens the refutation. What is new is the
refutation of 414 of the 486 types of $(6,13,8)$, the case left open there, and proofs checked
independently of the solver for these and for the two published cases.

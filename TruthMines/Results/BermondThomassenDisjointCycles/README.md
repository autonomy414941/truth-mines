# Universal Linear Bound $f(k) \le 13k$ and Small-$k$ Records for the Bermond–Thomassen Conjecture (`TruthMines.Results.BermondThomassenDisjointCycles`)

## Problem Statement and Prior Art

For each integer $k \ge 1$, let $f(k)$ denote the least integer $d$ such that every finite nonempty
simple loopless directed graph $D$ (opposite arcs $u \to v$ and $v \to u$ allowed, forming directed
$2$-cycles; no self-loops or parallel arcs) with minimum out-degree $\delta^+(D) \ge d$ contains $k$
pairwise vertex-disjoint directed cycles. (Allowing self-loops as $1$-cycles leaves $f(k)$ and all
upper bounds of slope $\ge 1$ unchanged, since deleting a loop vertex removes one cycle while
reducing every remaining vertex's out-degree by at most $1$.) **Bermond and Thomassen**
(*J. Graph Theory* 5 (1981), 1–43; Bondy & Murty *Graph Theory* 2008, Unsolved Problem 52)
conjectured that
$$f(k) = 2k - 1 \quad \text{for every } k \ge 1,$$
matching the complete symmetric digraph $K_{2k-1}^{\leftrightarrow}$ of out-degree $2k - 2$.

Closest prior results:
- **Exact small-$k$ values**: $f(1) = 1$; $f(2) = 3$ (Thomassen, *Combinatorica* 3 (1983), 393–396);
  $f(3) = 5$ (Lichiardopol, Pór, and Sereni, *SIAM J. Discrete Math.* 23(2) (2009), 979–992; short
  proof by Bai and Manoussakis, `arXiv:1805.02999`). The exact value of $f(k)$ remains open for all
  $k \ge 4$.
- **Universal all-$k$ linear upper bound and small-$k$ bounds ($k \ge 4$)**: Alon
  (*J. Combin. Theory Ser. B* 68 (1996), 167–178) proved $f(k) \le 64 k$ for all $k \ge 1$.
  **Bucić** (*Discrete Math.* 341(8) (2018), 2231–2236, `arXiv:1701.06364`) established the standing
  all-$k$ record **$f(k) \le 18 k$ for every $k \ge 1$**, together with $f(k) \le 12 k$ for
  $k \le 10$ ($f(4) \le 48$, $f(5) \le 60$) and $f(k) \le 15 k + 30$ for $k < 2^{13}$ (Proposition
  3.4). Even exact numerical optimization of Bucić's uniform $t = 3$ coloring inequality
  (Proposition 3.3, $l = \lceil k / 3 \rceil = 2$) yields only $25$ for $k = 4$ and $26$ for
  $k = 5$, and Bucić notes in Section 4 that optimizing uniform iterative splitting cannot bring the
  universal linear constant significantly below $16$.
- **Asymptotic large-$k$ bounds**: Bessy, Muis, Sereni, Steiner, and Wiederrecht
  (`arXiv:2608.12948`, Aug 2026) and Bang-Jensen, G. Wang, and Y. Wang (`arXiv:2610.11517`,
  Oct 2026) confirm $f(k) \le 18 k$ as the standing all-$k$ upper bound. Bang-Jensen et al. prove
  the fractional cycle-packing lower bound $\nu^*(D) \ge \delta^+(D)/2$ (Theorem 5.2) and deduce
  $f(k) \le \lceil 2k + 64 k^{3/4}\sqrt{\log(4k)} \rceil$ for $k \ge 10^{12}$. Folz
  (`Altifina-Dev/bermond-thomassen`, Dec 2026) sketches an unquantified asymptotic argument for
  $r \ge (\log n)^{130}$, leaving explicit small-$k$ bounds and the universal all-$k$ linear
  constant untouched.

## Main Machine-Checked Results

All theorems in `TruthMines.Results.BermondThomassenDisjointCycles` compile in Lean 4 (`v4.35.0`) with zero
`sorry`, zero `native_decide`, and only the standard axioms
`[propext, Classical.choice, Quot.sound]`. Every threshold is proved primarily as the universal
digraph statement `ValidOutDegreeThreshold k d` (quantifying over all finite nonempty simple
loopless digraphs `D : Digraph V` with `∀ v, d ≤ D.outDegree v`), from which the extremal-function
inequality on `bermondThomassenNumber k = sInf {d : ℕ | ValidOutDegreeThreshold k d}` follows
together with non-emptiness / validity of the `sInf`:

1. **Universal All-$k$ Linear Upper Bound $f(k) \le 13 k$**
   ([`UniversalLinearBound.lean`](UniversalLinearBound.lean)):
   - `validOutDegreeThreshold_thirteen_mul : ∀ k : ℕ, 1 ≤ k → ValidOutDegreeThreshold k (13 * k)`
   - `bermondThomassenNumber_le_thirteen_mul : ∀ (k : ℕ), 1 ≤ k → bermondThomassenNumber k ≤ 13 * k`
   - `validOutDegreeThreshold_bermondThomassenNumber_all : ∀ (k : ℕ), 1 ≤ k → ValidOutDegreeThreshold k (bermondThomassenNumber k)`
   - `bermondThomassenNumber_bounds : ∀ (k : ℕ), 1 ≤ k → 2 * k - 1 ≤ bermondThomassenNumber k ∧ bermondThomassenNumber k ≤ 13 * k`

   This improves Bucić's standing $18 k$ universal bound to $13 k$ for every $k \ge 1$ and crosses
   below the $16 k$ barrier for pure uniform splitting.
2. **Explicit Small-$k$ Bounds $f(4) \le 16$ and $f(5) \le 22$**
   ([`FixedPointCert.lean`](FixedPointCert.lean)):
   - `validOutDegreeThreshold_four_sixteen : ValidOutDegreeThreshold 4 16` and
     `bermondThomassenNumber_four_le_sixteen : bermondThomassenNumber 4 ≤ 16`, proved via oriented
     minimum-counterexample order bounds ($33 \le |V(D)| \le 723$) and asymmetric $(1, 3)$ weighted
     random vertex splitting with weights $(1 : 2)$ ($p_1 = 1/3, p_2 = 2/3$), improving Bucić's
     Proposition 3.4 ($48$) and exact Proposition 3.3 evaluation ($25$).
   - `validOutDegreeThreshold_five_twentytwo : ValidOutDegreeThreshold 5 22` and
     `bermondThomassenNumber_five_le_twentytwo : bermondThomassenNumber 5 ≤ 22`, proved via oriented
     minimum-counterexample order bounds ($45 \le |V(D)| \le 1{,}852$) and asymmetric $(2, 3)$
     weighted random vertex splitting with weights $(5 : 7)$ combining $f(2) = 3$ and $f(3) = 5$,
     improving Bucić's Proposition 3.4 ($60$) and exact Proposition 3.3 evaluation ($26$).

## Proof Architecture

The proof overcomes the $16 k$ uniform-splitting barrier by bridging two complementary mechanisms at
the exact crossover $k = 2^{19} = 524{,}288$:

- **Minimum-order $r$-out-regular counterexample bounds**
  ([`MinCounterexampleOrder.lean`](MinCounterexampleOrder.lean)): Any counterexample to
  `ValidOutDegreeThreshold k r` ($k \ge 2$, $r \ge 2k - 1$) yields a minimum-order $r$-out-regular
  counterexample $D$ on `Fin n` in which every arc $x \to y$ has a common in-neighbor (else
  arc-contraction `contractArc D x y` preserves minimum out-degree $\ge r$ and lifts $k$ disjoint
  cycles back via subset-preserving closed-walk cycle extraction), so every vertex has a cycle inside
  its in-neighborhood. Applying Caro–Wei / Turán (`exists_indep_of_card_sq_gt`) to the common-parent
  conflict graph gives $n \le (k - 1)(r + 1)^2$ unconditionally (and $n \le (k - 1)(r^2 - r + 1)$
  when $D$ is oriented, i.e., $r \ge d_{\mathrm{prev}} + 2$), while maximal digon packing gives
  $n \ge 2r - 2k + 3$ unconditionally (and $n \ge 2r + 1$ when oriented).
- **Self-contained $f(2) = 3$, $f(3) = 5$, and fractional cycle-distribution LP duality**
  ([`TwoDisjointCycles.lean`](TwoDisjointCycles.lean),
  [`ThreeDisjointCycles.lean`](ThreeDisjointCycles.lean),
  [`FractionalCyclePacking.lean`](FractionalCyclePacking.lean)): We formalize Thomassen's
  $f(2) = 3$, the Lichiardopol–Pór–Sereni two-defect theorem (`hasDisjointCycles_two_of_two_defects`),
  a constructive vertex-disjoint $k$-path Menger augmentation theorem, and Bai–Manoussakis's proof
  of $f(3) = 5$ (`validOutDegreeThreshold_three_five`). We then prove Bang-Jensen–Wang–Wang Theorem
  5.2 (`two_mul_sum_ge_of_fractionalFVS`: $\delta \le 2 \sum_v y_v$ for every fractional feedback
  vertex set $y \ge 0$) via discrete sorted-endpoint interval telescoping with zero measure-theory
  dependencies, and apply `geometric_hahn_banach_compact_closed` on `V → ℝ` to obtain a cycle
  probability distribution with maximum vertex incidence at most $2/\delta$
  (`exists_cycle_distribution_le_two_div`).
- **Finite regime $1 \le k \le 524{,}288$ via pure-kernel $2^{128}$-scaled 2-type weighted splitting**
  ([`ProbabilisticSplittingAndDeletion.lean`](ProbabilisticSplittingAndDeletion.lean),
  [`FixedPointCert.lean`](FixedPointCert.lean)): We formalize exact finite averaging over
  `Fin n → Fin W` (`sum_prod_finset_fn`) and outward-rounded $2^{128}$-scaled integer arithmetic
  (`checkSplit128`) using exact binomial sums for $d \in \{1, 3, 5\}$ and interleaved
  Euclidean-division Chernoff MGF bounds for large $d$. A 141-node splitting DAG (reaching
  $R(524{,}288) = 6{,}533{,}318 \approx 12.461 k < 13 k$) and a depth-8 binary search tree over a
  140-step monotone spine establish `validOutDegreeThreshold_thirteen_mul_of_le_524288` via pure
  kernel `decide`.
- **Symbolic regime $k \ge 524{,}288$ via $q$-th moment potential cycle deletion**
  ([`ProbabilisticSplittingAndDeletion.lean`](ProbabilisticSplittingAndDeletion.lean)): For a
  minimum-order $13k$-out-regular counterexample of order $n \le (k - 1)(13k + 1)^2 < 2^{3L + 8}$
  ($2^{L-1} \le k < 2^L$, $L \ge 20$), we set $q = 2(3L + 8)$, $t = 10 q$, $B = 4L + 9$, and track
  the self-normalizing potential $\Phi(U, s) = \sum_{v \in U} (s / d_U^+(v))^q$, initially
  $\Phi(V, 9k) = n (9/13)^q < 2^{3L+8} (1/2)^{3L+8} = 1$. At each of $m = \lfloor(2k + 2)/3\rfloor$
  steps ($s_j = 9k - 7j > 4k \ge 15 t B$), a uniform $t$-coloring concentrates every vertex's
  out-degree into every color class within $[d_U^+(v)/(2t), 2 d_U^+(v)/t]$
  (`exists_good_uniform_coloring`, proved via rational MGF bounds and $(1 - 1/M)^M \le 1/2$ with
  zero transcendental functions); sampling a cycle distribution of vertex incidence $\le 4/s_j$
  inside each color class guarantees a directed cycle $C \subseteq U$ with
  $\Phi(U \setminus V(C), s_j - 7) \le \Phi(U, s_j) < 1$ (`exists_potential_cycle_step`). After $m$
  disjoint cycle deletions, $\Phi(U_m, 9k - 7m) < 1$ forces every vertex in $U_m$ to retain
  out-degree $> 9k - 7m \ge 13(k - m)$ inside $U_m$, so strong induction produces the remaining
  $k - m$ disjoint cycles (`validOutDegreeThreshold_thirteen_mul_of_ge_two_pow_nineteen`).

## Module Map and Verification

| Module | Role |
| --- | --- |
| [`Basic.lean`](Basic.lean) | `Digraph`, degrees, handshaking, walks, cycles, reversal duality, partition gluing `HasDisjointCycles.of_coloring`, `ValidOutDegreeThreshold`, `bermondThomassenNumber`, $K_{2k-1}^{\leftrightarrow}$ lower bound, and $f(1) = 1$ |
| [`MinCounterexampleOrder.lean`](MinCounterexampleOrder.lean) | Spanning $r$-out-regular subdigraph extraction, `contractArc` cycle lifting, Caro–Wei / Turán independent-set bound, digon packing, and minimum-counterexample order bounds |
| [`TwoDisjointCycles.lean`](TwoDisjointCycles.lean) | Self-contained proofs of Thomassen's $f(2) = 3$ and Lichiardopol–Pór–Sereni's two-defect theorem |
| [`ThreeDisjointCycles.lean`](ThreeDisjointCycles.lean) | Constructive vertex-disjoint $k$-path Menger augmentation and Bai–Manoussakis proof of $f(3) = 5$ |
| [`FractionalCyclePacking.lean`](FractionalCyclePacking.lean) | Discrete interval-telescoping proof of $\tau^*(D) \ge \delta^+(D)/2$ and Hahn–Banach minimax cycle distribution `exists_cycle_distribution_le_two_div` |
| [`ProbabilisticSplittingAndDeletion.lean`](ProbabilisticSplittingAndDeletion.lean) | $2^{128}$-scaled outward-rounded 2-type splitting verifiers and elementary rational symbolic $q$-th moment potential cycle-deletion step for all $k \ge 2^{19}$ |
| [`FixedPointCert.lean`](FixedPointCert.lean) | Pure-kernel `decide` verification of $f(4) \le 16$, $f(5) \le 22$, and the 141-node splitting DAG + 140-step spine for $1 \le k \le 524{,}288$ |
| [`UniversalLinearBound.lean`](UniversalLinearBound.lean) | Unconditional strong induction proving $f(k) \le 13k$ and $2k - 1 \le f(k) \le 13k$ for all $k \ge 1$ |
| [`Statement.lean`](Statement.lean) / [`Solution.lean`](Solution.lean) | Settled `Claim.*` statements and proofs |
| [`Questions.lean`](Questions.lean) | Open $2k - 1$ conjecture and smallest open case `f(4) = 7` |

```bash
lake build TruthMines.Results.BermondThomassenDisjointCycles.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/BermondThomassenDisjointCycles/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```

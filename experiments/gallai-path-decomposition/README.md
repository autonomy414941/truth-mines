# Uniform $< 2n/3$ Gallai Path Decomposition Bounds for Regular and Bounded-Ratio Graphs

This directory holds the exact rational and finite-graph companion verifier, unit test suite, and
prior-work record for our uniform-in-$d$ improvement on the $\lfloor 2n/3 \rfloor$ path
decomposition barrier of Yan (1998) and Dean–Kouider (2000):

1. **Uniform regular bound ($d \ge 4$):** Every $d$-regular simple graph $G$ on $n$ vertices with
   $d \ge 4$ (even or odd, connected or disconnected) satisfies
   $$p(G) \le \left(\frac{2}{3} - \frac{1}{3456}\right) n = \frac{2303}{3456} n,$$
   with sharper explicit small-degree bounds $p(G) \le \frac{24}{37} n$ for $d = 6$ and
   $p(G) \le \frac{127}{195} n$ for $d = 8$. Consequently, every connected $d$-regular simple
   graph on $n \ge 4$ vertices ($d \ge 2$) also satisfies $p(G) \le \frac{2303}{3456} n$.
2. **Bounded-ratio connected bound ($\Delta(G) \le K \bar{d}(G)$):** For every $K \ge 1$ and every
   connected simple graph $G$ on $n \ge 4$ vertices with $\Delta(G) \le K \bar{d}(G)$,
   $$p(G) \le \left(\frac{2}{3} - \frac{1}{120000 K^2}\right) n + 1.$$

## Attribution and exact novelty boundary

- **Dean and Kouider (2000)** (*Discrete Math.* 213, 43–54) proved the universal odd/even formula
  $p(G) \le \frac{u(G)}{2} + \lfloor \frac{2}{3} g(G) \rfloor$ for all finite simple graphs
  (independent of Yan's 1998 $\lfloor 2n/3 \rfloor$ thesis bound), and their Lemma 2.1 already
  directly implies that $4$ edge-disjoint cycles sharing a common vertex decompose into at most
  $5$ simple paths.
- **Chu and Wang (`arXiv:2510.12806`, *Discrete Math.* 2026)** proved the strictly stronger star
  bound $s + \lceil s/6 \rceil$ for $s$ edge-disjoint cycles sharing a common vertex (Lemmas
  2.3–2.4). Moreover, combining their Theorem 1.4 distance-$\ge 3$ packing procedure and $6$-cycle
  star bound with Dean–Kouider implicitly gives a **$d$-dependent** bound with slope improvement
  $(2/3 + d/6 - \lceil d/12 \rceil)/(1 + d^2) = \Theta(1/d) \to 0$ for fixed even $d \ge 4$ (which
  in particular yields the explicit $d = 6, 8$ slopes above).
- **Our contribution** is (i) the general Master Subset-Deletion Lemma controlling arbitrary bad
  residual edges $E(H_{\mathrm{bad}})$, which via weighted averaging at $d \ge 36$ removes the
  dependence on $d$ and yields the uniform bound $\frac{2303}{3456} n$ across all $d \ge 4$; and
  (ii) the degree-2 path extraction and case split yielding the connected bounded-ratio bound for
  $\Delta(G) \le K \bar{d}(G)$ ($n \ge 4$).
- **Sharpness of hypotheses:** The $2$-regular graphs $m K_3$ ($n = 3m$, disconnected for $m \ge 2$)
  and $K_3$ ($n = 3$, connected) satisfy $p(G) = \frac{2}{3} n$, so excluding $d = 2$ is necessary
  for general regular graphs ($d \in \{0, 1, 3\}$ also satisfy the bound by empty/Lovász
  decompositions) and $n \ge 4$ is necessary for the additive-free connected regular bound. (The
  bounded-ratio bound includes $+1$, so connected simple graphs on $n \le 3$ vertices already
  satisfy it.)

## Scope of Python verification vs. Lean 4 formalization

This Python package does **not** prove the general graph theorems for arbitrary $n$; formal
all-$n$ proofs belong to the companion Lean 4 development. Instead,
[`verify_gallai_path_decomposition.py`](verify_gallai_path_decomposition.py) uses exact `int` and
`Fraction` arithmetic (zero floats, zero `assert` statements, strict exact-type checks) to verify
the finite algebraic, constructive, and exhaustive components:

1. **Exact algebraic and combinatorial proof inequalities:**
   - Mod-$8$ residue proof of $\lceil \lfloor b/2 \rfloor / 4 \rceil \le \frac{b}{8} + \frac{3}{4}$
     (tight uniquely at $b \equiv 2 \pmod 8$), Master Subset-Deletion coefficient identities, and
     per-vertex saving $\frac{2}{3} + \frac{b}{6} - \lceil b/8 \rceil \ge \frac{1}{3}$ for all
     even $b \ge 4$.
   - Exact rational small-degree regular bounds for all $16$ even $d \in [4, 34]$, confirming
     $d = 6 \mapsto \frac{24}{37}$, $d = 8 \mapsto \frac{127}{195}$, and worst-case $d = 34$
     improvement $\frac{4}{3471} > \frac{1}{3456}$.
   - Exact rational large-degree regular expectation bound for $d \ge 36$, $\alpha = \frac{1}{36}$,
     confirming net shift $-\frac{1}{3456}$ and final slope $\frac{2303}{3456}$.
   - Exact rational bounded-ratio bounds for $\Delta \le K \bar{d}$ ($K \ge 1$) across all four
     branches: odd-vertex ($-\frac{1}{120000 K^2}$), degree-2 extraction ($-\frac{1}{2880}$),
     random-subset for $\Delta \ge 72 K$ ($-\frac{337}{8640000 K^2} < -\frac{1}{26000 K^2}$), and
     distance-$\ge 3$ packing for $\Delta < 72 K$ using the corrected radius-$2$ bound
     $1 + \Delta^2 \le 5185 K^2$ ($-\frac{89}{1555500 K^2} < -\frac{1}{18000 K^2}$).
2. **Constructive and exhaustive finite-graph verification:**
   - Constructive implementation and exact edge-partition validation of the shortest two-arc
     4-cycle star algorithm on Walecki's $4$-Hamilton-cycle decomposition of $K_9$ (confirming
     exactly $5$ simple paths), adversarial shared-triangle and shared-subset stars, and seeded
     random stars.
   - Exhaustive computation of exact path numbers $p(G)$ on all $64 + 1,024$ labeled simple graphs
     on $4$ and $5$ vertices, checking Dean–Kouider and both forms of the Master Subset-Deletion
     Lemma (general form and exact $E(H_{\mathrm{bad}}) = \emptyset$ form) across all
     $1,024 + 32,768$ pairs $(G, I)$, where $M_{\ge 2}(I) := \{y \in W \setminus I : \deg_I(y) \ge 2\} \cup (U \setminus I)$.
     At $n = 5$, all $2,650$ clean exact-form pairs with $M_{\ge 2}(I) \ne \emptyset$ arise from
     odd-degree vertices outside $I$ ($0$ have even-degree multi-hit vertices, as forced by
     $E(H_{\mathrm{bad}}) = \emptyset$), while the general form checks $9,960$ pairs containing
     even-degree multi-hit vertices.
   - Exact sharpness check for $m K_3$ ($m = 1, 2, 3, 4$): verifies both an explicit $2m$-path
     decomposition and the matching exact lower bound $p(K_3) = 2$ (hence $p(m K_3) = 2m = \frac{2}{3} n$
     since every simple path is connected and covers at most $2$ of the $3$ edges of a single $K_3$
     component).

## Running

From the repository root:

```bash
python3 -B experiments/gallai-path-decomposition/verify_gallai_path_decomposition.py
python3 -B -m unittest discover -s experiments/gallai-path-decomposition -v
python3 -O -B -m unittest discover -s experiments/gallai-path-decomposition -v
python3 -B tools/check_records.py
```

# Bondy's 1980 Longest-Cycle Conjecture (Minimum-Degree Version) for $k = 4$ (All $n$)

This directory holds the exact integer companion verifier, unit test suite, and
prior-work record for our self-contained Lean 4 proof of the minimum-degree
version of **Bondy's 1980 longest-cycle theorem for $k = 4$ and all $n$** (in
both Ma–Ning–Zhao's local $4$-triple-system form and the global $4$-connected
form), removing the general $n \ge 5k^2 + 7k$ ($n \ge 108$) threshold of Ma,
Ning, and Zhao (`arXiv:2606.03696v1`, *IMRN* Nov 2026) directly without
appealing to external circumference theorems.

## Mathematical context and attribution

- **Bondy (1980)** formulated the conjecture originally in Ore-type degree-sum
  form ($\sigma_{k+1}(G) \ge n + k(k-1)$); its minimum-degree specialization
  asserts that if $G$ is a $k$-connected graph on $n$ vertices with
  $\delta(G) \ge \frac{n + k(k-1)}{k+1}$, then every longest cycle $C$ of $G$
  satisfies $p(G - V(C)) \le k - 1$ (every path in $G - V(C)$ has at most
  $k - 1$ vertices).
- **Fan (1990)** (*J. Combin. Theory Ser. B* 49(2)) proved the average-degree
  path bound for $2$-connected graphs and a stronger average-degree local
  circumference bound that already implies $|C| \ge 4(\delta_G(H) - 2)$ at
  $k = 4$; **Jung (1990)** (*Topics in Combinatorics and Graph Theory*) and
  **Jung (2001)** (*LNCS* 2122) studied circumference bounds of the form
  $|C| \ge k(\delta - k + 2)$, **Nagayama (2003)** disproved Fan's
  average-degree conjecture for $k \ge 5$, and **Vumar–Jung (2005)** quoted
  the $k \le 6$ circumference bounds and analyzed connectivity-minus-one
  exceptions.
- **Ma, Ning, and Zhao (2026)** introduced the local $k$-triple-system theorem
  (Theorem 2.2 for $k \ge 2$) and proved Bondy's minimum-degree conjecture for
  $n \ge 5k^2 + 7k$ via a DFS short-path bound (Theorem 6.1) and an
  average-degree Bondy–Jackson theorem with one exception vertex (Theorem 4.1),
  using $n \ge 5k^2 + 7k$ only to guarantee $\delta_G(H) \ge 6k$ in their
  general local Jung bound. Combining Fan's (1990) local bound with Theorem 6.1
  at width $5$ already implies the minimum-degree $k = 4$ theorem for all $n$.
- At $k = 4$, three structural simplifications remove the $\delta_G(H) \ge 24$
  threshold directly without appealing to external circumference theorems,
  giving a self-contained formal proof for all $n$ (and our explicit 49-vertex
  contraction example shows that end-block contraction does not preserve either
  the minimum degree or the unexcluded average degree on the contracted block).

## What the verifier checks

[`verify_bondy_longest_cycle.py`](verify_bondy_longest_cycle.py) uses exact
integer arithmetic (no floats, no `assert` statements) to verify four pillars:

1. **Integer boundary inequalities ($n = 5 \dots 120$):** the initial degree
   check forces $n \ge 16$ and $\delta \ge 6$; the local circumference bound
   ($|C| \ge 4(\delta - 2)$) rules out $\delta \in \{6, 7\}$ directly before
   the width-$5$ step; $\delta = 8$ reaches the width-$5$ step at the unique
   tight order $n = 28$ ($|C| \ge 24$, $h = 4 = \delta - 4$); and Theorem 6.1
   at width $5$ yields $5(\delta - 3) \ge n - 3$ and hence
   $|C| + |V(H)| \ge n + 1$ for every remaining order.
2. **Low-circumference quadratic bound ($\delta = 6 \dots 40$):**
   $(\delta - 2)(\delta - 4) + 4 + (\delta - 3) = \delta^2 - 5\delta + 9$,
   which exceeds $4(\delta - 2)$ by $(\delta - 7)(\delta - 2) + 3 \ge 3$ for
   all $\delta \ge 7$, while at $\delta = 6$ it gives $|C| \ge 15$ against
   $n \le 5 \cdot 6 - 12 = 18$, contradicting $n \ge 15 + 4 = 19$.
3. **Exhaustive check on all $11,617$ labeled $2$-connected graphs on
   $3 \dots 6$ vertices** (`1 + 10 + 238 + 11,368`): verifies Fan's
   average-degree path bound ($m = 3 \dots 6$), Ma–Ning–Zhao Theorem 4.1
   ($m = 4 \dots 6$), and the biconnected detour lemma (every $2$-connected
   graph of order $m \ge 4$ has an $(x, y)$-path of length at least $2$ for all
   $x \ne y$).
4. **End-block contraction example:** builds an explicit $49$-vertex
   $4$-triple system ($|C| = 40$, $|V(H)| = 9$, $\delta_G(H) = 7$) whose two
   end-blocks are both $2$-connected of order $5$ and shows that contracting
   $V(H) \setminus V(B - b)$ into $b_0$ drops both $d_{G_0}(b_0) = 6 < 7$ and
   the unexcluded average $34/5 < 7$ for *every* end-block $B$, whereas
   excluding $z = b_0$ (as in Theorem 4.1) recovers $28/4 = 7$.

## Running

From the repository root:

```bash
python3 -B experiments/bondy-longest-cycle/verify_bondy_longest_cycle.py
python3 -B -m unittest discover -s experiments/bondy-longest-cycle -p 'test_*.py' -v
python3 -O -B -m unittest discover -s experiments/bondy-longest-cycle -p 'test_*.py' -v
python3 -B tools/check_records.py
```

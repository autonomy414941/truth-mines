# Superlinear reset thresholds for automata with a letter of small rank

[Volkov, A7](https://arxiv.org/abs/2508.15655) considers synchronizing automata
$\mathscr{A}=\langle Q,\Sigma\rangle$ possessing a letter $a\in\Sigma$ of rank

$$
  |Q\cdot a|\ \le\ \sqrt[3]{6|Q|-6}
  \qquad (\text{equivalently } |Q\cdot a|^3+6\le 6|Q|).
$$

From the rank-$r$ bound $\operatorname{rt}(\mathscr{A})\le n\bigl(\frac{r^3-r}{6}-1\bigr)+1$
($r\ge 4$) and $\operatorname{rt}(\mathscr{A})\le 1+n(r-1)^2$ ($r\le 3$) of
[Berlinkov and Szykuła, Theorem 2.2 / Corollary 13](https://arxiv.org/abs/1412.8363),
every $n$-state synchronizing automaton in this class satisfies Černý's bound
$\operatorname{rt}(\mathscr{A})\le (n-1)^2$. Volkov's survey lists the worst-case
lower bound for class A7 as unknown.

## Results

All results use `TruthMines.Core.Automata.Automaton` over the binary alphabet `Bool`.

* `TruthMines.Results.SmallRankReset.modular_resetThreshold` in [Threshold.lean](Threshold.lean).
  For all integers $2\le r<n$ with $\gcd(n,r)=1$, the strongly connected binary circular
  automaton `modular n r` on `Fin n`—where `false` acts as $x\mapsto x\bmod r$ (of exact
  image cardinality $r$) and `true` acts as $x\mapsto (x+1)\bmod n$—is synchronizing and
  has exact reset threshold

  $$
    \operatorname{rt}(\mathrm{modular}\;n\;r)\ =\ (r-1)n + (n\bmod r).
  $$

  At $r=2$ and odd $n\ge 3$, this gives $\operatorname{rt}=n+1$, matching Berlinkov and
  Szykuła's general rank-$2$ upper bound $1+n(2-1)^2=n+1$.

* `TruthMines.Results.SmallRankReset.small_rank_strongly_connected_family` in
  [Threshold.lean](Threshold.lean).
  For every $r\ge 2$, taking $n=\lfloor(r^2+5)/6\rfloor r+1$ gives an $n$-state
  **strongly connected** binary synchronizing automaton in Volkov's class A7
  ($|Q\cdot a|=r$ with $r^3+6\le 6n\le r^3+5r+6$) whose exact reset threshold is
  $(r-1)n+1$ (asymptotically $\sqrt[3]{6}\,n^{4/3}$) and satisfies
  $3n^4\le 4\operatorname{rt}^3$ for every $r\ge 2$.

* `TruthMines.Results.SmallRankReset.small_rank_all_orders_lower_bound` in
  [Threshold.lean](Threshold.lean).
  For **every** integer $n\ge 3$ (the entire nontrivial regime $\sqrt[3]{6n-6}\ge 2$;
  for $n\le 2$ the A7 rank bound forces $|Q\cdot a|=1$), embedding `modular m r` with
  $r=\lfloor\sqrt[3]{6n-6}\rfloor$ and $m=\lfloor(n-1)/r\rfloor r+1$ into `Fin n` via
  `padded n r m` yields an $n$-state binary synchronizing automaton with a letter
  satisfying $|Q\cdot a|^3+6\le 6n$ and

  $$
    n^4\ \le\ 4\,\operatorname{rt}^3
  $$

  (with equality at $n=4$, $\operatorname{rt}=4$). This establishes an unconditional
  $\Omega(n^{4/3})$ lower bound across all orders $n\ge 3$ in Volkov's class A7,
  leaving open whether the gap between $\Theta(n^{4/3})$ and $(n-1)^2$ can be narrowed.

## Construction and proof

* [Machine.lean](Machine.lean).
  Defines `modular n r` on `Fin n` and its $n$-state extension `padded n r m` ($r<m\le n$),
  which maps states $\ge m$ to $0$ under both letters. Establishes strong connectivity of
  `modular n r`, exact image cardinality $r$ of letter `false`, and reset-word equivalence
  for words starting with `false`.
* [Potential.lean](Potential.lean).
  Proves `(r - 1) * n + n % r ≤ w.length` for every reset word `w` of `modular n r` whenever
  $2\le r<n$ and $s := n\bmod r > 0$. Stripping leading and trailing `true` letters via
  surjectivity and injectivity of the $n$-cycle reduces any reset word to an alternating block
  word $a b^{t_1} a \cdots b^{t_k} a$ ($a=\mathtt{false}$, $b=\mathtt{true}$). Backward
  pullback across a macro-step $b^t a$ ($t_0 = t\bmod n$) preserves containment of the live
  preimage inside `{0, …, r - 1}` within a cyclic $s$-progression
  $J(c,d)=\{(c+is)\bmod r : 0\le i<d\}$. Tracking the potential

  $$
    \Phi(c,d)\ =\ (d-1)n + (d-1) - e + W,
  $$

  where $c_s=(c+r-s)\bmod r$, $W=\lfloor(c_s+ds)/r\rfloor$, and $e=(c_s+ds)\bmod r$, shows
  across all four transition regimes ($t_0\le n-r$ and the three boundary subcases of
  $n-r<t_0<n$) that $\Phi$ increases by at most $t_0+1\le t+1$, reaching at least
  $(r-1)n+s$ once $d$ expands from $r-1$ to $r$.
* [Upper.lean](Upper.lean).
  Constructs a matching reset word `false :: w` of exact length $(r-1)n+(n\bmod r)$ when
  $\gcd(n,r)=1$ by induction across phases $d=1,\dots,r-1$ maintaining $c=0$ and exact
  length $\Phi(0,d)$: each phase either expands directly from $c=0$ when $e_0 < r-s$, or
  first applies a pre-rotation $b^{r-s+1}a$ to $c_1=s-1$ ($c_s=r-1>e_1$) with zero potential
  slack before expanding back to $c=0$ (or to all of `{0, …, r - 1}` at $d=r-1$).
* [Statement.lean](Statement.lean) & [Solution.lean](Solution.lean).
  Transparent `modular`/`padded` definitions and the four closed `Claim.*` propositions in `Statement.lean`, proved in 1-to-1 bijection in `Solution.lean`.
* [Threshold.lean](Threshold.lean).
  Combines the lower and upper bounds to determine `resetThreshold` for `modular` and
  `padded`, and derives the strongly connected and all-order class-A7 $\Omega(n^{4/3})$
  theorems.

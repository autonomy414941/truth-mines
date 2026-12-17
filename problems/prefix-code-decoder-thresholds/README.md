# Pair compression and reset thresholds for maximal prefix code decoders

Status: open

## Target

Improve the standing $O(n \log^3 n)$ upper bound on the reset threshold (and $O(n \log^2 n)$ upper bound on pair compression) for $n$-state synchronizing literal decoders $A_T = (Q, \Sigma, \delta)$ of finite $k$-ary maximal prefix codes $T$ ([Berlinkov and Szykula, Corollary 3](https://arxiv.org/abs/1412.8363); [Berlinkov, Ferens, Ryzhikov, and Szykula, Corollary 23](https://hal.science/hal-04488204); [Volkov, Item B4](https://arxiv.org/abs/2508.15655)). The height bound $(h - 1)(4 h - 5)$ ([Chadha, Theorem 1.1](https://arxiv.org/abs/2611.05675)) is quadratic in $n$ when tree height $h = \Theta(n)$.

## Verified reductions and structural identities

- **Argument (direct string-monoid reduction of $\mathrm{pt}(A_T)$ and $\mathrm{rt}(A_T)$ to $K_{\max}$).**
  1. In the literal decoder $A_T$ ($|Q| = n$, $|T| = (k - 1) n + 1$), $\delta(y, w) = \delta(\varepsilon, y w)$ for all $y \in Q, w \in \Sigma^*$, and every codeword $c \in T$ satisfies $|c| \le n$ because its $|c|$ proper prefixes are pairwise distinct states in $Q$.
  2. For any $r \ge 1$ with $k^r \ge n$, the map $(w, q) \mapsto q w$ from $\{(w, q) \in \Sigma^r \times Q : q w \in Q\}$ to $Q \setminus \{\varepsilon\}$ is injective, so $\sum_{w \in \Sigma^r} |\{q \in Q : q w \in Q\}| \le n - 1 < k^r$; hence some $w_0 \in \Sigma^r$ satisfies $\forall q \in Q,\ q w_0 \notin Q$, forcing every $\delta(q, w_0)$ to be one of the $r$ proper suffixes of $w_0$ ($|Q \cdot w_0| \le r$, $|w_0| = r$).
  3. Define $K(y)$ on $Q \setminus \{\varepsilon\}$ as shortest-path distance to $V_0 = \{y \in Q \setminus \{\varepsilon\} : \exists s \in T^+,\ y s \in T\}$ under 1-step swaps $y \to u$ whenever $\exists w \in T^*,\ u \in Q \setminus \{\varepsilon\}$ with $y w u \in T$. Along each swap $u_i w_i u_{i+1} = c_i \in T$, the word $v_i = w_i u_{i+1}$ has length $|c_i| - |u_i| \le n - 1$ and maps $\{\varepsilon, u_i\} \mapsto \{\varepsilon, u_{i+1}\}$, while $u_d w_d = c_d \in T$ ($w_d \in T^+$) merges $\{\varepsilon, u_d\} \mapsto \{\varepsilon\}$ in $|c_d| - |u_d| \le n - 1$ letters. Descending any state of a pair to $\varepsilon$ via minimum-subtree children in $\le \lfloor \log_k n \rfloor + 1$ steps yields $\mathrm{pt}(A_T) \le \lfloor \log_k n \rfloor + 1 + (K_{\max} + 1)(n - 1)$ and $\mathrm{rt}(A_T) \le r + (r - 1)\,\mathrm{pt}(A_T)$.
- **Argument (Kraft stationary law, universal prefix domination, and sink-code identities).**
  1. Under uniform $P(a) = 1/k$, the unique stationary distribution is $\alpha(q_v) = k^{-|v|} / Z(T)$ with $Z(T) = \sum_{q \in Q} k^{-|q|} = \sum_{c \in T} |c| k^{-|c|} \le \log_k((k - 1) n + 1)$.
  2. For every $y \in Q \setminus \{\varepsilon\}$ with $K(y) \ge 1$ and every $c \in T$, taking $m \ge 0$ maximal with $y c^m \in Q$ gives a unique nonempty proper prefix $p$ of $c$ with $y c^m p \in T$ and $K(y) \le 1 + K(p)$ (so $V_{K_{\max} - 1} \cup V_{K_{\max}}$ is always a full prefix cutset, and $W_d = \{K \ge d\}$ is a full prefix cutset for every $0 \le d \le K_{\max} - 1$ whose minimal elements $M_d = \min_{\preceq} W_d$ form a maximal prefix code).
  3. At every Type-1 sink $z^*$ ($K(z^*) \ge d \ge 1$ and $\forall t \in T,\ z^* t \notin Q$), $L(z^*) = \{u \in \Sigma^+ : z^* u \in T\} \subseteq W_{d-1}$ is a maximal prefix code satisfying $\sum_{u \in L(z^*)} \ell(u) = |T|$.

## Computational evidence, refuted potentials, and inductive cutset invariance

- **Computation (refutation of pointwise depth, minimum-length, and maximum-subtree-size potentials on gap-2 two-depth codes).**
  On $T_{r, a} = \{1^r\} \cup (\{0, 1\}^a \setminus 1^r \{0, 1\}^{a - r})$ at $r = 5, a = 7$ ($|Q| = 124$, $\mu = 5$, $K_{\max} = 8$), the depth-1 states attain the top levels $K(\text{`0`}) = 8$ and $K(\text{`1`}) = 7$ while $V_0 = \{\text{`00`}, \text{`01`}, \text{`10`}\}$ lies at depth $2$ and $1^1, 1^2, 1^3, 1^4$ have $K$-values $(7, 2, 3, 6)$:
  1. Pointwise linear depth bounds $K(y) \le C |y|$ fail ($K(\text{`0`}) / |\text{`0`}| = 8$ at $r = 5, a = 7$, growing unboundedly with $r$ for odd $a - r$).
  2. Minimum-depth advancement $L_{\min}(d + C) \ge L_{\min}(d) + 1$ ($L_{\min}(d) = \min_{K(y) \ge d} |y|$) fails ($L_{\min}(0..8) = [2, 2, 2, 3, 3, 3, 1, 1, 1]$).
  3. Maximum-leaf-count contraction $\ell_{\max}(d + C) \le \alpha\,\ell_{\max}(d)$ ($\ell_{\max}(d) = \max_{K(y) \ge d} \ell(y)$) fails ($\ell_{\max}(0..8) = [64, 64, \dots, 64]$ is constant across all $9$ layers).
  Meanwhile, both the 3-layer and 4-layer prefix cutset laws hold across all $d$ on every tested $T_{r, a}$ ($K_{\max} = 2 r - 2$).
- **Computation (open-horizon vs. finite-tree Z3 diagnostics and inductive 3-layer cutset invariance through $H = 8$).**
  1. *Open-horizon obstruction*: Allowing open truncated subtrees at depth $H$ ($H = 4, 5, 6$) is SAT for both $C = 4$ and $C = 5$ even when $\{K \le d - 1\}$ is a prefix cutset, proving that any proof of the $C$-layer cutset law must use global finiteness of $T$ (well-founded maximal depth / finite leaf count) rather than bounded-depth local case analysis.
  2. *Unconditioned black-box failure at $H = 8$ for $C = 4$*: Without assuming $\{K \le d - 1\}$ is a prefix cutset, the black-box relaxation is UNSAT at $H \le 7$ for $C = 4$ but becomes SAT at $H = 8$ (`01, 10 in T` with $\widehat{K}(\text{`0`}) = 4, \widehat{K}(\text{`1`}) = 5$, both missing the base set).
  3. *Inductive 3-layer cutset invariance (`ih = True`)*: For *any* black-box subset $B \subseteq Q \setminus \{\varepsilon\}$ satisfying only (H1) $V_0 \subseteq B$ and (H2) $B$ is a full prefix cutset of $T$, exact propositional SAT verification confirms through height $H = 8$ (`UNSAT`) that whenever shortest-path swap distance $\widehat{K}$ to $B$ reaches $\max \widehat{K} \ge 4$, the next $3$ layers $\{1, 2, 3\}$ form a full prefix cutset of $T$ (and for $d = 0$, $\{0, 1, 2, 3\}$ is a full prefix cutset whenever $K_{\max} \ge 4$).

## Next

1. Prove the two-part inductive cutset theorem on finite maximal prefix trees $T$:
   - *Base ($d = 0$)*: If $K_{\max} \ge 4$, then $V_0 \cup V_1 \cup V_2 \cup V_3$ is a full prefix cutset of $T$.
   - *Inductive step*: If $B \subseteq Q \setminus \{\varepsilon\}$ contains $V_0$ and is a full prefix cutset of $T$, and shortest-path swap distance $\widehat{K}$ to $B$ satisfies $\max \widehat{K} \ge 4$ (or $\ge C + 1$ for any fixed constant $C$), then $\{y : 1 \le \widehat{K}(y) \le C\}$ is a full prefix cutset of $T$ (using finiteness of $T$ via well-founded descent on Type-1 sinks or minimal-cutset refinement $M_B = \min_{\preceq} (Q \setminus (\{\varepsilon\} \cup B))$).
2. Deduce $K_{\max} \le C \lfloor \log_k n \rfloor + O(1)$ by pigeonhole on the $\mu - 1 \le \lfloor \log_k n \rfloor$ nonempty proper prefixes of a shortest codeword $c_{\min} \in T$, yielding $\mathrm{pt}(A_T) = O(n \log_k n)$ and $\mathrm{rt}(A_T) = O(n \log_k^2 n)$, and formalize in Lean 4.

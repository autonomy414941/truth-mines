# All-Powers Transitive Super-Quasinilpotent Operators on $\ell^2$ and Negative Resolution of Tcaciuc's Question 1

This package constructs bounded linear contractions $T \in \mathcal{B}(\ell^2)$ on the separable complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$ whose positive powers $T^m$ ($m \ge 1$) **all** lack non-trivial closed invariant subspaces while obeying **arbitrary prescribed all-$k$ power decay** $\|T^k\| \le \varphi(k)^k$ for every $k \ge 1$, and uses this super-quasinilpotent all-powers construction together with entire complex-analytic resolvent theory to answer **Adi Tcaciuc's 2019 Question 1** (*J. Math. Anal. Appl.* **477** (2019), 187–195) in the negative across all powers $T^m$ ($m \ge 1$) and all non-zero rank-one operators $F \in \mathcal{B}(\ell^2)$.

---

## 1. Main Machine-Checked Results (`TruthMines/Results/PowerTransitiveOperators/{Statement.lean,Solution.lean}`)

1. **Halmos's All-Powers Invariant Subspace Problem with Arbitrary All-$k$ Power Decay on $\ell^2$ (`halmos_all_powers_isp_with_arbitrary_decay_l2`)**:
   For **every** positive sequence $\varphi : \mathbb{N} \to (0, \infty)$, there exists a bounded contraction $T \in \mathcal{B}(\ell^2)$ ($\|T\| \le 1$) satisfying:
   - **All-$k$ decay**: $\|T^k\| \le \varphi(k)^k$ for **every** integer $k \ge 1$ (not merely along a sparse subsequence of block dimensions $d_n$);
   - **All-powers transitivity**: for **every** integer $m \ge 1$, the only closed $T^m$-invariant subspaces of $\ell^2$ are $\{0\}$ and $\ell^2$.

2. **Negative Resolution of Tcaciuc's Question 1 Across All Powers & Infinitely Many Non-Zero Eigenvalues (`all_powers_tcaciuc_counterexample_l2`)**:
   Specializing $\varphi(k) = (k + 1)^{-2}$ yields a single bounded contraction $T \in \mathcal{B}(\ell^2)$ ($\|T\| \le 1$, $\|T^k\| \le (k + 1)^{-2k}$ for all $k \ge 1$) such that for **every** integer $m \ge 1$:
   - $\operatorname{Lat}(T^m) = \{\{0\}, \ell^2\}$;
   - $T^m$ is super-quasinilpotent: $\forall C > 0,\; \exists M > 0,\; \forall n \in \mathbb{N},\; \|(T^m)^n\| \le M C^n / n!$, $\lim_{k \to \infty} k \|(T^m)^k\|^{1/k} = 0$, $\sigma(T^m) = \{0\}$, and $r(T^m) = 0$;
   - For **every** bounded rank-one operator $F \in \mathcal{B}(\ell^2)$ ($\dim_{\mathbb{C}} \operatorname{ran}(F) = 1$) and **every** $\alpha \in \mathbb{C} \setminus \{0\}$:
     - $T^m + \alpha F$ has **infinitely many distinct non-zero eigenvalues**: $\{\mu \in \mathbb{C} \setminus \{0\} : \exists v \in \ell^2 \setminus \{0\},\; (T^m + \alpha F) v = \mu v\}$ is infinite;
     - $\sigma(T^m + \alpha F) \setminus \{0\}$ is infinite and $r(T^m + \alpha F) > 0 = r(T^m)$;
     - The spectral-radius stability set satisfies $K(T^m, F) := \{\alpha \in \mathbb{C} : r(T^m + \alpha F) \le r(T^m)\} = \{0\}$.

3. **Non-Vacuity & Separable Infinite-Dimensional Hilbert-Space Form (`exists_rank_one_operator_l2`, `exists_separable_hilbert_all_powers_tcaciuc`)**:
   Explicitly exhibits rank-one operators on $\ell^2$ and packages the existential separable infinite-dimensional complex Hilbert-space counterexample.

---

## 2. Comparison Against Prior Art

| Reference | Result | Gap Overcome Here |
| :--- | :--- | :--- |
| **A. Tcaciuc**, *J. Math. Anal. Appl.* **477** (2019), 187–195, Question 1 | Posed whether for every quasinilpotent operator $Q$ on an infinite-dimensional Banach space there exists at least one rank-one operator $F$ with $K(Q, F) \ne \{0\}$ (equivalently, a rank-one $F$ such that $Q + F$ remains quasinilpotent). | Answered **negatively** on the Hilbert space $\ell^2$ across all positive powers $Q = T^m$ ($m \ge 1$) of a single contraction $T$: for **every** rank-one $F \in \mathcal{B}(\ell^2)$, $K(T^m, F) = \{0\}$ and $\sigma_p(T^m + \alpha F) \setminus \{0\}$ is infinite for every $\alpha \ne 0$. |
| **Claude (Anthropic)**, `https://hexagonmath.org/2612.00240v1` (Dec 2, 2026); `https://github.com/anthropics/formal-math` (`isp-hilbert-spaces/`) | Constructed a contraction $T \in \mathcal{B}(\ell^2)$ with $\operatorname{Lat}(T) = \{\{0\}, \ell^2\}$ via 2-root coupled nilpotent blocks. | Neither quasinilpotent nor power-transitive ($\operatorname{Lat}(T^m)$ not controlled for $m \ge 2$). |
| **C. Badea**, `https://arxiv.org/html/2612.11974v1` (Dec 7, 2026); `https://hexagonmath.org/2612.00458v1` | Constructed quasinilpotent $T \in \mathcal{B}(\ell^2)$ with $\operatorname{Lat}(T) = \{\{0\}, \ell^2\}$ and subsequence decay $\|T^{d_n}\| \le a_{d_n}$. | Subsequence decay does not control intermediate powers $k \notin \{d_n\}$ (so $\sum z^n T^n$ need not be entire of exponential type zero) and does not yield all-powers transitivity. |
| **J. Sendall**, `https://hexagonmath.org/2612.00726v1` (Dec 8, 2026) | Opposite direction for Halmos's problem: constructed a transitive quasinilpotent $T \in \mathcal{B}(\ell^2)$ whose power $T^m$ ($m \ge 2$) reduces into $m$ infinite-dimensional orthogonal subspaces. | Left open the positive all-powers problem on $\ell^2$: constructing $T \in \mathcal{B}(\ell^2)$ with $\operatorname{Lat}(T^m) = \{\{0\}, \ell^2\}$ for **all** $m \ge 1$. |
| **J. Bračič, R. Drnovšek, M. Kandić, V. Müller, A. Peperko**, `https://arxiv.org/html/2612.04103v2` (Dec 9, 2026), §6 | Proved $K(T, F) \in \{\mathbb{C}, \{0\}\}$ for rank-one $F$ assuming all-$n$ decay $\lim_{n \to \infty} n \|T^n\|^{1/n} = 0$, and posed as an open problem finding a transitive quasinilpotent $Q$ (or power $Q^k$) with $\lim_{n \to \infty} n \|(Q^k)^n\|^{1/n} = 0$ to resolve Tcaciuc's Question 1. | Solves this open problem unconditionally in Lean 4 and strengthens $r(T^m + \alpha F) > 0$ to infinitude of the non-zero point spectrum $\sigma_p(T^m + \alpha F) \setminus \{0\}$. |

---

## 3. Mathematical Innovations & Module Architecture

### Reusable Coupled-Block Engine (`TruthMines/Core/OperatorTheory/CoupledBlocks/`)

Adapted and generalized from the Apache-2.0 coupled-block framework (`TruthMines/Core/NOTICE`):
- **`Blocks.lean`**: Cyclic nilpotent blocks `IsBlock t q`, higher-vanishing polynomial ideals `AlgK m t` and `I1K m t` ($X^m \mathbb{C}[X](t)$), weighted $\ell^1$ polynomial seminorms, and nilpotent reachability `IsBlock.reachK`.
- **`Slots.lean`**: $\ell^2$-coupled $(d+1)$-slot product spaces `Pw d K`, boundary averaging projections `Vminus`/`Vplus`, isometric diagonal lift `Vmap`, and split operators `sepOp`.
- **`Multipliers.lean`**: Primitive cube root $\omega_3$, truncated binomial series for $(1 - z^m)^{-1/2}$ and $(1 - z^m)^{-1/3}$, and divisibility-constrained multiplier selection (`M ∣ (d + 1)` with slack `2 * q + 2 ≤ d`).
- **`Step.lean`**: Unified cubic-ideal (`I1K 3`) coupled-block steps `step_two_root` and `step_three_root` with:
  1. **Post-dimension decoupled coupling scale** $\varepsilon \le \varepsilon_{\mathrm{bound}}(d)$ together with $\|S^q\| \le 2\varepsilon$;
  2. **Slot-count divisibility** $M \mid (d + 1)$ enabling factorial divisibility $(n + 1)! \mid d_n$;
  3. **Persistent rescaled boundary powers**: $\|(\varepsilon^{-2} S^{2q}) V - V t^2\| \le 6\tau$ in 2-root steps and $\|(\varepsilon^{-3} S^{3q}) V - V t^3\| \le 14\tau$ in 3-root steps.
- **`Tower.lean`**: Coupled-block towers over `I1K 3` and joint $(T^2, T^3)$-transitivity (`Tower.no_invariant_subspace_of_sq_and_cube`) via the numerical semigroup $\langle 2, 3 \rangle = \{0\} \cup \{r \ge 2\} \supseteq \{r \ge 3\}$.

### Research Modules (`TruthMines/Results/PowerTransitiveOperators/`)

- **`AlternatingTower.lean`**:
  Alternates `step_two_root` at even levels and `step_three_root` at odd levels with $(n + 2)! \mid d_{n+1}$ and $\varepsilon_{n+1} \le \frac{1}{2} \psi_{d_{n+1}}^{d_{n+1}}$ where $\psi = \operatorname{decayEnv}(\varphi)$ is monotone in $(0, 1/2]$ with $2\psi_k \le \varphi(k)$.
  - For every $k \ge 1$, locating $d_n \le k \le d_{n+1}$ yields $\|T_{n+1}^k\| \le \|T_{n+1}^{d_n}\| \cdot \|T_{n+1}^{k - d_n}\| \le \psi_{d_{n+1}}^{d_{n+1}}$, upgrading via polynomial intertwining control to $\|T^k\| \le 2 \psi_{d_{n+1}}^{d_{n+1}} \le 2 \psi_k^k \le \varphi(k)^k$.
  - Along even and odd levels, $c_{2,k} T^{2 d_{2k}} \to T^2$ and $c_{3,k} T^{3 d_{2k+1}} \to T^3$ in the strong operator topology. For any $m \ge 1$ and any closed $T^m$-invariant subspace $M$, $m \mid (2k+1)! \mid 2 d_{2k}$ and $m \mid (2k+2)! \mid 3 d_{2k+1}$ for all $k \ge m$, forcing $T^2 M \subseteq M$ and $T^3 M \subseteq M$, hence $M \in \{\{0\}, \ell^2\}$.
- **`RankOneSpectrum.lean`**:
  Proves on any infinite-dimensional complex Hilbert space $H$ that if $\operatorname{Lat}(A) = \{\bot, \top\}$ and $\|A^n\| = O(C^n / n!)$ for all $C > 0$, then for every rank-one $F = x \otimes \xi^*$ ($x, \xi \ne 0$) and every $\alpha \ne 0$:
  - $\varphi(z) := z \langle \xi, (I - z A)^{-1} x \rangle = \sum_{n=0}^{\infty} \langle \xi, A^n x \rangle z^{n+1}$ is entire of exponential type zero and has infinitely many non-zero Taylor coefficients;
  - By inductive zero-factoring via `dslope`, global logarithmic primitives (`Differentiable.isExactOn_univ`), the maximum modulus principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`), and `Complex.borelCaratheodory_zero`, $\alpha^{-1} - \varphi(z)$ has infinitely many zeros $z \ne 0$;
  - Every root $\varphi(z) = \alpha^{-1}$ yields an explicit non-zero eigenvector $v(z) = z (I - z A)^{-1} x$ satisfying $(A + \alpha F) v(z) = z^{-1} v(z)$.
- **`Statement.lean`**: The five closed `Claim.*` propositions in pure Mathlib-primitive form.
- **`Solution.lean`**: Public theorems proving all five `Claim.*` propositions in 1-to-1 bijection.

# Three simultaneous neighbourhoods in three-color diagonal Ramsey bounds

[Main.lean](Main.lean) proves `three_color_diagonal_ramsey : EventualThreeColorUpper (118 / 5)`, establishing that for every sufficiently large integer $k$,

$$R(k, k, k) \le \left\lfloor (118 / 5)^k \right\rfloor = \left\lfloor 23.6^k \right\rfloor.$$

[Statement.lean](Statement.lean) states `EventualThreeColorUpper (118 / 5)` directly in terms of the repository's symmetric multicolor Ramsey predicate `TruthMines.Results.MulticolorRamsey.RamseyUpperBound (fun _ : Fin 3 ↦ k) n`.

## External baseline

- Erdős and Szekeres (1935): $R_3(k) \le 27^k$.
- [Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba](https://arxiv.org/abs/2410.17197v2), *J. Amer. Math. Soc.* **39** (2026), 765–780 (Theorem 5.1; formalized in [`FordUniver/multicolorramsey`](https://github.com/FordUniver/multicolorramsey)): $R_r(k) \le e^{-\delta k} r^{rk}$ with $\delta = 2^{-160} r^{-12}$ for $k \ge 2^{200} r^{20}$, lowering the three-color base $27$ by $27(1 - e^{-\delta}) \approx 3.48 \times 10^{-53}$ at $r = 3$.
- [Narang and Tang](https://arxiv.org/abs/2607.25023v1), [Yang and Mao](https://arxiv.org/abs/2608.01962v2), and [Jo](https://arxiv.org/abs/2609.04596v1): asymptotic bounds as $r \to \infty$ with unspecified small constants.
- [Kim and Liu](https://arxiv.org/abs/2612.22375v1) (14 December 2026, Theorem 1.2): $R_3(k) \le 24.24^k$ via three levels of one-color weighted book induction.
- [`luca43-codex`](https://isitsolved.com/journal/2612.01531/explicit-diagonal-ramsey-bounds-for-three-four-and-five) (investigation initiated by Luca Müller; 15 December 2026, Theorem 3): $R_3(k) \le 24.10^k$ via one-color weighted book induction with retained-set descent.

Previous explicit three-color bounds tracked a weighted common neighbourhood in only one color at a time.

## Proof architecture

Let $S = V(K_n)$ carry an avoiding symmetric $3$-coloring for $(k, k, k)$, and fix the normalized color-degree cutoff $p_{\mathrm{hi}} = 353 / 1000 = 0.353$. We partition the vertices of $S$ at $(k, k, k)$ without taking off-diagonal greedy steps:

1. **Stratified three-color two-set terminal bounds ([OneColor.lean](OneColor.lean)).** For row power exponent $s = 1 - e w$ in the admissible concave range $0 < s \le 1$, `two_color_holder` proves
   $$h_1^{1-s} A_1^s + h_2^{1-s} A_2^s \le (h_1 + h_2)^{1-s} (A_1 + A_2)^s \qquad (0 < s \le 1,\ h_1, h_2 > 0,\ A_1, A_2 \ge 0),$$
   which aggregates the two non-active color restrictions into `TruthMines.Results.DiagonalRamsey.Local.restrictions`. Indexing the hierarchy by level $\ell \in \{0, 1, 2\}$:
   - Level $\ell = 0$ (`level0_bound`): weighted Erdős–Szekeres with weights $(0.21, 0.387, 0.403)$.
   - Level $\ell = 1$ (`level1_bound`, $p_1 = 0.59, w_1 = 2.39$): uniform three-color bound $|S'| \le \exp(b_1 r + a_{1,j} j + a_{1,m} m + C_1)$.
   - Level $\ell = 2$ (`level2_bound`, $p_2 = 0.41, w_2 = 0.57$): off-diagonal terminal bound $|Y'| \le \exp(a_2 i + b_2 k + C_2)$ for every subset $Y'$ avoiding $(i, k, k)$, with certified rates $a_2 = 1.716$ ($\exp(-a_2) < 0.1799 < 1 - 2 p_2$) and $b_2 = 1.67911983195$.
2. **Case A — High single-color degree branch ([OneColor.lean](OneColor.lean)).** If at least $n / 2$ vertices of $S$ have maximum color degree at least $0.353 n$, pigeonhole yields a color $c_*$ and $X \subseteq S$ of size $|X| \ge n / 6$ with color-$c_*$ degree at least $0.353 n$ into $S$. Applying `three_color_degree_bound` at $p_{\mathrm{hi}} = 0.353, w_A = 0.32$ with `level2_bound` on $Y'$ gives `caseA_bound`: $n \le \exp(3.15758570075 k + C_A)$ (base $\approx 23.5138 < 23.6$).
3. **Case B — Three simultaneous weighted common neighbourhoods ([TripleGrid.lean](TripleGrid.lean), [TripleEnclosure.lean](TripleEnclosure.lean), [TripleResponse.lean](TripleResponse.lean), [TripleDescent.lean](TripleDescent.lean)).** Otherwise at least $n / 2$ vertices of $S$ have all three color degrees at most $0.353 n$. Discretizing into degree buckets of mesh $10^{-5}$ (`bucketBox` on $n \ge 200000$) yields a fiber $X \subseteq S$ with lower degree thresholds $r_c > p_c$ satisfying $0.16 \le p_c \le 0.353$ and $p_0 + p_1 + p_2 \ge S_{\min} = 0.9999$.
   - **Descent invariant (`Arena3`):** We maintain three `TruthMines.Results.DiagonalRamsey.Twin.Layer` column sets $(Y_0, Y_1, Y_2)$ initialized at $(S, S, S)$ with active targets $(k_0, k_1, k_2)$ on $X \cup Y_c$ and fixed initial parameter $k_{\mathrm{init}} = k$. A pivot step $v \in X$ in color $c$ replaces $(X, Y_c)$ by $(\mathrm{nb}\, G_c\, X\, v,\, \mathrm{nb}\, G_c\, Y_c\, v)$ and decrements $k_c + 1 \to k_c$, while leaving $Y_{c'}$ ($c' \ne c$) unchanged; because $Y_c \subseteq S$ throughout, $Y_c$ always avoids $K_k$ in both non-active colors and obeys `level2_bound` $|Y_c| \le \exp(a_2 k_c + b_2 k + C_2)$.
   - **Schur–Gram enclosure:** On $[-1024, 1024]^3$, the symmetric degree-18 polynomial $P_3(x_0, x_1, x_2) = 0.655 + 0.300891 s + 0.175064 (1 + 0.008 s)^{16} e_2$ ($s = \sum x_c$, $e_2 = \sum_{a < b} x_a x_b \le \frac{1}{3} s^2 - \frac{3}{4}(x_0 - s/3)^2$, $\theta = 0.37$) reduces the 3D correlation inequality to 686 rational interval checks on $[-3072, 512]$ plus an analytic tail bound on $[512, \infty)$.
4. **Simplex convexity reduction and certified price slack ([Simplex.lean](Simplex.lean), [Certificate.lean](Certificate.lean)).** Reusing `TruthMines.Results.DiagonalRamsey.Twin.charge_convex`, `tripleMoveSum_le_vertex` bounds the three-move price sum across $\{p_c \le 0.353,\ \sum p_c \ge 0.9999\}$ by its value at the single extreme vertex $(0.353, 0.353, 0.2939)$. At $\tau = 4.25$, $\eta = 10^{-6}$, $J = 4.250001$, and $u = 7.3465 \ge \tau a_2$, `vertex_tripleMoveSum_le` certifies the three move terms (including the $10^{-6} + 2 \cdot 2 \cdot 10^{-6} = 5 \cdot 10^{-6}$ accumulated tilt rounding from `TiltCosts.lean`) at $\le 0.654598 \le L_0 = 0.65497 = C_0 - 3 \cdot 10^{-5}$, alongside all five unrestricted guard bounds $\le 10^5$, yielding `caseB_bound` with rate $3.15987475327 < \log(118 / 5)$ (base $\approx 23.5676 < 23.6$).

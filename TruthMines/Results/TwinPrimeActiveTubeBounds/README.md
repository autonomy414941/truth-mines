# Active tubes and improved Maynard simplex bounds

**Indexing convention**: In `Defs.lean`, `standardMaynardConstant k` and
`enlargedMaynardConstant k eps` range over $(k + 1)$-tuples `Fin (k + 1) → ℝ` on the standard
simplex $R_{k+1}$ and dilated simplex $(1 + \varepsilon) R_{k+1}$, respectively, so index `k = 2`
corresponds to the $3$-tuple constants $M_3$ and $M_{3, \varepsilon}$, index `k = 3` corresponds to
$M_4$ and $M_{4, \varepsilon}$, and index `k = 52` corresponds to $M_{53}$.

## Main Results

### 1. Exact $(k - 1)$-Dimensional Active-Tube Variational Reduction (`ActiveTubeReduction.lean`)

In D. H. J. Polymath (*Res. Math. Sci.* **1**:12, 2014, `arXiv:1407.4897`, Theorem 3.12 and §7) and
`Defs.lean`, the enlarged-simplex constant $M_{k, \varepsilon}$ (`enlargedMaynardConstant (m + 1) eps`
for $k = m + 2 \ge 2$) is defined over all signed square-integrable (and integrable) test functions
$F$ on $(1 + \varepsilon) R_k$ of strictly positive $L^2$ energy
$\int_{(1 + \varepsilon) R_k} F(t)^2\,dt > 0$ (`IsAdmissibleSimplexTest`), with no pointwise
non-negativity or marginal-vanishing condition, integrating the outer marginal over
$t_{-i} \in (1 - \varepsilon) R_{k-1}$ ($s_{-i} = \sum_{j \ne i} t_j \le 1 - \varepsilon$):
$$M_{k, \varepsilon} \;=\; \sup_{F} \frac{\sum_{i=1}^k \int_{t_{-i} \in (1 - \varepsilon) R_{k-1}} \left(\int_0^{1 + \varepsilon - s_{-i}} F(t)\,dt_i\right)^2 dt_{-i}}{\int_{(1 + \varepsilon) R_k} F(t)^2\,dt}.$$

We introduce the **boundary-defect integral operator** $A_k$ (`boundaryDefectOp`) on
$(k - 1)$-dimensional profiles $\varphi : \mathbb{R}^{k-1} \to \mathbb{R}$,
$$(A_k \varphi)(u) \;=\; \Bigl(1 + \sum_{j=1}^{k-1} u_j\Bigr)\varphi(u) \;-\; \sum_{j=1}^{k-1} \int_0^{1 - \sum_{\ell \ne j} u_\ell} \varphi(u_1, \dots, u_{j-1}, y, u_{j+1}, \dots, u_{k-1})\,dy,$$
and the **active-tube ansatz** (`activeTubeLift`)
$$F_\varphi(t) \;=\; \mathbf{1}_{(1 + \varepsilon) R_k}(t) \sum_{i=1}^k \varphi\!\left(\frac{t_{-i}}{1 - \varepsilon}\right)\mathbf{1}_{s_{-i}(t) \le 1 - \varepsilon}$$
supported on the union of the $k$ active tubes
$\{t \in (1 + \varepsilon) R_k : \sum_{j \ne i} t_j \le 1 - \varepsilon\}$.

- **Exact Unclipped-Fiber Dimensional Collapse (`activeTubeLift_fiber_integral_eq`,
  `activeTubeLift_numerator_and_denominator_eq`, `activeTubeVariationalReduction_proved`)**:
  For every $\varepsilon < 1$, the $k$ active tubes overlap in positive $k$-dimensional volume
  (all $k$ tubes contain the common sub-simplex $(1 - \varepsilon) R_k$). Write
  $\delta = 1 - \varepsilon$. Whenever $\frac{1}{3} \le \varepsilon < 1$ ($\delta \in (0, \frac{2}{3}]$),
  at every base point $s \in \delta R_{k-1}$ ($\sum_{r=1}^{k-1} s_r \le \delta$) the $i$-th marginal
  fiber $0 \le u \le 1 + \varepsilon - \sum_r s_r = 2 - \delta - \sum_r s_r$ has length
  $2 - \delta - \sum_r s_r \ge 2 - 2\delta \ge \delta$, so every cross-tube support interval
  $0 \le u \le \delta - \sum_{\ell \ne j} s_\ell \le \delta$ fits inside the fiber without
  upper-endpoint clipping (`activeTubeLift_fiber_integral_eq`). Consequently, for every
  coordinate-symmetric continuous profile $\varphi$ on $\mathbb{R}^{m+1}$ ($k = m + 2$), both the
  $k$-dimensional numerator and denominator collapse **with zero remainder** to
  $(k - 1)$-dimensional integrals on $R_{k-1}$:
  $$\mathcal{J}_{k, \varepsilon}(F_\varphi) \;=\; k (1 - \varepsilon)^{k-1} \int_{R_{k-1}} \bigl(2\varphi(u) - (1 - \varepsilon)(A_k \varphi)(u)\bigr)^2\,du,$$
  $$\mathcal{I}_{k, \varepsilon}(F_\varphi) \;=\; k (1 - \varepsilon)^{k-1} \int_{R_{k-1}} \varphi(u)\bigl(2\varphi(u) - (1 - \varepsilon)(A_k \varphi)(u)\bigr)\,du.$$
- **Sign-Changing Active-Tube Rayleigh Lower Bound (`enlargedMaynardConstant_ge_of_activeTubeRayleigh`)**:
  Because `IsAdmissibleSimplexTest` directly admits signed $L^2$ test functions of positive energy,
  $L^2$ Cauchy–Schwarz on $R_{k-1}$ yields
  $$M_{k, \varepsilon} \;\ge\; 2 - (1 - \varepsilon)\,\bar\mu$$
  for every $\frac{1}{3} \le \varepsilon < 1$ and every symmetric continuous $\varphi$ with
  strictly positive energy on the simplex $\int_{R_{k-1}} \varphi(u)^2\,du > 0$
  (`0 < standardSimplexEnergy (m + 1) φ`) satisfying
  $\langle \varphi, A_k \varphi \rangle_{R_{k-1}} \le \bar\mu \|\varphi\|_{L^2(R_{k-1})}^2$
  and $(1 - \varepsilon)\bar\mu < 2$.
- **Universal All-$\varepsilon$ Collatz–Wielandt Upper Bound (`enlargedMaynardConstant_le_of_collatzWielandt`)**:
  Across **every** $0 \le \varepsilon < 1$ (including $\varepsilon < 1/3$, i.e. $\delta > 2/3$,
  where cross-tube intervals can exceed $2 - \delta - \sum_r s_r$ and clip monotonically), any
  positive symmetric continuous dual profile $\psi > 0$ on $R_{k-1}$ satisfying
  $(A_k \psi)(u) \ge \mu\,\psi(u)$ on $R_{k-1}$ with $(1 - \varepsilon)\mu \le 2$ forces
  $$M_{k, \varepsilon} \;\le\; 2 - (1 - \varepsilon)\,\mu.$$

### 2. Universal $k = 3$ Ceiling $M_{3, \varepsilon} < 2$, Exact $k = 3 \to 4$ Parity Crossing, and Improved Simplex Bounds

| Functional | Prior Polymath8b Benchmark (`arXiv:1407.4897`) | Certified Bound in This Package | Lean Theorem |
|:---|:---|:---|:---|
| $M_{3, \varepsilon}$ ($0 \le \varepsilon < 1$, upper) | $M_{3, \varepsilon} \le \frac{3}{2}\log 5 \approx 2.41416$ (Prop. 6.5) | **$M_{3, \varepsilon} \le 2 - \frac{1 - \varepsilon}{10} < 2$** for all $\varepsilon \in [0, 1)$ | `enlargedMaynardConstant_two_le_universal`, `enlargedMaynardConstant_two_lt_two` |
| $M_{3, \varepsilon}$ ($\frac{1}{3} \le \varepsilon < 1$, lower) | — | **$M_{3, \varepsilon} \ge 2 - \frac{48253040149}{438791723898}(1 - \varepsilon)$** | `enlargedMaynardConstant_two_ge_activeTube` |
| $M_{3, 56/113}$ (lower) | $M_{3, 56/113} \ge 1.91726 = \frac{95863}{50000}$ (Rem. 7.4) | **$M_{3, 56/113} \ge \frac{21973171}{11300000} \approx 1.9445284$** | `enlargedMaynardConstant_two_record` |
| $M_{4, \varepsilon}$ ($\frac{1}{3} \le \varepsilon < 1$, lower) | — | **$M_{4, \varepsilon} \ge 2 + \frac{16278278572637}{150264146243312}(1 - \varepsilon) > 2$** | `enlargedMaynardConstant_three_ge_activeTube`, `enlargedMaynardConstant_parity_threshold_crossing` |
| $M_{4, 1/3}$ (lower) | $M_{4, 5/21} \ge 2.05411 = \frac{205411}{100000}$ (Rem. 7.4) | **$M_{4, 1/3} \ge \frac{10361}{5000} = 2.0722$** | `enlargedMaynardConstant_three_record` |
| $M_3$ (standard simplex, upper) | $M_3 \le \frac{3}{2}\log 3 \approx 1.64791843$ (Cor. 6.4) | **$M_3 \le \frac{8239}{5000} = 1.6478 < \frac{3}{2}\log 3$** | `standardMaynardConstant_two_le`, `standardMaynardConstant_two_lt_polymath_bound` |

Key structural consequences certified in `EnlargedSimplexRecordsAndCeiling.lean` and
`StandardSimplexUpperBound.lean`:
- **Universal $k = 3$ Enlarged-Simplex Ceiling (`enlargedMaynardThreeUniversalCeiling_proved`)**:
  In Polymath8b Theorem 3.12 (for $m = 1$, subject to its $\mathrm{EH}[\theta]$/$\mathrm{GEH}[\theta]$
  restrictions), deducing $\mathrm{DHL}[k, 2]$ from the enlarged-simplex constant requires
  $M_{k, \varepsilon} > 2 / \theta$, which is $> 2$ even at $\theta = 1$ (and strictly larger for
  $\theta < 1$). Our universal bound $M_{3, \varepsilon} \le 2 - \frac{1 - \varepsilon}{10} < 2$
  blocks **that Theorem 3.12 criterion** for every $\varepsilon \in [0, 1)$ (whereas Polymath8b
  Theorem 3.2(xii) obtains $\mathrm{DHL}[3, 2]$ under $\mathrm{GEH}$ via Theorems 3.14–3.15). At
  $k = 4$, by contrast, a sign-changing sextic profile on $R_3$ flips the lowest Rayleigh quotient
  of $A_4$ strictly negative ($\mu_4^* \le -\frac{16278278572637}{150264146243312} < -0.10833$) so
  that $M_{3, \varepsilon} < 2 < M_{4, \varepsilon}$ across the unclipped-fiber regime
  $\varepsilon \in [1/3, 1)$ (`enlargedMaynardConstant_parity_threshold_crossing`).
- The standard-simplex upper bound in `StandardSimplexUpperBound.lean` uses a degree-10
  polynomial weight and a degree-21 Bernstein certificate.

`Questions.lean` records the reduction and four bounds. The twin prime conjecture,
the even-shift prime-pair conjecture and the question whether $M_{53}>4$ remain open.

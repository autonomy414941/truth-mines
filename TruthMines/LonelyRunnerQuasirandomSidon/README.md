# Negative Resolution of Perarnau–Serra Open Problem 10 on Quasirandom and Sidon Lonely Runners

Lean 4 formalization resolving **Open Problem 10** from Guillem Perarnau and Oriol Serra's 60-year
survey of the Wills–Goddyn Lonely Runner Conjecture (*"The Lonely Runner Conjecture turns 60"*,
*Computer Science Review* 58, 2025, Article 100798, §11 Problem 10; `arXiv:2409.20160`).

## External Open Problem and Literature Context

For a finite nonempty set of positive integer speeds $V \subseteq \mathbb{N}_{>0}$, let
$$\mathrm{ML}(V) := \sup_{t \in \mathbb{R}} \min_{v \in V} \|t v\|$$
denote its **maximum loneliness** in the classical unshifted Wills–Goddyn Lonely Runner problem,
where $\|u\| = \min_{z \in \mathbb{Z}} |u - z|$ (`TruthMines.LonelyRunnerSpectralGap.distInt`).

Czerwiński (*"Random runners are very lonely"*, *J. Combin. Theory Ser. A* 119, 2012, 1194–1199;
Perarnau–Serra Theorem 24) proved that for every $\varepsilon > 0$, a uniformly random $k$-element
subset $V \subseteq \{1, \dots, N\}$ satisfies $\mathrm{ML}(V) \ge \frac{1}{2} - \varepsilon$ with
probability tending to $1$ as $N \to \infty$ (for fixed $k$, or $k$ growing sufficiently slowly
with $N$). Motivated by this theorem, **Perarnau and Serra (§11, Open Problem 10)** asked:

> **Problem 10 (Perarnau–Serra, 2025).** *Does Theorem 24 hold for quasirandom sets in the
> Chung–Graham `[CG1992]` sense? In particular, does it hold for Sidon sets?*

Here `[CG1992]` refers to F. R. K. Chung and R. L. Graham, *"Quasi-random subsets of
$\mathbb{Z}_n$"*, *J. Combin. Theory Ser. A* 61 (1992), 64–86, whose Theorem 1 `(EXP)` characterizes
quasirandomness of $V \subseteq \mathbb{Z}_N$ via the nontrivial $\mathbb{Z}_N$-Fourier bias
$$B(V; N) := \max_{1 \le j < N} \left|\sum_{v \in V} e^{2\pi i j v / N}\right| = o(N)$$
(equivalently $B(V; N) = o(|V|)$ for positive-density families, and extending naturally to sparse
Fourier-quasirandom subsets satisfying $B(V; N) = o(|V|)$), while a **Sidon ($B_2$) set** is a set
$V$ whose pairwise sums are all distinct up to order ($a + b = c + d \implies \{a, b\} = \{c, d\}$).

This package proves that the answer to **both parts of Perarnau–Serra Open Problem 10 is negative**
— indeed, in the strongest possible quantitative sense $\mathrm{ML}(V_m) \to 0$ rather than merely
failing $\mathrm{ML}(V_m) \ge 1/2 - \varepsilon$ — across:

1. **Every Chung–Graham Fourier-quasirandom sequence** ($B(V_m; N_m) = o(|V_m|)$), via a universal
   exponent-$1/2$ upper bound $\mathrm{ML}(V) \le 6 \sqrt{B(V; N) / |V|}$;
2. **Chung and Graham's canonical `[CG1992]` §6 quadratic-residue speed sets $Q_p$**, where we prove
   a sharp two-sided localization $\frac{1}{|Q_p| + 1} = \frac{2}{p + 1} \le \mathrm{ML}(Q_p) \le
   6\sqrt{\frac{\sqrt{p} + 1}{p - 1}} = O(p^{-1/4}) \to 0$ valid unconditionally for **every** odd
   prime $p \ge 3$ (attaining Wills's $1/(k+1)$ lower bound with equality at $p = 3$ and $p = 11$);
3. **Dense Fourier-quasirandom Sidon ($B_2$) sets**, via an unconditional construction of Singer
   $(p^2 + p + 1, p + 1, 1)$ planar cyclic difference sets over $\mathrm{GF}(p^3)$ achieving
   $B(V_p; p^2 + p + 1) = \sqrt{p}$ and $\mathrm{ML}(V_p) \le 6\sqrt{\frac{\sqrt{p}}{p + 1}} <
   6 p^{-1/4} \to 0$; and
4. **Sparse, primitive ($1 \in V$), strictly sum-free ($x + y \notin V$) Sidon ($B_2$) sets**, via
   Blanche Descartes's deterministic $C_3, C_4$-free high-chromatic graph induction and balanced
   base-$9$ edge-difference encoding, showing that even after eliminating dense modular
   quasirandomness and all $x + y = z$ / $2x = z$ additive resonances simultaneously, Sidon speed
   sets can have arbitrarily small maximum loneliness $\mathrm{ML}(V_m) < 1 / m \to 0$.

*(Literature note on linear-span LRC bounds: Fei Peng's December 2026 preprint `arXiv:2612.20846`
proves the Lonely Runner Conjecture asymptotically for speed sets of cardinality
$n \ge n_0(\varepsilon)$ bounded by $\max V \le (2 + \varepsilon) n$. Accordingly, the lower bound
$\mathrm{ML}(Q_p) \ge \frac{2}{p+1}$ in `PaleyQuasirandom.lean` is presented strictly as the
all-prime lower half of the two-sided localization of Chung–Graham's canonical `[CG1992]` §6
witness $Q_p$ for Problem 10, rather than as an independent asymptotic advance on Perarnau–Serra
Problem 6.)*

## Main Verified Theorems

### 1. Universal Quantitative $\mathbb{Z}_N$-Fourier-Bias Upper Bound (`FourierBias.lean`)

* `fourierBiasMod V N`: nontrivial $\mathbb{Z}_N$-Fourier bias
  $B(V; N) = \max_{1 \le j < N} \left\|\sum_{v \in V} e^{2\pi i j v / N}\right\|$ for $N \ge 2$.
* `maxLoneliness_le_six_sqrt_fourierBiasMod` (and ordered-tuple counterpart
  `maxLonelinessAtMost_six_sqrt_fourierBiasMod` using `IsPositiveStrictMono` and
  `MaxLonelinessAtMost` from `TruthMines.LonelyRunnerSpectralGap.Defs`):
  for every $N \ge 2$, every nonempty $V \subseteq \{1, \dots, N - 1\}$, and every $t \in \mathbb{R}$,
  $$\exists v \in V,\quad \|t v\| \le 6 \sqrt{\frac{B(V; N)}{|V|}}.$$
  The proof combines Parseval's lower bound $1 < N \cdot \frac{B(V; N)}{|V|}$ with a discrete
  convolution tent-window transfer ($\sum_{j=0}^{N-1} \|\widehat{W}_{M, q, \theta}(j)\| = M$
  identically for all real phase shifts $\theta$) across two regimes: rational grid locking when
  $t$ lies near a denominator-$q$ fraction ($1 \le q \le K$), and Weyl geometric-sum decay along
  arithmetic progressions $\{t + r / L\}_{r=0}^{K-1}$ otherwise.
* `chung_graham_quasirandom_eventually_maxLoneliness_le`: for any sequence of nonempty speed sets
  $V_m \subseteq \{1, \dots, N_m - 1\}$ ($N_m \ge 2$) satisfying
  $B(V_m; N_m) / |V_m| \to 0$, for every $\varepsilon > 0$ one eventually has
  $\mathrm{ML}(V_m) \le \varepsilon$.

### 2. Two-Sided Localization on Chung–Graham's Paley Quadratic-Residue Sets (`PaleyQuasirandom.lean`)

* `paleyResidues p`: Chung and Graham's (`[CG1992]`, §6, p. 81) canonical quasirandom subset
  $Q_p = \{v \in \{1, \dots, p - 1\} : \mathrm{IsSquare}(v \bmod p)\}$ of $\mathbb{Z}_p$.
* `paleyResidues_quasirandom_and_lonely_runner`: for **every** odd prime $p \ge 3$,
  1. $|Q_p| = (p - 1) / 2$ (`card_paleyResidues`),
  2. $B(Q_p; p) \le (\sqrt{p} + 1) / 2$ via the quadratic Gauss-sum norm identity
     $\left\|\sum_{x \in \mathbb{Z}_p} (\frac{x}{p}) e^{2\pi i j x / p}\right\|^2 = p$
     (`fourierBiasMod_paleyResidues_le`),
  3. $\exists t \in [0, 1),\; \forall v \in Q_p,\; \|t v\| \ge \frac{1}{|Q_p| + 1} = \frac{2}{p + 1}$
     via explicit closed-form rational witnesses mod $8$ (`t = a / p` for any non-residue $a$ when
     $p \equiv 1 \pmod 4$; `t = 2 / (p + 1)` when $p \equiv 3 \pmod 8$, sharp at $p = 3$ and Wills's
     tight $5$-runner set $Q_{11} = \{1, 3, 4, 5, 9\}$; and `t = 2(p + 2) / (p(p + 1))` when
     $p \equiv 7 \pmod 8$) (`paleyResidues_lonely_runner`), and
  4. $\forall t \in \mathbb{R},\; \exists v \in Q_p,\; \|t v\| \le
     6 \sqrt{\frac{\sqrt{p} + 1}{p - 1}} \to 0$.

### 3. Dense Quasirandom Sidon ($B_2$) Sets via Singer Difference Sets (`SingerSidon.lean`)

* `IsSidonFinset V`: standard $B_2$ predicate
  $\forall a, b, c, d \in V,\; a + b = c + d \to (a = c \wedge b = d) \vee (a = d \wedge b = c)$.
* `IsPlanarDifferenceSetMod V N`, `IsPlanarDifferenceSetMod.isSidonFinset`,
  `IsPlanarDifferenceSetMod.fourierBiasMod_eq`: every planar ($\lambda = 1$) cyclic difference set
  $V \subseteq \{1, \dots, N - 1\}$ modulo $N$ is an integer Sidon set with exact nontrivial
  $\mathbb{Z}_N$-Fourier bias $B(V; N) = \sqrt{|V| - 1}$.
* `exists_singer_planarDifferenceSetMod`: for every prime $p$, constructs a planar cyclic difference
  set $V_p \subseteq \{1, \dots, p^2 + p\}$ of cardinality $p + 1$ modulo $N = p^2 + p + 1$ from a
  $\mathrm{GF}(p)$-hyperplane in `GaloisField p 3` ($\mathrm{GF}(p^3)$).
* `exists_quasirandom_sidon_maxLoneliness_le` and
  `exists_quasirandom_sidon_tuple_maxLonelinessAtMost`: for every prime $p$, yields a Sidon ($B_2$)
  speed set $V_p \subseteq \{1, \dots, p^2 + p\}$ of size $p + 1$ with
  $B(V_p; p^2 + p + 1) = \sqrt{p}$ and
  $$\mathrm{ML}(V_p) \le 6 \sqrt{\frac{\sqrt{p}}{p + 1}} < \frac{6}{p^{1/4}} \longrightarrow 0.$$

### 4. Sparse Primitive Strictly Sum-Free Sidon ($B_2$) Sets (`SumFreeSidonObstruction.lean`)

* `IsSumFreeFinset V`: strict sum-freeness $\forall x \in V,\; \forall y \in V,\; x + y \notin V$.
* `exists_primitive_sumFree_sidon_maxLoneliness_lt` and
  `exists_primitive_sumFree_sidon_tuple_maxLonelinessAtMost`: for every integer $m \ge 1$,
  constructs an explicit finite speed set $V_m \subseteq \mathbb{N}_{>0}$ containing $1$ (hence
  primitive) that is simultaneously strictly sum-free and Sidon ($B_2$), yet satisfies
  $$\forall t \in \mathbb{R},\quad \exists v \in V_m,\quad \|t v\| < \frac{1}{m}.$$

## Module Layout

| File | Role |
| :--- | :--- |
| `FourierBias.lean` | `ℤ/Nℤ` Fourier bias `B(V; N)`, discrete tent-convolution transfer, `ML(V) ≤ 6 √(B(V; N) / |V|)`, and Chung–Graham `(EXP)` decay |
| `PaleyQuasirandom.lean` | Gauss-sum Fourier-bias bound and unconditional all-prime two-sided LRC/decay localization for Chung–Graham's Paley sets `Q_p` |
| `SingerSidon.lean` | Planar cyclic difference sets, unconditional `GF(p³)` Singer Sidon construction, and `O(p^{-1/4})` Sidon loneliness decay |
| `SumFreeSidonObstruction.lean` | Blanche Descartes `C₃, C₄`-free `χ > m` graph induction, balanced base-`9` edge-difference encoding, and primitive sum-free Sidon sets with `ML < 1/m` |

## References

* G. Perarnau and O. Serra, *"The Lonely Runner Conjecture turns 60"*, *Computer Science Review* 58
  (2025), 100798 (`https://doi.org/10.1016/j.cosrev.2025.100798`, `arXiv:2409.20160`), §11 Open
  Problem 10 and Theorem 24.
* F. R. K. Chung and R. L. Graham, *"Quasi-random subsets of $\mathbb{Z}_n$"*, *J. Combin. Theory
  Ser. A* 61 (1992), 64–86 (`https://doi.org/10.1016/0097-3165(92)90053-W`), Theorem 1 `(EXP)` and
  §6.
* S. Czerwiński, *"Random runners are very lonely"*, *J. Combin. Theory Ser. A* 119 (2012),
  1194–1199 (`https://doi.org/10.1016/j.jcta.2012.02.002`, `arXiv:1102.4464`).
* J. Singer, *"A theorem in finite projective geometry and some applications to number theory"*,
  *Trans. Amer. Math. Soc.* 43 (1938), 377–385.
* B. Descartes, *"Solution to Advanced Problem No. 4526"*, *Amer. Math. Monthly* 61 (1954), 352.

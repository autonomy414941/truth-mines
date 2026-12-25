# Mixed Inhomogeneous Littlewood Conjecture: Negative Resolution and Sharp `1/4` Supremum

Pure-kernel Lean 4 (`v4.35.0`) formalization resolving **Conjecture 3.1** of Sam Chow and Owen Jones, *"A note on the $p$-adic inhomogeneous Littlewood conjecture"* (`arXiv:2610.15809v1`, October 11, 2026, Section 3.2), in the negative across **all** integer shifts $n_0 \in \mathbb{Z}$ for an uncountable family of non-badly-approximable irrationals, and determining the **exact optimal supremum $1/4$** for the mixed inhomogeneous Littlewood constant.

## Problem Statement and Main Results

Let $\mathcal{D} = (d_\ell)_{\ell=1}^\infty$ be a strictly increasing sequence of positive integers such that $d_\ell \mid d_{\ell+1}$ for all $\ell$, and define the $\mathcal{D}$-adic pseudo-absolute value on $\mathbb{Z}$ by
$$|m|_{\mathcal{D}} = \min\bigl(\{1\} \cup \{d_\ell^{-1} : d_\ell \mid m\}\bigr) \quad (m \neq 0), \qquad |0|_{\mathcal{D}} = 0$$
(which coincides verbatim with $\min\{d_\ell^{-1} : d_\ell \mid m\}$ whenever $d_1 = 1$). Building on de Mathan and Teulié's mixed Littlewood conjecture (*Monatsh. Math.* **143** (2004), 229–245) and Harrap and Haynes's metrical results (*Acta Arith.* **159** (2013), 129–154), Chow and Jones (`arXiv:2610.15809v1`, Section 3.2) posed:

> **Conjecture 3.1 (Mixed inhomogeneous Littlewood, Chow–Jones 2026).** *Let $\alpha \in \mathbb{R}$ be irrational, and let $\mathcal{D} = (d_\ell)_{\ell=1}^\infty$ be an increasing sequence of positive integers such that $d_\ell \mid d_{\ell+1}$ for all $\ell$. Then, for all $n_0 \in \mathbb{Z}$ and all $\gamma \in \mathbb{R}$,*
> $$\liminf_{n \to \infty} \, n \, |n - n_0|_{\mathcal{D}} \, \|n \alpha - \gamma\| = 0.$$

We disprove Conjecture 3.1 and establish the exact $1/4$ minimax constant governing the problem:

1. **Universal Khintchine–Minkowski $1/4$ Upper Bound (`Basic.lean`)**:
   For **every** irrational $\alpha \in \mathbb{R}$, **every** dividing sequence $\mathcal{D}$, **every** integer shift $n_0 \in \mathbb{Z}$, and **every** non-grid target $\gamma \notin \mathbb{Z}\alpha + \mathbb{Z}$,
   $$\liminf_{|n| \to \infty} \, |n| \, |n - n_0|_{\mathcal{D}} \, \|n \alpha - \gamma\| \le \frac{1}{4}.$$
2. **Disproof of Conjecture 3.1 Across All Shifts $n_0 \in \mathbb{Z}$ and Uncountably Many Non-Badly-Approximable Irrationals (`DisproofAndSharpConstant.lean`)**:
   For every integer parameter $B \ge 1$ and every multiplier sequence $c : \mathbb{N} \to \mathbb{N}_{\ge 1}$, let $\alpha = [0; a_0, a_1, a_2, \dots]$ with $a_0 = 2B + 1$, $a_{2m+1} = 2B$, and $a_{2m+2} = 2 B \, c(m) \, q_{2m+1}$, and set $d_\ell = q_{2\ell+1}$ (so $d_{\ell+1} = d_\ell (2 B \, c(\ell) \, q_{2\ell+2} + 1)$). Then $\alpha$ is irrational and **not** badly approximable, $\mathcal{D} = (d_\ell)$ is a dividing sequence, and **for every $n_0 \in \mathbb{Z}$**, setting $\gamma = n_0 \alpha + \tfrac{1}{2}$ yields
   $$\liminf_{n \to +\infty} \, n \, |n - n_0|_{\mathcal{D}} \, \|n \alpha - \gamma\| \ge \frac{2B - 1}{8B} \ge \frac{1}{8} > 0$$
   (and identically for $|n| \to \infty$, as well as for the unit-prefixed dividing sequence $d'_0 = 1, d'_{\ell+1} = d_\ell$). Encoding $f : \mathbb{N} \to \mathrm{Bool}$ via $c_f(m) \in \{1, 2\}$ embeds $2^{\mathbb{N}}$ injectively into distinct non-badly-approximable counterexample irrationals.
3. **Exact $(2B - 1)/(8B)$ Spectrum and Sharp $1/4$ Supremum (`DisproofAndSharpConstant.lean`)**:
   - When $c(m) = 1$ and $\beta(m) = B$ ($B \ge 1$), both the one-sided ($n \to +\infty$) and two-sided ($|n| \to \infty$) liminfs at $\gamma = n_0 \alpha + \tfrac{1}{2}$ equal $\frac{2B - 1}{8B}$ **exactly**.
   - For the growing-parameter counterexample $\beta^*(m) = m + 1$, $c(m) = 1$ ($a_0 = 3$, $a_{2m+1} = 2(m+2)$, $a_{2m+2} = 2(m+2) q_{2m+1}$, $d^*_\ell = q_{2\ell+1}$), **every** $n_0 \in \mathbb{Z}$ with $\gamma^* = n_0 \alpha^* + \tfrac{1}{2}$ attains
     $$\liminf_{n \to +\infty} \, n \, |n - n_0|_{\mathcal{D}^*} \, \|n \alpha^* - \gamma^*\| = \liminf_{|n| \to \infty} \, |n| \, |n - n_0|_{\mathcal{D}^*} \, \|n \alpha^* - \gamma^*\| = \frac{1}{4},$$
     matching the universal $1/4$ upper bound and proving that the supremum (and attained maximum) of the two-sided mixed inhomogeneous Littlewood constant over all non-grid configurations is **$1/4$**.

## Mathematical Mechanism

- **Odd-Index Convergent Dividing Lock & Level-Shift Alternating Error Law**:
  Because $a_0$ is odd and every $a_k$ ($k \ge 1$) is even, **every** convergent denominator $q_k$ of $\alpha$ is odd (`IsOddEvenBounded.odd_cfQ`), preventing half-convergent denominators $q_k / 2$ from annihilating $\|t \alpha - 1/2\|$. Choosing **odd-indexed** convergent denominators $d_\ell = q_{2\ell+1}$ and enforcing $q_{2\ell+1} \mid a_{2\ell+2}$ locks the residual angle $\theta_{\ell+1} = p_{2\ell+1} - q_{2\ell+1} \alpha > 0$ into a closed-form continued fraction $b_\ell = [0; q_{2\ell+2}, a_{2\ell+2}/q_{2\ell+1}, q_{2\ell+1} a_{2\ell+3}, \dots]$ whose initial partial quotient $q_{2\ell+2}$ is again **odd** and whose subsequent partial quotients are all **even** and $\ge 2 \beta(\ell+1)$ (`shifted_cfErr_even_and_odd`, `hasAlternatingErrors_shifted`, `isOddEvenBounded_shiftedPQ`).
- **Sharpened Parity-Legendre Inequality (`ParityContinuedFractions.lean`)**:
  Whenever $b = [0; b_0, b_1, \dots]$ has $b_0 \ge 2B + 1$ odd and $b_{r+1} \ge 2B$ even, every coprime fraction $u / v$ with **even** denominator $v \ge 2$ falls strictly inside a convergent bracket $Q_r < v < Q_{r+1}$ and satisfies $v |v \theta - u| > \frac{2B - 1}{2B}$ (`IsOddEvenBounded.even_denom_mul_abs_sub_gt`), minimized at the semi-convergents $c \in \{1, b_{s+1} - 1\}$ with $d = 1$. Writing $2(t \theta - 1/2 - N) = V \theta - U$ with $U = 2N + 1$ odd and $V = 2t$ even forces $g = \gcd(U, V)$ odd and $v = V / g \ge 2$ even, yielding $t \|t \theta - 1/2\| = \frac{g^2}{4} v |v \theta - u| > \frac{2B - 1}{8B}$.
- **Contrast with Single-Prime $p$-Adic Inhomogeneous Littlewood**:
  In our construction, consecutive ratios $d_{\ell+1} / d_\ell = 2 \beta(\ell+1) c(\ell) q_{2\ell+2} + 1$ grow super-exponentially; by contrast, for a fixed prime power sequence $d_\ell = p^\ell$ (`Chow–Jones Conjecture 1.6`), intermediate powers $p^s$ between consecutive convergent denominators are unconstrained and Conjecture 1.6 remains open in full generality (known for Lebesgue-a.e. $\alpha$ and all quadratic irrationals by Aka, Gorodnik, Vishe, and Yifrach, `arXiv:2609.26137`). Unlike the real 2D inhomogeneous Littlewood counterexamples of Moshchevitin (`arXiv:2612.15829v1`, supremum $1/8$) and Moshchevitin–Shulga (`hexagon:2612.01238v1`, constant $2^{-(d+1)}$), here one valuation is discrete/non-Archimedean ($|n - n_0|_{\mathcal{D}} \in \{1, d_\ell^{-1}\}$), raising the optimal constant from $1/8$ all the way to Khintchine's rank-one inhomogeneous constant $1/4$.

## Module Layout and Key Declarations

| File | Declaration | Mathematical Result |
| :--- | :--- | :--- |
| `Basic.lean` | `distInt_eq_csInf`, `IsDividingSeq.pseudoAbs_eq_csInf_insert`, `IsDividingSeq.pseudoAbs_eq_csInf_of_dvd` | Equivalence of `distInt` and `pseudoAbs` with `sInf` definitions |
| `Basic.lean` | `khintchine_minimax_le_one_fourth`, `mixed_inhomogeneous_two_sided_exists_le_one_fourth` | Khintchine two-choice minimax and coprime congruence upper witnesses |
| `Basic.lean` | `mixed_inhomogeneous_two_sided_liminf_le_one_fourth` | Universal $\liminf_{|n|\to\infty} |n| |n - n_0|_{\mathcal{D}} \|n\alpha - \gamma\| \le 1/4$ for all $\gamma \notin \mathbb{Z}\alpha + \mathbb{Z}$ |
| `ParityContinuedFractions.lean` | `cfVal_injective`, `HasAlternatingErrors.irrational`, `HasAlternatingErrors.not_badly_approximable` | Gauss-shift injectivity, irrationality, and non-badly-approximable criterion |
| `ParityContinuedFractions.lean` | `IsOddEvenBounded.even_denom_mul_abs_sub_gt`, `IsOddEvenBounded.half_shift_mul_distInt_gt` | Sharpened parity-Legendre inequality $v |v\theta - u| > \frac{2B-1}{2B}$ and $t \|t\theta - 1/2\| > \frac{2B-1}{8B}$ |
| `ParityContinuedFractions.lean` | `IsOddEvenBounded.tail_half_shift_mul_distInt_gt`, `IsOddEvenBounded.semi_convergent_witness_upper_bound` | Asymptotic tail parity lower bound and matching semi-convergent upper witness |
| `DisproofAndSharpConstant.lean` | `shifted_cfErr_even_and_odd`, `hasAlternatingErrors_shifted`, `isOddEvenBounded_shiftedPQ` | Exact closed-form level-shift alternating error law across all levels $\ell \ge 0$ |
| `DisproofAndSharpConstant.lean` | `chow_jones_conjecture_3_1_false_all_shifts` | Refutation of Chow–Jones Conjecture 3.1 for all $n_0 \in \mathbb{Z}$ ($\liminf \ge \frac{2B-1}{8B} > 0$) |
| `DisproofAndSharpConstant.lean` | `chow_jones_conjecture_3_1_false_mathlib_primitives`, `chow_jones_conjecture_3_1_false_unit_dividing_primitives` | Zero-custom-definition refutations stated purely in Mathlib primitives (both $d_0 > 1$ and $d_0 = 1$ forms) |
| `DisproofAndSharpConstant.lean` | `uncountable_counterexamples_injective` | Injective embedding $(\mathbb{N} \to \mathrm{Bool}) \hookrightarrow \mathbb{R}$ into non-badly-approximable counterexamples |
| `DisproofAndSharpConstant.lean` | `constant_param_exact_liminf` | Exact one-sided and two-sided liminf $\frac{2B - 1}{8B}$ for constant-parameter families |
| `DisproofAndSharpConstant.lean` | `optimal_counterexample_exact_one_fourth`, `mixed_inhomogeneous_sharp_supremum_one_fourth` | Exact attainment of $1/4$ (one-sided and two-sided) and supremum $= 1/4$ |

## References

- S. Chow and O. Jones, *"A note on the $p$-adic inhomogeneous Littlewood conjecture"*, `arXiv:2610.15809v1` (2026), Section 3.2, Conjecture 3.1.
- M. Aka, A. Gorodnik, P. Vishe, and Y. Yifrach, *"The Fully Inhomogeneous $p$-Adic Littlewood Conjecture"*, `arXiv:2609.26137` (2026).
- N. Moshchevitin, *"Disproof of the inhomogeneous version of Littlewood conjecture"*, `arXiv:2612.15829v1` (2026).
- N. Moshchevitin and N. Shulga, *"Counterexamples to the inhomogeneous Littlewood conjecture: higher dimensions, Hausdorff dimension and algebraic independence"*, `hexagon:2612.01238v1` (2026).
- S. Harrap and A. Haynes, *"The mixed Littlewood conjecture for pseudo-absolute values"*, *Acta Arith.* **159** (2013), 129–154.
- B. de Mathan and O. Teulié, *"Problèmes diophantiens simultanés"*, *Monatsh. Math.* **143** (2004), 229–245.
- A. Khintchine, *"Über eine Klasse linearer diophantischer Approximationen"*, *Rend. Circ. Mat. Palermo* **50** (1926), 170–195.


## Specification and Open Question Note

`Statement.lean` and `Solution.lean` formalize and prove `Claim.chowJonesMixedInhomogeneousLittlewoodDisproof` and `Claim.mixedInhomogeneousLittlewoodSharpSupremum`. The unproved single-prime `p`-adic inhomogeneous Littlewood conjecture (`PAdicInhomogeneousLittlewoodConjecture`, Chow–Jones Conjecture 1.6) from legacy `Questions.lean` is omitted from `Statement.lean` and preserved in the prose discussion above.

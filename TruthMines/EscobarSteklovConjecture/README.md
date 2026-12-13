# Escobar's Steklov Eigenvalue Conjecture

Pure-kernel Lean 4 formalization of **Escobar's Steklov Eigenvalue Conjecture (1999)** and a strict all-dimension improvement over **Duncan–Kumar (2024)** (`arXiv:2406.18290v1`).

## Mathematical Overview

Let $(M^{n+1}, g)$ ($n \ge 2$) be a compact connected Riemannian manifold with nonempty smooth boundary $\Sigma = \partial M$, $\mathrm{Ric}_g \ge 0$ in $M$, and boundary second fundamental form $A_g \ge \kappa g|_\Sigma$ ($\kappa > 0$). Escobar (1997) proved $\sigma_1 > \kappa / 2$ for $n \ge 2$ and conjectured $\sigma_1 \ge \kappa$ (Escobar 1999). Duncan–Kumar (2024, Theorems 1.2, 1.6, 1.9, 3.5) established the first quantitative improvement over $\kappa/2$ without sectional-curvature positivity.

We strictly improve Duncan–Kumar's bound in every finite dimension $n \ge 2$ via two elementary mechanisms:
1. **Traceless-Hessian Bochner–Reilly factor**: Because $\Delta f = 0$, $\mathrm{tr}(\nabla^2 f) = 0$, so $|\nabla^2 f(\nabla f, \nabla d)| \le \sqrt{\frac{n}{n+1}}\,|\nabla f|\,|\nabla^2 f|$ (`traceless_symm_row_normSq_le`), sharpening $2|\nabla^2 f(\nabla f, \nabla d)| \le \frac{n}{n+1}\varepsilon |\nabla f|^2 + \varepsilon^{-1}|\nabla^2 f|^2$.
2. **Normal-derivative Steklov energy retention**: Retaining $\int_\Sigma f_\nu^2 = \sigma \int_M |\nabla f|^2 \ge \sigma \int_{M_\delta} |\nabla f|^2$ in the collar gradient inequality yields $\varepsilon \int_\Sigma |\nabla^T f|^2 \le \int_{M_\delta} |\nabla^2 f|^2 + \varepsilon(\frac{n}{n+1}\varepsilon + E - \sigma)\int_{M_\delta} |\nabla f|^2$ (`sharpened_steklov_collar_lemma`).

Combining both with the Reilly–Steklov master inequality gives `sharpenedEscobarBound n κ a E` as the unique root $> \kappa/2$ of
$$\frac{2(n-1)}{n+1}\sigma^2 + \left(2E - \frac{n^2 + 4n - 1}{n+1}\kappa\right)\sigma - \left(a^2 + \kappa E - \frac{n}{n+1}\kappa^2\right) = 0,$$
which strictly beats `duncanKumarBound n κ a E` for every $n \ge 2$, $\kappa > 0$, $a \ge 0$, and $E \in \mathbb{R}$ (`duncanKumarBound_lt_sharpenedEscobarBound`). On the unit 3-ball $B^3$ ($n=2, \kappa=1, a=0, \beta=0, K=1, \delta=\sqrt{2}-1$, $E = 3 + 2\sqrt{2}$), Duncan–Kumar gives $\approx 0.5995 < 3/5$, whereas our sharpened bound exceeds $614/1000 = 0.614 > 3/5$ (`sharpened_unit_3ball_surpasses_three_fifths`).

## Comparison with Prior Work

| Setting / Theorem | Duncan–Kumar (2024) | This Formalization | Lean Witness |
| :--- | :--- | :--- | :--- |
| Traceless Hessian directional Young | $\|\nabla^2 f(\nabla f, \nabla d)\| \le \|\nabla f\|\|\nabla^2 f\|$ | Factor $\frac{n}{n+1}$ (`‖He‖² ≤ (n/(n+1)) ‖H‖_F²`) | `traceless_symm_row_normSq_le` |
| Sectional-upper collar (Thm 1.2) | `duncanKumarBound n κ a E` | `sharpenedEscobarBound n κ a E > duncanKumarBound` | `sharpened_escobar_theorem_1_2` |
| Ricci-upper collar (Thm 1.9) | `duncanKumarBound n κ a (n P_{b,H})` | `sharpenedEscobarBound n κ a (n P_{b,H})` | `sharpened_escobar_ricci_upper_bound` |
| Relaxed convexity (Thms 1.6, 3.5) | Drops `n/(n+1)` and `σ ∫_{M_δ} \|∇f\|²` | Retains both in quadratic inequality | `sharpened_escobar_relaxed_convexity_bound` |
| Unit 3-ball $B^3$ benchmark | `< 3 / 5` ($\approx 0.5995$) | `> 614 / 1000` ($\approx 0.6145 > 3/5$) | `sharpened_unit_3ball_surpasses_three_fifths` |
| Negative-Ricci spectral gap (Prop 3.8) | $(a^2 / (n\kappa), \kappa / 2]$ empty | $(a^2 / (n\kappa), \kappa / 2]$ empty | `steklov_negative_ricci_spectral_gap` |

## Module Structure

- `TracelessHessianAlgebra.lean`: Basis-free proof of `traceless_symm_row_normSq_le` and `traceless_hessian_directional_young`.
- `ParallelHypersurfaceComparison.lean`: Riccati comparison functions `ebetaK`, `fbetaKappaK`, `pbH`, `qbKappaH`, `deltaCutoff`, `riccati_tan_ode`, `duncanKumarBound`, `sharpenedEscobarBound`, and `duncanKumarBound_lt_sharpenedEscobarBound`.
- `SteklovReillyCollarFramework.lean`: `EscobarManifoldHypotheses`, `SteklovEigenfunctionData`, `reilly_steklov_master_inequality`, `sharpened_steklov_collar_lemma`, and `euclideanBallSteklovData`.
- `SharpenedEscobarBounds.lean`: `escobar_half_kappa_strict_lower_bound`, `sharpened_escobar_collar_bound`, `sharpened_escobar_theorem_1_2`, `sharpened_escobar_ricci_upper_bound`, `sharpened_escobar_relaxed_convexity_bound`, `steklov_negative_ricci_spectral_gap`, and `sharpened_unit_3ball_surpasses_three_fifths`.
- `Questions.lean`: `@[open_question]` registration for `EscobarSteklovEigenvalueConjecture` and settled theorems.

## References

- J. A. J. Duncan and A. Kumar, *The first Steklov eigenvalue on manifolds with non-negative Ricci curvature and convex boundary*, `arXiv:2406.18290v1` (2024).
- J. F. Escobar, *The geometry of the first non-zero Steklov eigenvalue*, J. Funct. Anal. **150** (1997), 544–556.
- J. F. Escobar, *An isoperimetric inequality and the first Steklov eigenvalue*, J. Funct. Anal. **165** (1999), 101–116.

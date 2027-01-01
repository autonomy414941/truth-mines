# Hopf's Maximal Ergodic Theorem and Birkhoff's Pointwise Ergodic Theorem

This directory formalizes the Hopf Maximal Ergodic Theorem (via Garsia's
1965 elementary proof) and Birkhoff's Pointwise Ergodic Theorem (in both its
general conditional-expectation form on finite measure spaces and its ergodic
constant-limit specialization, together with $L^1$ mean ergodic convergence
and asymptotic visit frequencies) directly on top of Mathlib's
`MeasurePreserving`, `Ergodic`, `birkhoffSum`, `birkhoffAverage`,
`MeasurableSpace.invariants`, `Integrable`, and `condExp` APIs.

## Gap in Mathlib v4.35.0 and `TruthMines/Core/`

Mathlib v4.35.0 provides `MeasurePreserving`, `Ergodic`, `birkhoffSum`,
`birkhoffAverage`, the $T$-invariant $\sigma$-algebra `MeasurableSpace.invariants`
(`Mathlib.MeasureTheory.MeasurableSpace.Invariants`, reused directly here), and
the von Neumann Mean Ergodic Theorem in Hilbert spaces
(`Mathlib.Analysis.InnerProductSpace.MeanErgodic`), but does not contain the
Hopf Maximal Ergodic Theorem, Birkhoff's Pointwise Ergodic Theorem, or $L^1$
mean ergodic convergence. (Upstream Mathlib has ongoing work such as
`Dynamics/BirkhoffSum/Maximal.lean` and PR #42078 post-v4.35.0; this package can
be consolidated against those on a future Mathlib upgrade.) `TruthMines/Core/Dynamics/`
previously contained no modules.

## Modules

| Module | Contents |
|---|---|
| `MaximalErgodic.lean` | Garsia's nonnegative maximal partial sum `nonnegMaxBirkhoffSum`, finite- and infinite-horizon Hopf Maximal Ergodic Theorems (strict and non-strict), and invariant-set upper/lower threshold inequalities for Birkhoff averages. |
| `BirkhoffErgodic.lean` | Pointwise a.e. invariance of extended-real `limsup`/`liminf`, Birkhoff's Pointwise Ergodic Theorem (`condExp` w.r.t. `MeasurableSpace.invariants T`), $L^1$ mean ergodic convergence (integral and `eLpNorm` forms), ergodic constant-limit specializations, and measurable-set visit-frequency corollaries. |

## Key Declarations

| Declaration | Module | Summary |
|---|---|---|
| `nonnegMaxBirkhoffSum` | `MaximalErgodic` | $\max_{0 \le k \le n} S_k f(x)$ used in Garsia's proof. |
| `hopf_maximal_ergodic_fin_of_subset` | `MaximalErgodic` | Finite-horizon Hopf Maximal Ergodic Theorem for any null-measurable set sandwiched between $\{ \max_{1 \le k \le n} S_k f > 0 \}$ and $\{ \max_{1 \le k \le n} S_k f \ge 0 \}$. |
| `hopf_maximal_ergodic_fin`, `hopf_maximal_ergodic_fin_nonneg` | `MaximalErgodic` | Finite-horizon Hopf Maximal Ergodic Theorem (strict and non-strict). |
| `hopf_maximal_ergodic`, `hopf_maximal_ergodic_nonneg` | `MaximalErgodic` | Infinite-horizon Hopf Maximal Ergodic Theorem on $\{x \mid \exists n \ge 1,\ 0 < S_n f(x)\}$ (and $\ge 0$). |
| `hopf_maximal_ergodic_invariant_set` | `MaximalErgodic` | Restriction to any null-measurable almost-invariant set $A$. |
| `hopf_maximal_ergodic_threshold_gt`, `hopf_maximal_ergodic_threshold_lt` | `MaximalErgodic` | Upper and lower threshold bounds $a\,\mu(A \cap E_a) \le \int_{A \cap E_a} f\,d\mu$ and $\int_{A \cap F_b} f\,d\mu \le b\,\mu(A \cap F_b)$ for Birkhoff averages on a finite-measure almost-invariant set $A$. |
| `birkhoff_pointwise_ergodic` | `BirkhoffErgodic` | For `MeasurePreserving T μ μ`, `[IsFiniteMeasure μ]`, and `Integrable f μ`, `birkhoffAverage ℝ T f n x → μ[f | MeasurableSpace.invariants T] x` for $\mu$-a.e. $x$. |
| `birkhoff_L1_ergodic`, `birkhoff_eLpNorm_one_ergodic` | `BirkhoffErgodic` | $L^1$ mean ergodic convergence of `birkhoffAverage ℝ T f n` to `μ[f | MeasurableSpace.invariants T]`. |
| `condExp_invariants_ae_eq_const_of_ergodic`, `ae_tendsto_birkhoffAverage_const_of_ergodic` | `BirkhoffErgodic` | For `Ergodic T μ` and `[IsFiniteMeasure μ]`, a.e. convergence to $(\mu(\mathrm{univ}))^{-1} \int f\,d\mu$. |
| `ae_tendsto_birkhoffAverage_integral_of_ergodic` | `BirkhoffErgodic` | Probability-space specialization with limit $\int f\,d\mu$. |
| `ae_tendsto_birkhoffAverage_indicator_of_ergodic`, `ae_tendsto_visitFrequency_of_ergodic`, `ae_tendsto_visitFrequency_prob_of_ergodic` | `BirkhoffErgodic` | Asymptotic visit frequency of any measurable set along almost every orbit of an ergodic transformation. |

## References

- G. D. Birkhoff, *Proof of the ergodic theorem*, Proc. Natl. Acad. Sci. USA 17 (1931), 656–660.
- A. M. Garsia, *A simple proof of E. Hopf's maximal ergodic theorem*, J. Math. Mech. 14 (1965), 381–382.
- P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79 (1982), §1.6 and Theorem 1.14.
- M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer GTM 259 (2011), Proposition 2.26 and Theorem 2.30.
- U. Krengel, *Ergodic Theorems*, de Gruyter (1985), Ch. 1, §1.2 and Theorem 2.3.

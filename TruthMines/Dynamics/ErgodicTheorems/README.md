# Maximal, Pointwise, and $L^1$ Mean Ergodic Theorems

This `TruthMines/Dynamics/ErgodicTheorems` concept package formalizes the maximal ergodic theorem
(via Garsia's 1965 elementary proof), Birkhoff's pointwise ergodic theorem (in both its general
conditional-expectation form on finite measure spaces and its ergodic constant-limit
specialization), $L^1$ mean ergodic convergence, and asymptotic orbit visit-frequency laws
directly on top of Mathlib's `MeasurePreserving`, `Ergodic`, `birkhoffSum`, `birkhoffAverage`,
`MeasurableSpace.invariants`, `Integrable`, and `condExp` APIs.

## Relationship to Mathlib

Mathlib v4.35.0 provides `MeasurePreserving`, `Ergodic`, `birkhoffSum`, `birkhoffAverage`, the
$T$-invariant $\sigma$-algebra `MeasurableSpace.invariants`
(`Mathlib.MeasureTheory.MeasurableSpace.Invariants`, reused directly here), and the von Neumann
Mean Ergodic Theorem in Hilbert spaces (`Mathlib.Analysis.InnerProductSpace.MeanErgodic`), while
the Hopf maximal ergodic theorem, Birkhoff's pointwise ergodic theorem, and $L^1$ mean ergodic
convergence are formalized here. (Upstream Mathlib has related ongoing work post-v4.35.0, such as `Dynamics/BirkhoffSum/Maximal.lean` and PR #42078, against which this concept can be consolidated on a future Mathlib upgrade.)

## Modules & Main Declarations

| Declaration | Module | Source | Summary |
| :--- | :--- | :--- | :--- |
| `nonnegMaxBirkhoffSum` | `Statement.lean` | Garsia 1965 | Public vocabulary definition $\max_{0 \le k \le n} S_k f(x)$. |
| `maximal_partial_sum_algebraic_laws`, `measure_preserving_average_and_invariants_laws`, `maximal_ergodic_finite_sandwich`, `maximal_ergodic`, `maximal_ergodic_invariant_thresholds` | `Theorem.lean` | Hopf 1954; Garsia 1965; Walters §1.6 | Exported maximal partial-sum / average laws, finite-horizon sandwich inequality, finite/infinite-horizon maximal ergodic theorems, and almost-invariant threshold bounds. |
| `pointwise_ergodic_condExp`, `mean_ergodic_L1_condExp`, `ergodic_space_average_convergence`, `ergodic_visit_frequency` | `Theorem.lean` | Birkhoff 1931; Walters Theorem 1.14; Einsiedler & Ward Theorem 2.30 | Exported pointwise a.e. ergodic convergence to `μ[f | MeasurableSpace.invariants T]`, $L^1$ / `eLpNorm` mean ergodic convergence, ergodic constant-limit specializations, and visit-frequency corollaries. |
| `hopf_maximal_ergodic_fin_of_subset`, `hopf_maximal_ergodic_fin`, `hopf_maximal_ergodic_fin_nonneg`, `hopf_maximal_ergodic`, `hopf_maximal_ergodic_nonneg` | `Proof/MaximalErgodic.lean` | Hopf 1954; Garsia 1965 | Internal proof implementations of the finite- and infinite-horizon maximal ergodic theorems. |
| `hopf_maximal_ergodic_invariant_set`, `hopf_maximal_ergodic_threshold_gt`, `hopf_maximal_ergodic_threshold_lt` | `Proof/MaximalErgodic.lean` | Walters §1.6; Einsiedler & Ward Prop. 2.26 | Internal proof implementations of invariant-set restrictions and upper/lower Birkhoff-average threshold bounds. |
| `birkhoff_pointwise_ergodic`, `birkhoff_L1_ergodic`, `birkhoff_eLpNorm_one_ergodic` | `Proof/BirkhoffErgodic.lean` | Birkhoff 1931; Walters Theorem 1.14 | Internal proof implementations of pointwise a.e. and $L^1$ mean ergodic convergence. |
| `condExp_invariants_ae_eq_const_of_ergodic`, `ae_tendsto_birkhoffAverage_const_of_ergodic`, `tendsto_L1_birkhoffAverage_const_of_ergodic`, `ae_tendsto_birkhoffAverage_integral_of_ergodic`, `ae_tendsto_birkhoffAverage_indicator_of_ergodic`, `ae_tendsto_visitFrequency_of_ergodic`, `ae_tendsto_visitFrequency_prob_of_ergodic` | `Proof/BirkhoffErgodic.lean` | Birkhoff 1931; Walters Theorem 1.14 | Internal proof implementations of ergodic space-average and measurable-set visit-frequency specializations. |

## References

- G. D. Birkhoff, "Proof of the ergodic theorem," *Proc. Natl. Acad. Sci. USA* 17 (1931), 656–660.
- E. Hopf, "The general temporally discrete Markoff process," *J. Ration. Mech. Anal.* 3 (1954), 13–45.
- A. M. Garsia, "A simple proof of E. Hopf's maximal ergodic theorem," *J. Math. Mech.* 14 (1965), 381–382.
- P. Walters, *An Introduction to Ergodic Theory*, Springer GTM 79 (1982), §1.6 and Theorem 1.14.
- M. Einsiedler and T. Ward, *Ergodic Theory with a view towards Number Theory*, Springer GTM 259 (2011), Proposition 2.26 and Theorem 2.30.

## License

MIT License (see file headers `SPDX-License-Identifier: MIT`).

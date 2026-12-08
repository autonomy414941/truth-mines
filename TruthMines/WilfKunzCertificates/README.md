# A strict gap in the asymptotic Wilf density (`WilfKunzCertificates`)

This module formalizes the complete proof of the strict asymptotic Wilf density gap, the finiteness of Wilf counterexamples at every fixed embedding dimension, and the negative resolution of Zhai's limiting density equality question from [`experiments/wilf-kunz-certificates/README.md`](../../experiments/wilf-kunz-certificates/README.md).

Let $S \subset \mathbb{N}$ be a numerical semigroup (`AddSubmonoid ℕ` with finite complement `(Set.univ \ (S : Set ℕ)).Finite`) of multiplicity $m(S)$, embedding dimension $e(S)$, conductor $c(S)$, and left element count $n(S) = |S \cap [0, c(S))|$. For every $e \ge 3$ and $d = e - 1 \ge 2$, the module defines the explicit rational constants

$$
\gamma_d = \frac{1}{128 d (d + 1)}, \qquad
v_d = \frac{1}{4 (d + 1)}, \qquad
r_d = \frac{v_d \gamma_d}{32}, \qquad
t_d = 1 - \frac{1}{16 d}, \qquad
M_0(d) = \left(1 + \frac{1}{r_d}\right)^d,
$$

$$
\delta_d = \min\left\{\frac{1}{2 M_0(d)},\, v_d,\, 2 v_d r_d,\, \frac{\gamma_d}{d}\left(\frac{\gamma_d^2}{2}\right)^d\right\}, \qquad
b_e = \frac{\delta_{e - 1}}{2 e} > 0, \qquad
C_e = \left(1 + \frac{2 e}{\delta_{e - 1}}\right)^e - 1,
$$

and proves unconditionally from Mathlib's `AddSubmonoid ℕ`:

| Declaration | Mathematical content |
| :--- | :--- |
| `IsNumericalSemigroup`, `conductor`, `leftCount`, `multiplicity`, `minGens`, `embeddingDim` | Genuine numerical semigroups as cofinite additive submonoids of $\mathbb{N}$ and their invariants (`closure_minGens`, `minGens_subset_of_closure_eq`, `embeddingDim_le_multiplicity`). |
| `wilf_of_multiplicity_eq_embeddingDim`, `two_mul_leftCount_eq_conductor_of_embeddingDim_eq_two` | Exact boundary cases $m(S) = e(S) \implies c(S) \le e(S) n(S)$ and $e(S) = 2 \implies 2 n(S) = c(S)$. |
| `apery`, `maxApery_eq`, `two_mul_sum_apery`, `aperyDownset`, `wilf_surplus_and_leftCount_identities` | Apéry representatives $a_r$, Selmer genus sum, lexicographically minimal Apéry factorization downset $B \subset \mathbb{N}^d$ ($|B| = m$, coordinate units in $B$, residue injectivity modulo $m$), fiber-reflection column-slack identity (1), and Wilf surplus/density identities (2). |
| `weighted_downset_defect_ge_half_max`, `simplex_not_residue_sdr` | **Lemma 1** ($H \ge \beta / 2$ for any non-simplex finite downset containing the coordinate units with positive real weights, via minimal-hole fibers and the two-weight arithmetic progression) and **Lemma 2** ($P_h$ is never a residue SDR for $d, h \ge 2$). |
| `apery_eta_ge_one_div_two_mul_multiplicity`, `wilf_of_conductor_ge_quadratic_threshold` | Finite relative deficit $\eta(S) \ge 1 / (2 m(S))$ for $m(S) > e(S) \ge 3$ and quadratic conductor sufficiency $c(S) + m(S) - 1 \ge m(S)(e(S) - 2)(m(S) - 1) \implies c(S) \le e(S) n(S)$. |
| `all_mesh_lt_gamma`, `mesh_simplex_subset_downset`, `no_mesh_simplex_residue_sdr`, `apery_eta_ge_wilfDelta` | Coarse-coordinate elimination ($\lambda_i < \gamma_d$), discrete two-sweep stationary conditional coordinate refresh forcing $t_d \Delta \cap \mathbb{N}^d$-mesh points into $B$, signed-bipyramid binomial packing contradiction ($\frac{3}{2} \cdot \frac{117}{128} > \frac{128}{127}$), and uniform relative deficit $\eta(S) \ge \delta_{e - 1}$. |
| `strict_wilf_density_gap`, `strict_wilf_density_gap_real` | **Main Theorem:** for $e(S) \ge 3$, $m(S) > e(S)$, and $c(S) > C_{e(S)}$, one has $\frac{n(S)}{c(S)} > \frac{1}{e(S)} + b_{e(S)}$ (in both $\mathbb{Q}$ and $\mathbb{R}$). |
| `finite_wilf_counterexamples_fixed_embedding_dim` | **Finiteness Corollary:** for every fixed $e \in \mathbb{N}$, $\{S : e(S) = e \wedge e \cdot n(S) < c(S)\}$ is finite. |
| `zhaiF`, `zhaiF_eq_half_of_dim_two`, `zhai_limit_exists_and_ge`, `zhai_limit_ne_inv` | **Zhai's Limit Question (Zhai §5, Question 1):** $F(M, 2) = 1/2$ for all $M$, while for every $e \ge 3$ the limit $L = \lim_{M \to \infty} F(M, e)$ exists and satisfies $L \ge \frac{1}{e} + b_e > \frac{1}{e}$, so $L \ne \frac{1}{e}$. |

[`Questions.lean`](Questions.lean) registers two `@[open_question]` propositions for `#frontier`: `FiniteWilfCounterexamplesAtFixedEmbeddingDim`, settled by `finiteWilfCounterexamplesAtFixedEmbeddingDim_proved`, and `ZhaiLimitingDensityEqualsInverseEmbeddingDim`, refuted by `zhaiLimitingDensityEqualsInverseEmbeddingDim_refuted`. The exact value of $\lim_{M \to \infty} F(M, e)$ for $e \ge 3$ and Wilf's conjecture itself stay open.

## Verification

From a full Lake build workspace:

```sh
lake build TruthMines.WilfKunzCertificates.Questions
python3 tools/verify_lean.py --compiled TruthMines/WilfKunzCertificates/*.lean
```

Against the standalone prebuilt Mathlib environment:

```sh
lean-mathlib TruthMines/WilfKunzCertificates/Main.lean
check-lean-claim --standalone TruthMines/WilfKunzCertificates/Main.lean
```

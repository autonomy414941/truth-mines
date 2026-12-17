# Littlewood's 1930 real simultaneous Diophantine approximation conjecture

Status: parked

For all real numbers $\alpha, \beta \in \mathbb{R}$, does
$$\liminf_{q \to \infty} q \, \|q\alpha\| \, \|q\beta\| = 0$$
hold? A major concrete target is any explicit $\mathbb{Q}$-linearly independent pair of quadratic irrationals outside a single cubic field, such as $(\sqrt{2}, \sqrt{3})$ (`LittlewoodPair (Real.sqrt 2) (Real.sqrt 3)`).

## Existing Draft PR & Verified Progress

* **Open Draft PR.** [Draft PR #467](https://github.com/tomato414941/truth-mines/pull/467) (branch `littlewood-conjecture`, last updated 2026-12-15, 30 Lean files under `TruthMines/LittlewoodConjecture/`).
* **Lean (`0 sorry`, `0 native_decide`).** `HomogeneousReductions.lean` and companion modules formalize:
  - reduction of `LittlewoodStatement` to $\mathbb{Q}$-linearly independent pairs in $\mathbf{Bad}(\mathbb{R})^2$ (`littlewoodStatement_iff_hard_core`),
  - $\mathrm{Aff}_1(\mathbb{Q}) \times \mathrm{Aff}_1(\mathbb{Q})$ invariance (`littlewoodPair_rat_affine_iff`), reducing pairs in $\mathbb{Q}(\sqrt{a}) \times \mathbb{Q}(\sqrt{b})$ to $(\sqrt{a}, \sqrt{b})$,
  - the Einsiedler–Katok–Lindenstrauss $\mathrm{SL}_3(\mathbb{R})/\mathrm{SL}_3(\mathbb{Z})$ positive diagonal semigroup equivalence (`littlewoodStatement_iff_sl3_positive_cone`), and Pell-denominator sufficient conditions.

## Remaining Gaps & Review Risks

* **Core open gap (argument).** The formalized machinery so far consists primarily of known reductions (e.g., EKL 2006 Proposition 11.1 already gives the $\mathrm{SL}_3$ dynamical equivalence for all real pairs). No unconditional breakthrough toward general $(\alpha, \beta)$ or $(\sqrt{2}, \sqrt{3})$ has been established yet.
* **Early Draft Feedback risks (static review on `5efab0f6986b`).**
  1. In `HomogeneousReductions.lean`, the Pell-path hypothesis `hy_acc` assumes the accumulation needed to make $\|q_k\sqrt{3}\|$ arbitrarily small (and assumes $q_k \to \infty$, stronger than mere unboundedness); denominator growth and approximation bounds alone do not supply `hy_acc`.
  2. Minor exposition mismatch: column-vector lattice actions in `HomogeneousReductions.lean` are described as covectors in prose.

## Handoff

Parked after going inactive on 2026-12-15. Resume only with a genuinely new arithmetic, dynamical, or diophantine idea aimed at $(\sqrt{2}, \sqrt{3})$ or general $(\alpha, \beta)$ beyond the already-formalized reductions in Draft PR #467.

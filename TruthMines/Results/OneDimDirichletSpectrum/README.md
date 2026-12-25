# The One-Dimensional Dirichlet Spectrum and Origin of the Ray (`TruthMines.Results.OneDimDirichletSpectrum`)

Pure-kernel Lean 4 formalization establishing an explicit open spectral gap
`𝒟 ∩ (6008 / 1000, 6011 / 1000) = ∅` above `6` and improving the best-known lower bound on the
**origin of the ray** `μ := inf { R ∈ ℝ | [R, +∞) ⊆ 𝒟 }` in the classical one-dimensional
Dirichlet spectrum to

$$\mu \ge \frac{6011}{1000} = 6.011,$$

improving Maksim Lavrov's lower bound
`μ ≥ (381780528649 + 35642709 √21) / 64088662090 ≈ 5.959656...` (`arXiv:2610.03787v1`, October 2026).

## Mathematical Context

For an irrational real number `\alpha = [a_0; a_1, a_2, \dots]` (`a_n \ge 1` for `n \ge 1`), the
classical one-dimensional Dirichlet approximation constant (Szekeres 1937; Diviš–Novák 1973;
Ivanov 1982; Lavrov `arXiv:2610.03787v1`, §§1–2) is governed by the continued-fraction product

$$d_n(\alpha) := [a_n; a_{n-1}, \dots, a_1] \cdot [a_{n+1}; a_{n+2}, \dots], \qquad d(\alpha) := \limsup_{n \to \infty} d_n(\alpha) \in \overline{\mathbb{R}},$$

the finite one-dimensional **Dirichlet spectrum**

$$\mathcal{D} := \{ d(\alpha) \in \mathbb{R} \mid \alpha \in \mathbb{R} \setminus \mathbb{Q} \},$$

and the **origin of the ray**

$$\mu := \inf \{ R \in \mathbb{R} \mid [R, +\infty) \subseteq \mathcal{D} \}.$$

| Reference | Upper bound on `\mu` | Lower bound on `\mu` (via open gap in `\mathcal{D}`) |
| :--- | :--- | :--- |
| Diviš & Novák (1973) | `12 + 8\sqrt{2} \approx 23.3137` | — |
| Ivanov (1982) | `10 + 6\sqrt{2} \approx 18.4853` | — |
| Lavrov (`arXiv:2610.03787v1`, Oct 2026) | `\frac{448875 + 1611\sqrt{67773}}{46982} \approx 18.4809` | `\frac{381780528649 + 35642709\sqrt{21}}{64088662090} \approx 5.959656` |
| **This package** | (`[52, +\infty) \subseteq \mathcal{D}` proved internally as supporting `sInf` non-vacuity infrastructure) | **`6011 / 1000 = 6.011`** via `\mathcal{D} \cap (6.008, 6.011) = \emptyset` |

## Main Machine-Checked Results

1. **Continued-Fraction Formalization and Mathlib `GenContFract.of` Bridge** (`Statement.lean`, `Definitions.lean`):
   * `Statement.lean` defines Gauss-map iterates `gaussIter α n`, partial quotients `cfDigit α n`,
     backward finite continued fractions `cfBack α n = [a_n; a_{n-1}, ..., a_1]`, Dirichlet terms
     `dirichletTerm α n`, `EReal`-valued `dirichletValue α`, `dirichletSpectrum`, and
     `dirichletRayOrigin`; `Definitions.lean` proves `gcf_partDens_get?_eq_cfDigit` linking
     `cfDigit α (n + 1)` directly to `(GenContFract.of α).partDens.get? n`.

2. **Admissible-Alphabet Reduction and Explicit Open Spectral Gap `(6.008, 6.011)`**
   (`ContinuedFractionBounds.lean`, `GapCertificate.lean`):
   * Proves that any irrational `α` with `d(α) < 6049 / 1000` eventually has partial quotients in
     `{1, 2, 3, 4}` (`eventually_cfDigit_le_four`) with every sufficiently far adjacent pair
     satisfying `AdmissiblePair` (`1` paired with `{1, 2, 3, 4}`, `2` paired with `{1, 2}`, and
     `3, 4` paired only with `1`, `eventually_admissiblePair`), and bounds infinite admissible
     tails within the self-consistent `10⁻⁶`-scale rational outer envelopes `[mRat d, MRat d]`
     derived from the extremal periodic admissible continued fractions (`[1; 4, 1, 4, ...] = (1 + √2) / 2`
     and `[1; 1, 4, 1, 4, ...] = 2√2 - 1`):
     - `mRat 1 = 1207106 / 1000000`, `MRat 1 = 1828429 / 1000000`,
     - `mRat 2 = 2353553 / 1000000`, `MRat 2 = 2828429 / 1000000`,
     - `mRat 3 = 3546917 / 1000000`, `MRat 3 = 3828429 / 1000000`,
     - `mRat 4 = 4546917 / 1000000`, `MRat 4 = 4828429 / 1000000`.
   * Certifies by pure kernel reduction (`noSurvivors_6008_6011 : checkNoSurvivors 6008 1000 6011 1000 9 = true`,
     `by decide`, zero `native_decide`) that outward admissible expansion of centered
     length-`2(k + 1)` partial-quotient windows leaves zero surviving candidate words after `9`
     expansion steps for `(6008 / 1000, 6011 / 1000)` (empirically, the search trajectory peaks at
     `79` surviving words at step `3` before reaching `0` by step `9`), yielding
     ```lean
     theorem dirichletSpectrum_inter_Ioo_empty :
         dirichletSpectrum ∩ Set.Ioo (6008 / 1000 : ℝ) (6011 / 1000 : ℝ) = ∅
     ```

3. **Improved Lower Bound `μ ≥ 6011 / 1000` (with Supporting `sInf` Non-Vacuity Infrastructure)**
   (`RayExistence.lean`, `RayRealization.lean`):
   * Combines `le_csInf dirichletRaySet_nonempty` with `dirichletSpectrum_inter_Ioo_empty` to
     establish the main lower bound:
     ```lean
     theorem dirichletRayOrigin_ge_6011 :
         (6011 / 1000 : ℝ) ≤ dirichletRayOrigin
     ```
   * *Supporting infrastructure (`Ici_52_subset_dirichletSpectrum`, `dirichletRaySet_nonempty`)*:
     sharper upper bounds on `μ` near `18.48` are already established in the literature (Ivanov
     1982; Lavrov `arXiv:2610.03787v1`, October 2026). To avoid both the `sInf ∅ = 0` vacuity trap
     on `ℝ` and any unproved ray-existence hypothesis, `RayExistence.lean` and
     `RayRealization.lean` construct an irrational `α ∈ (0, 1)` realizing any prescribed
     partial-quotient sequence (`exists_irrational_with_cfDigit`) and prove `[52, +∞) ⊆ 𝒟` via a
     monotone-gap multiplicative Hall bridge (`MultBridgeTree.hallStep_preserves`, `knTree N hN`
     for `N ≥ 7`, `exists_KN_mul_KN'`) and centered block concatenation solely to discharge
     `{ R : ℝ | [R, +∞) ⊆ 𝒟 }.Nonempty`.

## Module Layout

* `Statement.lean` — `gaussIter`, `cfDigit`, `evalFinCF`, `cfBack`, `dirichletTerm`,
  `dirichletValue`, `dirichletSpectrum`, `dirichletRayOrigin`, and public
  `Claim.oneDimDirichletSpectrumGapAndRayOrigin6011_proved`.
* `Definitions.lean` — Gauss-map helper lemmas and Mathlib `GenContFract.of` partial-quotient
  bridge (`gcf_partDens_get?_eq_cfDigit`).
* `ContinuedFractionBounds.lean` — asymptotic digit cap `≤ 4`, `AdmissiblePair` reduction below
  `6049 / 1000`, Fibonacci denominator growth, and rational outer envelopes `[mRat, MRat]`.
* `GapCertificate.lean` — pure-kernel rational interval certificate `checkNoSurvivors` (`by decide`)
  and soundness proof `dirichletSpectrum_inter_Ioo_empty`.
* `RayExistence.lean` — supporting continued-fraction sequence realization
  `exists_irrational_with_cfDigit`, monotone-gap `MultBridgeTree`, `CFMat` Möbius difference
  formulas, and `knTree N hN` (`N ≥ 7`).
* `RayRealization.lean` — supporting Hall orbit product extraction `exists_KN_mul_KN'`,
  `Ici_52_subset_dirichletSpectrum`, `dirichletRaySet_nonempty`, and the main lower bound
  `dirichletRayOrigin_ge_6011`.
* `Solution.lean` — kernel-checked proof of `Claim.oneDimDirichletSpectrumGapAndRayOrigin6011_proved`.

## Verification

```bash
lake build TruthMines.Results.OneDimDirichletSpectrum.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/OneDimDirichletSpectrum/*.lean
```

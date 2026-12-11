# Relative, Number-Field, and Rational `abc` Reductions, Unconditional `CMFieldProperties`, and Serre Uniformity Collapse

This package (`TruthMines.RelativeAbcTorsionAndSerre`) formalizes the verbatim definitions and
target `Statement` propositions of five of Levent Alpöge's forty-one public Lean 4 statement files
(released December 7, 2026)—`AbcInequalityRationals.lean`, `AbcInequalityFields.lean`,
`AbcInequalityRelative.lean`, `TorsionConjecture.lean`, and `SerreUniformityQuestion.lean`—and
proves pure-kernel non-weakening reductions, structural equivalences, an unconditional
CM-invariance settlement, and an `ε = 0` sharpness barrier (zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Formalized Results

1. **Relative-to-Fields-to-Rationals `abc` Reduction Chain and `ε = 0` Sharpness Barrier**
   (`AbcRelativeFieldsAndRationalsChain.lean`):
   - **Degree-Zero Vacuity and 3-to-2 Collapse of `AbcInequalityFields.Statement`**:
     `sharpInequalityAt_zero` and `relativeAt_zero` prove unconditionally that
     `SharpInequalityAt 0 ε C` and `RelativeAt 0 n C E` hold vacuously because every number field
     has positive degree over `ℚ` (and every extension `F / k` of number fields has positive
     relative degree). Combining this with the symbolic exponent dominance
     `sharpInequalityFixedDegree_implies_allDegrees` yields the exact non-weakening equivalence
     `abcInequalityFieldsStatement_iff_two_clauses`:
     $$\mathrm{AbcInequalityFields.Statement} \iff
       \mathrm{SharpInequalityFixedDegree} \land \mathrm{InequalityFixedDegree}.$$
   - **Cross-File Deduction `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`**:
     - `abcRelativeFixedDegree_implies_sharpInequalityFixedDegree`: specializing
       `RelativeAt r n C E` to base field $k = \mathbb{Q}$ ($\mathrm{discr}\,\mathbb{Q} = 1$,
       $[\mathbb{Q} : \mathbb{Q}] = 1$) yields `SharpInequalityFixedDegree` with identical
       double-exponential constant $2^{2^{(d+3)!^{160}(n+2)^2}}$.
     - `slopeOneExplicit_implies_inequalityFixedDegree`: combining
       $|(\mathrm{discr}\,F : \mathbb{R})| \ge 1$ (`one_le_abs_discr`, from
       `NumberField.discr_ne_zero`) with the symbolic tower inequality
       $2^{2^{13}(t+2)} \le 2^{2^{2^{16}(t+2)}}$ yields `InequalityFixedDegree` from
       `SlopeOneExplicit`, completing `abcInequalityRelativeStatement_implies_fieldsStatement`.
   - **Exact Rational Height–Radical Bridge and Unconditional `ε = 0` Refutation**:
     - For positive coprime naturals $a + b = c$, `log_le_absoluteLogHeight_rat_div` proves
       $\log c \le \mathrm{absoluteLogHeight}(a/c)$ via `NumberField.natDenominator_le_mulHeight₁`,
       and `logarithmicRadical_rat_div_eq_log_naturalRadical` proves the exact identity
       $$\mathrm{logarithmicRadical}\!\left(\frac{a}{c}\right) =
         \log\,\mathrm{naturalRadical}(abc)$$
       over `HeightOneSpectrum (𝓞 ℚ)`.
     - `sharpInequalityAt_one_implies_naturalInequalityAt` deduces
       `SharpInequalityAt 1 ε C → NaturalInequalityAt ε (Real.exp C)` for every $\varepsilon, C \in \mathbb{R}$.
     - `two_pow_add_three_dvd_three_pow_two_pow_sub_one`, `not_naturalInequalityAt_zero`, and
       `not_sharpInequalityAt_one_zero` prove $2^{k+3} \mid 3^{2^{k+1}} - 1$ for all $k \in \mathbb{N}$
       and unconditionally refute both `NaturalInequalityAt 0 K` (for all $K \in \mathbb{R}$) and
       `SharpInequalityAt 1 0 C` (for all $C \in \mathbb{R}$).

2. **Unconditional Settlement of `CMFieldProperties` in `TorsionConjecture` and 4-to-3 Collapse of
   `SerreUniformityQuestion`** (`TorsionCMFieldAndSerreUniformity.lean`, `Questions.lean`):
   - **Subfield Structure of `IsCM` and Unconditional Proof of `CMFieldProperties`**:
     - `cmSubfield` establishes that $\{x \in \overline{\mathbb{Q}} \mid \mathrm{IsCM}(x)\}$ is a
       subfield of $\overline{\mathbb{Q}} = \mathrm{AlgebraicClosure}\;\mathbb{Q}$.
     - `isCM_of_isOfFinOrder` proves that every finite-order element $\zeta \in \overline{\mathbb{Q}}$
       satisfies `IsCM ζ` via witness $y = \zeta^{-1}$ ($\|e(\zeta)\| = 1$ under every complex
       embedding $e : \overline{\mathbb{Q}} \to \mathbb{C}$).
     - `isCM_of_totallyReal_or_cmField` proves that for every number field
       $F \subseteq \overline{\mathbb{Q}}$ satisfying `IsTotallyReal F ∨ IsCMField F`, every
       $x \in F$ satisfies `IsCM x` (via `IsTotallyReal.le_maximalRealSubfield` when totally real,
       and via `IsCMField.complexConj F` when CM).
     - Together these prove `cmFieldProperties_holds : TorsionConjecture.TorsionPoints.CMFieldProperties`
       unconditionally and yield the exact equivalence
       $$\mathrm{TorsionConjecture.Statement} \iff \mathrm{TorsionConjecture.Torsion}.$$
   - **Pointwise Galois-Image Equivalence and 4-to-3 Collapse of `SerreUniformityQuestion.Statement`**:
     - `isElliptic_iff_discriminant_ne_zero`, `full_implies_containsSpecialLinear`, and
       `containsSpecialLinear_and_full_iff_strongClause` prove that the existential Galois-image
       conclusion of `StrongUniformity` is logically equivalent (`↔`) to
       `ContainsSpecialLinear W p ∧ (¬ (p : ℤ) ∣ discr F → Full W p)`.
     - `largeImage_threshold_le_strongUniformity_threshold` proves symbolically that
       $2^{2^{2^{20}}} d^4 \le 2^{2^{2^{360 d^2 + 13}}}$ for all $d \ge 1$, giving
       `largeImageAbove_implies_strongUniformity` (`LargeImageAbove (2 ^ 2 ^ 2 ^ 20) → StrongUniformity`)
       and the exact 4-to-3 equivalence `serreUniformityStatement_iff_three_clauses`:
       $$\mathrm{SerreUniformityQuestion.Statement} \iff
         \mathrm{LargeImageAbove}(2^{2^{2^{20}}}) \land \mathrm{SerreUniformity} \land
         \mathrm{SerreUniformityRatAbove}(2^{2^{161}}).$$
     - Over $F = \mathbb{Q}$, `largeImageAbove_implies_serreUniformityRatAbove` proves
       `∀ c, LargeImageAbove c → SerreUniformityRatAbove c`, and
       `serreUniformity_implies_serreUniformityRatAbove` proves
       `SerreUniformity → SerreUniformityRatAbove (2 ^ 2 ^ 505008 * 2 ^ 120)`.

## Primary Sources and Attribution

- **Levent Alpöge**, *Forty-One Lean 4 Statements* (released December 7, 2026):
  - Dataset of Lean 4 statement files: https://huggingface.co/datasets/nielsr/alpoge-lean-statements
    (`AbcInequalityRationals.lean`, `AbcInequalityFields.lean`, `AbcInequalityRelative.lean`,
    `TorsionConjecture.lean`, `SerreUniformityQuestion.lean`).
  - Compiled statement compendium:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
  - Structural analysis note:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
- **Noam D. Elkies**, *ABC implies Mordell*, *Internat. Math. Res. Notices* **1991** (1991), no. 7,
  99–109: relative and number-field formulations of the Masser–Oesterlé `abc` conjecture.
- **Jean-Pierre Serre**, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  *Invent. Math.* **15** (1972), 259–331: open-image theorem and uniformity problem for mod-$p$
  Galois representations of non-CM elliptic curves.
- **Loïc Merel**, *Bornes pour la torsion des courbes elliptiques sur les corps de nombres*,
  *Invent. Math.* **124** (1996), 437–449: uniform torsion bound for elliptic curves over number
  fields.

# Effective Faltings Cosets, Vojta Conjecture Clause Collapse, and Bombieri–Lang / Uniformity Reductions

This package (`TruthMines.FaltingsCosetsAndBombieriLang`) formalizes the verbatim definitions and
target `Statement` propositions of five of Levent Alpöge's forty-one public Lean 4 statement files
(released December 7, 2026)—`EffectiveFaltingsCosets.lean`, `VojtaConjecture.lean`,
`BombieriLangHypersurface.lean`, `BombieriLangConjecture.lean`, and `UniformBombieriLang.lean`—and
proves pure-kernel non-weakening clause collapses, cross-file deductions, zero-dimensional
birational classifications, and singleton domination barriers (zero `sorry`, zero `native_decide`,
narrow Mathlib imports, standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Formalized Results

1. **Exact 3-to-2 Collapse of `EffectiveFaltingsCosets.Statement` and Exact 2-to-1 Collapse of
   `VojtaConjecture.Statement`** (`EffectiveFaltingsCosetsAndVojtaCollapse.lean`):
   - **Projective Chart Laws and Vojta–Faltings Monotonicity**:
     - `coordinates_ne_zero` and `coordinates_smul_unit`: every coordinate tuple `y` satisfying
       `c.Coordinates P y` is nonzero and invariant under projective scaling by any unit in
       $\overline{\mathbb{Q}}$.
     - `bounded_mono`, `exceptional_mono`, `algOfSize_mono`, `sizedSubgroup_mono`,
       `coeffHeight_nonneg`, `boundaryCount_nonneg`, `one_le_one_add_log_abs_discr`,
       `offCosetsWith_mono`, and `cosetListWith_mono`: prove monotonicity of all size and height
       predicates across `EffectiveFaltingsCosets.lean`.
   - **Top-Level Collapse of `EffectiveFaltingsCosets.Statement`**:
     - `offCutCosetsWith_implies_offCosetsWith` and `cutOutInWeight_implies_ackermannOffCosets`
       prove `OffCutCosetsWith a B e → OffCosetsWith a B` (and in particular
       `CutOutInWeight → AckermannBounds.1`).
     - `explicitWith_implies_ackermannBounds` proves for **every** base schedule $V : \mathbb{N} \to \mathbb{N}$
       that `ExplicitWith V → AckermannBounds`, yielding the exact non-weakening 3-to-2 equivalence
       `effectiveFaltingsCosetsStatement_iff_two_clauses`:
       $$\mathrm{EffectiveFaltingsCosets.Statement} \iff
         \mathrm{ExplicitWith}\;\mathrm{vojtaConst} \land \mathrm{CutOutInWeight}.$$
   - **Universal Explicit-to-Qualitative Deduction and 2-to-1 Collapse of `VojtaConjecture.Statement`**:
     - `vojtaData_exceptional_mono` and `supports_subset_exceptional` establish monotonicity and divisor-support
       containment for `Data.exceptional`.
     - `vojtaExplicitWith_implies_vojtaBothDegrees` proves for **arbitrary** schedules
       $G : \mathbb{N} \to \mathbb{N}$ and $T : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ that
       `VojtaExplicitWith G T → VojtaBothDegrees`, constructing proper Zariski-closed exceptional
       loci $Z \ne \top$ in both the fixed-relative-degree and all-degrees regimes.
     - Specializing to `(fiveExponentials, threeFold)` yields the exact non-weakening 2-to-1
       equivalence `vojtaConjectureStatement_iff_vojtaExplicit`:
       $$\mathrm{VojtaConjecture.Statement} \iff
         \mathrm{VojtaConjecture.Arithmetic.TowerBounds.vojtaExplicit}.$$

2. **Cross-File `BombieriLangHypersurface` → `BombieriLang` Deduction and `UniformBombieriLang`
   Zero-Dimensional & Singleton Structure** (`BombieriLangAndUniformityReductions.lean`,
   `Questions.lean`):
   - **Cross-File Deduction to Qualitative `BombieriLang`**:
     - `bigDivisorial_implies_isGeneralType_of_hasTrdeg` proves
       `HasTrdeg k K n → BigDivisorial k m t f → IsGeneralType k K n`.
     - `oneHypersurface_and_sizedDataExist_imply_bombieriLang` and
       `oneHypersurfaceOver_and_sizedDataExist_imply_bombieriLang` prove for every
       $G : \mathbb{N} \to \mathbb{N}$ that either `OneHypersurface G ∧ SizedDataExist` or
       `OneHypersurfaceOver G ∧ SizedDataExist` unconditionally implies
       `BombieriLangConjecture.Arithmetic.VojtaInequality.SchemeSetting.BombieriLang` across all
       positive-dimensional projective varieties of general type and all number-field extensions
       $F / k$; in particular `bombieriLangHypersurfaceStatement_implies_bombieriLang` proves
       $$\mathrm{BombieriLangHypersurface.Statement} \implies \mathrm{BombieriLang}.$$
   - **Zero-Dimensional `GeneralType`, Universal Singleton `Dominates` Barrier, and Finite-Point
     `Lang` Reduction in `UniformBombieriLang`**:
     - `regular_zero_dim`, `generalType_of_fg_algebraic`, and `generalType_self` prove that every
       finitely generated algebraic field extension $K / k$ (in particular $K = k$) satisfies
       `UniformBombieriLang.BirationalTypes.GeneralType k K` via dimension $n = 0$.
     - `not_dominates_empty` and `not_dominates_singleton` prove over **every** field $k$ that
       neither $\emptyset$ nor any singleton $\{x_0\} \subseteq k^N$ satisfies
       `Dominates δ`, showing how the nontriviality guard $W \ne \bot$ prevents 0-dimensional
       `GeneralType` points from dominating themselves.
     - `irred_singleton_of_mem`, `cutOutInWeight_singleton`,
       `lang_decomposition_of_points_encard_le`, and `count_implies_lang_on_generalType_varieties`
       prove that whenever $1 \le B$ and $\#\mathrm{points}(K, X) \le B$, decomposing
       $\mathrm{points}(K, X)$ into singletons unconditionally satisfies all clauses of `Lang` at
       $(B, K, X)$ (so `Count` implies `Lang` on every variety whose generic specializations have
       `GeneralType`).

## Primary Sources and Attribution

- **Levent Alpöge**, *Forty-One Lean 4 Statements* (released December 7, 2026):
  - Dataset of Lean 4 statement files: https://huggingface.co/datasets/nielsr/alpoge-lean-statements
    (`EffectiveFaltingsCosets.lean`, `VojtaConjecture.lean`, `BombieriLangHypersurface.lean`,
    `BombieriLangConjecture.lean`, `UniformBombieriLang.lean`).
  - Compiled statement compendium:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
  - Structural analysis note:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
- **Gerd Faltings**, *Diophantine approximation on abelian varieties*, *Ann. of Math.* (2) **133**
  (1991), no. 3, 549–576: subvarieties of abelian varieties and translates of abelian subvarieties.
- **Paul Vojta**, *Diophantine Approximations and Value Distribution Theory*, Lecture Notes in
  Mathematics **1239**, Springer-Verlag, Berlin (1987): general height conjecture for normal
  crossings divisors on smooth proper varieties.
- **Serge Lang**, *Hyperbolic and Diophantine analysis*, *Bull. Amer. Math. Soc. (N.S.)* **14**
  (1986), no. 2, 159–205: Bombieri–Lang conjectures on rational points of varieties of general type.
- **Lucia Caporaso, Joe Harris, and Barry Mazur**, *Uniformity of rational points*, *J. Amer. Math.
  Soc.* **10** (1997), no. 1, 1–45: uniform bounds on rational points under Bombieri–Lang.

# Uniform and Effective Mordell Cross-File Reductions, Effective Faltings Schedule Collapse, and Shafarevich Genus Barriers

This package (`TruthMines.MordellFaltingsShafarevichReductions`) formalizes the verbatim definitions
and target `Statement` propositions of seven of Levent Alpöge's forty-one public Lean 4 statement
files (released December 7, 2026)—`UniformMordellCount.lean`, `UniformMordellCountSharp.lean`,
`EffectiveMordell.lean`, `MordellPlaneCurves.lean`, `EffectiveMordellSharp.lean`,
`EffectiveFaltings.lean`, and `EffectiveShafarevich.lean`—and proves pure-kernel non-weakening
cross-file deductions, equivalences, computable schedule eliminations, Riemann–Hurwitz
superelliptic threshold laws, Euler projective smoothness reductions, higher-genus Siegel
eliminations, minimal bad-reduction locus properties, and 4-canonical genus barriers (zero
`sorry`, zero `native_decide`, narrow Mathlib imports, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

## Main Formalized Results

1. **Cross-File Uniform and Effective Mordell Deductions, Equivalences, and `EffectiveMordellSharp`
   Reductions** (`UniformAndEffectiveMordellReductions.lean`):
   - **Iterated `jump` Domination, `UniformMordellCountSharp → UniformMordellCount`, and
     Large-Degree Isolation of `Model`**:
     - `id_lt_jump_of_id_lt`, `lt_iterate_jump_of_pos`, and `ack_eleven_lt_degreeBound`: prove
       $\mathrm{ack}\;11\;(b + 5) < \mathrm{ack}\;(4 b + 21)\;(b + 5) < \mathrm{degreeBound}(b)$
       for all $b \in \mathbb{N}$.
     - `uniformMordellCountSharp_count_implies_uniformMordellCount` and
       `uniformMordellCountSharp_implies_uniformMordellCount`: prove unconditionally that
       `UniformMordellCountSharp.Count` (and hence `UniformMordellCountSharp.Statement`) implies
       `UniformMordellCount.Statement`.
     - `count_blocks_strongBound_threshold_of_finrank_le` and
       `count_blocks_strongBound_of_finrank_le_seven`: prove under `UniformMordellCountSharp.Count`
       that whenever $g \ge 2$ and $g + [F : \mathbb{Q}] + 5 \le \mathrm{ack}\;18\;(g + 4)$ (in
       particular whenever $[F : \mathbb{Q}] \le 7$, including $F = \mathbb{Q}$),
       $\#C(F) < \mathrm{strongBound}(g)$, isolating `UniformMordellCountSharp.Model` as a strictly
       large-degree plane-model rigidity statement.
   - **Riemann–Roch `Genus` Uniqueness Dichotomy and Exact Cross-File Equivalence
     `EffectiveMordell.Plane ↔ MordellPlaneCurves.Statement`**:
     - `isEmpty_place_algebraicNumbers`, `genus_all_of_isEmpty_place`, and
       `genus_unique_of_nonempty_place`: prove `IsEmpty (Place AlgebraicNumbers)` and show that
       `Genus Ω g` holds vacuously for all $g$ when `Place Ω` is empty, whereas any nonempty
       `Place Ω` makes `Genus Ω g` unique via `Finsupp.single v₀ (max N₁ N₂)`.
     - `hasLargeHeight_pos_totalDegree`, `effectiveMordell_plane_iff_mordellPlaneCurves`,
       `effectiveMordell_statement_iff_mordellPlaneCurves_and_planeGenus`,
       `effectiveMordell_statement_iff_jointStatement_and_planeGenus`, and
       `effectiveMordell_implies_jointStatement`: establish the exact cross-file equivalence
       $\mathrm{EffectiveMordell.Arithmetic.CurveHeights.Plane} \iff
       \mathrm{MordellPlaneCurves.Statement}$ and its two-clause equivalents for
       `EffectiveMordell.Statement`.
   - **Riemann–Hurwitz `SuperellipticCondition` Threshold Law, Euler Homogeneous Smoothness, Fermat
     Realization, and Higher-Genus `Siegel` Elimination in `EffectiveMordellSharp`**:
     - `superellipticCondition_iff_riemannHurwitz_genus_ge_two`,
       `superellipticCondition_two_iff` (`5 ≤ m`), `superellipticCondition_three_iff`
       (`5 ≤ m ∧ m % 3 ≠ 1`), and `superellipticCondition_of_four_le` (`m ∈ {N - 1, N}` for all
       `4 ≤ N`): prove that `3 ≤ a * (N - 1)` for $N \ge 2$ is equivalent to the cyclic-cover
       Riemann–Hurwitz double-genus threshold $4 \le N(a(N - 1) - 2) + 2$ ($g \ge 2$).
     - `euler_homogeneous_mvPolynomial`, `not_smooth_zero`, `smooth_iff_on_zero_locus_of_pos`, and
       `fermatPlaneForm_smooth`: prove Euler's homogeneous polynomial identity
       $\sum_i X_i \partial_i G = N \cdot G$, show `Smooth 0 G` is impossible, prove equivalence of
       Alpöge's global gradient predicate `Smooth N G` with zero-locus projective smoothness in
       characteristic zero for $N \ge 1$, and verify `Smooth N (X_0^N + X_1^N + X_2^N)` for all
       $N \ge 1$.
     - `siegel_hyperbolic_trichotomy`, `type_implies_hasLargeHeight_of_two_le_genus`,
       `mordell_implies_siegel_of_two_le_genus`, and `allDegrees_iff_mordell_and_lowGenusSiegel`:
       prove that `AllDegrees.Mordell` unconditionally implies the entire $g \ge 2$ branch of
       `AllDegrees.Siegel`, reducing `EffectiveMordellSharp.AllDegrees` without weakening to
       `Mordell ∧ LowGenusSiegel` on `(g = 0 ∧ 3 ≤ n) ∨ (g = 1 ∧ 1 ≤ n)`.

2. **Computable Schedule Elimination in `EffectiveFaltings` and Minimal Bad-Reduction /
   4-Canonical Genus Barriers in `EffectiveShafarevich`**
   (`EffectiveFaltingsAndShafarevichReductions.lean`, `Questions.lean`):
   - **Schedule Elimination in `EffectiveFaltings`**:
     - `computable_ack_seventeen_shift`, `ef_coordinates_ne_zero`, `ef_coordinates_smul_unit`,
       `charts_fin_one_coordinates_iff_ne_zero`, and `ef_offCosetsWith_mono`: prove computability
       of `fun b => ack 17 (b + 5)`, single-chart coordinate collapse at $r = 0$, and monotonicity
       of `OffCosetsWith`, yielding `exists_statementWith_iff_ackOffCosets` and the exact top-level
       equivalence `effectiveFaltingsStatement_iff_ackOffCosets_and_additionLaws`:
       $$\mathrm{EffectiveFaltings.Statement} \iff
         \mathrm{OffCosetsWith}\;(\lambda b \mapsto \mathrm{ack}\;17\;(b + 5))\;
           (\lambda g\,d \mapsto \mathrm{ack}\;17\;(g + d + 5)) \land
         \mathrm{AdditionLawsExist}.$$
   - **Canonical Minimal Bad-Reduction Locus and 4-Canonical Genus Barrier in
     `EffectiveShafarevich`**:
     - `one_le_conductorSize`, `conductorSize_mono`, `isGoodOutside_inter`,
       `isGoodOutside_minimalBadLocus`, `isGoodOutside_iff_minimalBadLocus_subset`,
       `minimalBadLocus_unique`, and `smallModel_attains_minimalBadLocus_bound`: construct the
       unique minimum excluded prime finset `minimalBadLocus C S` for `C.IsGoodOutside` and prove
       that `SmallModel A` automatically attains the intrinsic minimal conductor bound
       `conductorSize F (minimalBadLocus C S) ≤ conductorSize F S`.
     - `hasPlaneModel_pos_degree_and_nonneg_height`, `not_hasPlaneModel_zero`, and
       `not_hasPlaneModel_fourCanonical_of_genus_le_one`: prove that `C.genus ≤ 1` forces
       `8 * C.genus - 8 = 0` in `ℕ`, unconditionally refuting
       `HasPlaneModel F C.field (8 * C.genus - 8) B` for every `B : ℝ` and proving algebraic
       necessity of `2 ≤ C.genus` in `EffectiveShafarevich.Statement`.

## Primary Sources and Attribution

- **Levent Alpöge**, *Forty-One Lean 4 Statements* (released December 7, 2026):
  - Dataset of Lean 4 statement files: https://huggingface.co/datasets/nielsr/alpoge-lean-statements
    (`UniformMordellCount.lean`, `UniformMordellCountSharp.lean`, `EffectiveMordell.lean`,
    `MordellPlaneCurves.lean`, `EffectiveMordellSharp.lean`, `EffectiveFaltings.lean`,
    `EffectiveShafarevich.lean`).
  - Compiled statement compendium:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
  - Structural analysis note:
    https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
- **Gerd Faltings**, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, *Invent. Math.*
  **73** (1983), no. 3, 349–366; *Diophantine approximation on abelian varieties*, *Ann. of Math.*
  (2) **133** (1991), no. 3, 549–576: Mordell, Shafarevich, and abelian-variety coset theorems.
- **Carl Ludwig Siegel**, *Über einige Anwendungen diophantischer Approximationen*, *Abh. Preuß.
  Akad. Wiss. Phys.-Math. Kl.* (1929), Nr. 1, 1–70: integral points on curves with $2g + n > 2$.

import TruthMines.Frontier
import TruthMines.MordellFaltingsShafarevichReductions.UniformAndEffectiveMordellReductions
import TruthMines.MordellFaltingsShafarevichReductions.EffectiveFaltingsAndShafarevichReductions

/-!
# Named Questions and Frontier for `UniformMordellCount`, `UniformMordellCountSharp`, `EffectiveMordell`, `MordellPlaneCurves`, `EffectiveMordellSharp`, `EffectiveFaltings`, and `EffectiveShafarevich`

This module registers the pure-kernel non-weakening cross-file deductions, equivalences,
computable schedule eliminations, Riemann–Hurwitz superelliptic genus laws, Euler projective
smoothness reductions, higher-genus Siegel eliminations, minimal bad-reduction locus properties,
and 4-canonical genus barriers across seven of Levent Alpöge's forty-one public Lean 4 statement
files (released December 7, 2026) — `UniformMordellCount.lean`, `UniformMordellCountSharp.lean`,
`EffectiveMordell.lean`, `MordellPlaneCurves.lean`, `EffectiveMordellSharp.lean`,
`EffectiveFaltings.lean`, and `EffectiveShafarevich.lean` — together with their reduced open
frontier remainders:

## Settled cross-file deductions, equivalences, and structural barriers

* `UniformMordellSharpToCountDeductionAndModelRegime`:
  `ack 11 (b + 5) < degreeBound b` for every `b : ℕ`, `UniformMordellCountSharp.Count`
  unconditionally implies `UniformMordellCount.Statement`, and under `Count`, every smooth curve
  `C / F` with `2 ≤ C.genus` and `C.genus + finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)` satisfies
  `ENat.card C.Point < strongBound C.genus`.
* `EffectiveMordellAndPlaneCurvesCrossFileEquivalence`:
  `EffectiveMordell.Arithmetic.CurveHeights.Plane ↔ MordellPlaneCurves.Statement`, yielding exact
  two-clause equivalences for `EffectiveMordell.Statement` with both `MordellPlaneCurves.Statement`
  and `EffectiveMordell.JointStatement`.
* `EffectiveMordellSharpSuperellipticEulerAndSiegelReduction`:
  `SuperellipticCondition N m` (`2 ≤ N`) holds iff its cyclic-cover Riemann–Hurwitz double-genus
  satisfies `4 ≤ N * (a * (N - 1) - 2) + 2`, every Fermat plane form `X_0^N + X_1^N + X_2^N`
  (`1 ≤ N`, `CharZero F`) satisfies `Smooth N`, and `EffectiveMordellSharp.AllDegrees` reduces
  without weakening to `Mordell ∧ LowGenusSiegel`.
* `EffectiveFaltingsScheduleCollapseAndShafarevichGenusBarrier`:
  `EffectiveFaltings.Statement` collapses without weakening to
  `OffCosetsWith (ack 17 (· + 5)) (ack 17 (· + · + 5)) ∧ AdditionLawsExist`, `minimalBadLocus C S`
  is the unique minimum excluded prime finset for `C.IsGoodOutside`, and the 4-canonical degree
  `8 * C.genus - 8` unconditionally refutes `HasPlaneModel` whenever `C.genus ≤ 1`.

## Open frontier questions

* `UniformMordellCountSharpFrontierQuestion`:
  `UniformMordellCountSharp.Statement` (which unconditionally implies `UniformMordellCount.Statement`).
* `EffectiveMordellSharpReducedFrontierQuestion`:
  `EffectiveMordellSharp.Special ∧ EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ LowGenusSiegel`
  (strictly equivalent to `EffectiveMordellSharp.Statement`).
* `EffectiveFaltingsReducedFrontierQuestion`:
  `EffectiveFaltings.AbelianSetting.OffCosetsWith (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5)) ∧ EffectiveFaltings.AbelianSetting.AdditionLawsExist`
  (strictly equivalent to `EffectiveFaltings.Statement`).
* `EffectiveShafarevichFrontierQuestion`:
  `EffectiveShafarevich.Statement`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.MordellFaltingsShafarevichReductions

/-! ## Settled cross-file deductions, equivalences, and structural barriers -/

/-- **Cross-File `UniformMordellCountSharp → UniformMordellCount` Deduction and Large-Degree
Isolation of `UniformMordellCountSharp.Model`**:
`ack 11 (b + 5) < degreeBound b` for every `b : ℕ`, `UniformMordellCountSharp.Count` implies
`UniformMordellCount.Statement`, and under `Count`, `ENat.card C.Point < strongBound C.genus`
whenever `C.genus + finrank ℚ F + 5 ≤ ack 18 (C.genus + 4)`. -/
@[open_question, search_keys "UniformMordellCount" "UniformMordellCountSharp" "uniform Mordell" "Alpoge 41 statements"]
def UniformMordellSharpToCountDeductionAndModelRegime : Prop :=
  (∀ b : ℕ, ack 11 (b + 5) < UniformMordellCount.Arithmetic.CurveBounds.degreeBound b) ∧
  (UniformMordellCountSharp.Count → UniformMordellCount.Statement) ∧
  (UniformMordellCountSharp.Count →
    ∀ (F : Type) [Field F] [NumberField F]
      (C : UniformMordellCountSharp.Arithmetic.SmoothCurve F),
      2 ≤ C.genus →
      C.genus + Module.finrank ℚ F + 5 ≤ ack 18 (C.genus + 4) →
      ENat.card C.Point < UniformMordellCountSharp.Arithmetic.CurveBounds.strongBound C.genus)

theorem uniformMordellSharpToCountDeductionAndModelRegime_proved :
    UniformMordellSharpToCountDeductionAndModelRegime :=
  ⟨ack_eleven_lt_degreeBound,
   uniformMordellCountSharp_count_implies_uniformMordellCount,
   fun hCount F _ _ C hg hDeg =>
     count_blocks_strongBound_threshold_of_finrank_le hCount F C hg hDeg⟩

/-- **Exact Cross-File Equivalences Linking `EffectiveMordell.lean` and `MordellPlaneCurves.lean`**:
`EffectiveMordell.Arithmetic.CurveHeights.Plane` is equivalent to `MordellPlaneCurves.Statement`,
and `EffectiveMordell.Statement` is equivalent both to
`MordellPlaneCurves.Statement ∧ PlaneGenus` and to `EffectiveMordell.JointStatement ∧ PlaneGenus`. -/
@[open_question, search_keys "EffectiveMordell" "MordellPlaneCurves" "effective Mordell conjecture" "Alpoge 41 statements"]
def EffectiveMordellAndPlaneCurvesCrossFileEquivalence : Prop :=
  (EffectiveMordell.Arithmetic.CurveHeights.Plane ↔ MordellPlaneCurves.Statement) ∧
  (EffectiveMordell.Statement ↔
    MordellPlaneCurves.Statement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus) ∧
  (EffectiveMordell.Statement ↔
    EffectiveMordell.JointStatement ∧ EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus)

theorem effectiveMordellAndPlaneCurvesCrossFileEquivalence_proved :
    EffectiveMordellAndPlaneCurvesCrossFileEquivalence :=
  ⟨effectiveMordell_plane_iff_mordellPlaneCurves,
   effectiveMordell_statement_iff_mordellPlaneCurves_and_planeGenus,
   effectiveMordell_statement_iff_jointStatement_and_planeGenus⟩

/-- **Riemann–Hurwitz `SuperellipticCondition` Law, Fermat `Smooth` Realization, and Higher-Genus
`Siegel` Elimination in `EffectiveMordellSharp`**:
`SuperellipticCondition N m` (`2 ≤ N`) is equivalent to Riemann–Hurwitz double-genus `4 ≤ 2g`,
the Fermat plane curve `X_0^N + X_1^N + X_2^N` (`1 ≤ N`, `CharZero F`) satisfies `Smooth N`, and
`EffectiveMordellSharp.AllDegrees` is equivalent to `Mordell ∧ LowGenusSiegel`. -/
@[open_question, search_keys "EffectiveMordellSharp" "superelliptic curves" "Siegel integral points" "Alpoge 41 statements"]
def EffectiveMordellSharpSuperellipticEulerAndSiegelReduction : Prop :=
  (∀ {N m : ℕ}, 2 ≤ N →
    (EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition N m ↔
      ∃ a : ℕ, (m = a * N ∨ m + 1 = a * N) ∧
        (4 : ℤ) ≤ (N : ℤ) * ((a : ℤ) * ((N : ℤ) - 1) - 2) + 2)) ∧
  (∀ (F : Type) [Field F] [CharZero F] {N : ℕ}, 1 ≤ N →
    EffectiveMordellSharp.Arithmetic.D.Smooth N
      ((MvPolynomial.X 0 : MvPolynomial (Fin 3) F) ^ N +
       (MvPolynomial.X 1 : MvPolynomial (Fin 3) F) ^ N +
       (MvPolynomial.X 2 : MvPolynomial (Fin 3) F) ^ N)) ∧
  (EffectiveMordellSharp.AllDegrees ↔
    EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell ∧ LowGenusSiegel)

theorem effectiveMordellSharpSuperellipticEulerAndSiegelReduction_proved :
    EffectiveMordellSharpSuperellipticEulerAndSiegelReduction :=
  ⟨fun hN => superellipticCondition_iff_riemannHurwitz_genus_ge_two hN,
   fun _ _ _ _ hN => fermatPlaneForm_smooth hN,
   allDegrees_iff_mordell_and_lowGenusSiegel⟩

/-- **Computable Schedule Elimination in `EffectiveFaltings` and Minimal Bad-Reduction /
4-Canonical Genus Barrier in `EffectiveShafarevich`**:
`EffectiveFaltings.Statement` collapses to concrete Ackermann `OffCosetsWith` plus
`AdditionLawsExist`, `minimalBadLocus C S` is the unique minimum excluded prime finset for
`C.IsGoodOutside`, and `C.genus ≤ 1` unconditionally refutes `HasPlaneModel` at degree
`8 * C.genus - 8`. -/
@[open_question, search_keys "EffectiveFaltings" "EffectiveShafarevich" "Shafarevich conjecture" "Alpoge 41 statements"]
def EffectiveFaltingsScheduleCollapseAndShafarevichGenusBarrier : Prop :=
  (EffectiveFaltings.Statement ↔
    EffectiveFaltings.AbelianSetting.OffCosetsWith
      (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5)) ∧
    EffectiveFaltings.AbelianSetting.AdditionLawsExist) ∧
  (∀ (F : Type) [Field F] [NumberField F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F)
    (S S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))),
    C.IsGoodOutside S → (C.IsGoodOutside S' ↔ minimalBadLocus C S ⊆ S')) ∧
  (∀ (F : Type) [Field F] [NumberField F] (C : EffectiveShafarevich.Arithmetic.SmoothCurve F)
    (B : ℝ),
    C.genus ≤ 1 →
      ¬ EffectiveShafarevich.Arithmetic.CurveReduction.HasPlaneModel
          F C.field (8 * C.genus - 8) B)

theorem effectiveFaltingsScheduleCollapseAndShafarevichGenusBarrier_proved :
    EffectiveFaltingsScheduleCollapseAndShafarevichGenusBarrier :=
  ⟨effectiveFaltingsStatement_iff_ackOffCosets_and_additionLaws,
   fun _ _ _ C _ S' hGood => isGoodOutside_iff_minimalBadLocus_subset C hGood S',
   fun _ _ _ C B hg => not_hasPlaneModel_fourCanonical_of_genus_le_one C hg B⟩

/-! ## Open frontier questions -/

/-- **Sharp Uniform Mordell Point-Count and Small-Model Frontier Question**:
Does `UniformMordellCountSharp.Statement` (`Count ∧ Model`) hold? By
`uniformMordellCountSharp_implies_uniformMordellCount`, an affirmative answer unconditionally
settles `UniformMordellCount.Statement`. -/
@[open_question, search_keys "UniformMordellCountSharp" "Faltings theorem" "uniform rational points" "Alpoge 41 statements"]
def UniformMordellCountSharpFrontierQuestion : Prop :=
  UniformMordellCountSharp.Statement

/-- **Reduced Sharp Effective Mordell & Low-Genus Siegel Frontier Question**:
Does `EffectiveMordellSharp.Special ∧ Mordell ∧ LowGenusSiegel` hold? By
`allDegrees_iff_mordell_and_lowGenusSiegel`, this reduced conjunction is strictly equivalent to
`EffectiveMordellSharp.Statement`. -/
@[open_question, search_keys "EffectiveMordellSharp" "effective Mordell" "Siegel theorem" "Alpoge 41 statements"]
def EffectiveMordellSharpReducedFrontierQuestion : Prop :=
  EffectiveMordellSharp.Special ∧
  EffectiveMordellSharp.Arithmetic.IntegralPoints.AllDegrees.Mordell ∧
  LowGenusSiegel

/-- **Schedule-Eliminated Effective Faltings Frontier Question**:
Do `EffectiveFaltings.AbelianSetting.OffCosetsWith (ack 17 (· + 5)) (ack 17 (· + · + 5))` and
`EffectiveFaltings.AbelianSetting.AdditionLawsExist` hold? By
`effectiveFaltingsStatement_iff_ackOffCosets_and_additionLaws`, this conjunction is strictly
equivalent to `EffectiveFaltings.Statement`. -/
@[open_question, search_keys "EffectiveFaltings" "abelian varieties" "Faltings theorem" "Alpoge 41 statements"]
def EffectiveFaltingsReducedFrontierQuestion : Prop :=
  EffectiveFaltings.AbelianSetting.OffCosetsWith
    (fun b => ack 17 (b + 5)) (fun g d => ack 17 (g + d + 5)) ∧
  EffectiveFaltings.AbelianSetting.AdditionLawsExist

/-- **Effective Shafarevich Curve Plane-Model Frontier Question**:
Does `EffectiveShafarevich.Statement` (`SmallModel (fun b => ack 28 (b + 5))`) hold? -/
@[open_question, search_keys "EffectiveShafarevich" "Shafarevich conjecture" "good reduction" "Alpoge 41 statements"]
def EffectiveShafarevichFrontierQuestion : Prop :=
  EffectiveShafarevich.Statement

end TruthMines.MordellFaltingsShafarevichReductions

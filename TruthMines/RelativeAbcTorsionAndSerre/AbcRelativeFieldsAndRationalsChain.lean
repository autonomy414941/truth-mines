import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Relative, Number-Field, and Rational ABC Reduction Chain and `ε = 0` Sharpness Barrier

This module formalizes the verbatim definitions and target `Statement`s of three of Levent
Alpöge's forty-one public Lean statement files (released December 7, 2026) —
`AbcInequalityRationals.lean`, `AbcInequalityFields.lean`, and `AbcInequalityRelative.lean` — and
proves unconditional non-weakening reductions, structural equivalences, and an `ε = 0` sharpness
refutation across the three formulations:

1. **Unconditional Degree-Zero Vacuity and Symbolic Tower Collapse of `AbcInequalityFields`**:
   - `sharpInequalityAt_zero` and `relativeAt_zero` prove that `SharpInequalityAt 0 ε C` and
     `RelativeAt 0 n C E` hold vacuously because `0 < finrank ℚ F` and `0 < finrank k F` for all
     number fields.
   - `sharpInequalityFixedDegree_implies_allDegrees` proves symbolically (without evaluating huge
     power towers) that `SharpInequalityFixedDegree → SharpInequalityAllDegrees`, yielding the
     exact non-weakening 3-to-2 equivalence
     `abcInequalityFieldsStatement_iff_two_clauses :
       AbcInequalityFields.Statement ↔ SharpInequalityFixedDegree ∧ InequalityFixedDegree`.

2. **Cross-File Deduction `AbcInequalityRelative.Statement → AbcInequalityFields.Statement`**:
   - `abcRelativeFixedDegree_implies_sharpInequalityFixedDegree` specializes `RelativeAt r n C E`
     to base field `k = ℚ` (`discr ℚ = 1`, `finrank ℚ ℚ = 1`) to deduce
     `SharpInequalityFixedDegree` with identical double-exponential constant.
   - `slopeOneExplicit_implies_inequalityFixedDegree` combines `|(discr F : ℝ)| ≥ 1`
     (`NumberField.discr_ne_zero`) with the symbolic tower bound
     `2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2))` to deduce `InequalityFixedDegree` from
     `SlopeOneExplicit`, yielding `abcInequalityRelativeStatement_implies_fieldsStatement`.

3. **Exact Rational Height–Radical Bridge and Unconditional `ε = 0` Sharpness Barrier**:
   - For coprime positive naturals `a + b = c`, `log_le_absoluteLogHeight_rat_div` proves
     `Real.log c ≤ absoluteLogHeight ((a : ℚ) / c)` via `NumberField.natDenominator_le_mulHeight₁`,
     and `logarithmicRadical_rat_div_eq_log_naturalRadical` proves the exact identity
     `logarithmicRadical ((a : ℚ) / c) = Real.log (naturalRadical (a * b * c))` across
     `HeightOneSpectrum (𝓞 ℚ)`.
   - `sharpInequalityAt_one_implies_naturalInequalityAt` deduces
     `SharpInequalityAt 1 ε C → NaturalInequalityAt ε (Real.exp C)` for all `ε C : ℝ`.
   - `not_naturalInequalityAt_zero` unconditionally refutes `NaturalInequalityAt 0 K` for every
     `K : ℝ` using the 2-adic lifting-the-exponent family `1 + (3 ^ (2 ^ (k + 1)) - 1) =
     3 ^ (2 ^ (k + 1))` (`2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1`), and
     `not_sharpInequalityAt_one_zero` transfers this refutation directly to
     `∀ C : ℝ, ¬ SharpInequalityAt 1 0 C`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace TruthMines.RelativeAbcTorsionAndSerre

/-! ## 1. Verbatim Primary-Source Definitions: `AbcInequalityRationals.lean` -/

namespace AbcInequalityRationals

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

/-- Product of distinct prime divisors `∏ p ∈ m.primeFactors, p` (`AbcInequalityRationals.lean`). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Rational `abc` inequality at exponent `1 + ε` and multiplicative constant `K`
(`AbcInequalityRationals.lean`). -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

end AbcStatement

end

section

namespace AbcStatement

/-- Base-2 power tower `tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`
(`AbcInequalityRationals.lean`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

/-- Explicit rational `abc` inequality across all `ε = 1 / (n + 1)`
(`AbcInequalityRationals.lean`). -/
def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

end AbcStatement

end

/-- Full target proposition `AbcInequalityRationals.Statement`. -/
def Statement : Prop :=
  AbcStatement.AbcInequality

end AbcInequalityRationals

/-! ## 2. Verbatim Primary-Source Definitions: `AbcInequalityFields.lean` -/

namespace AbcInequalityFields

section

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

/-- Absolute logarithmic Weil height `logHeight₁ x / [F : ℚ]` (`AbcInequalityFields.lean`). -/
noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

/-- Logarithmic radical over finite places of `F` where `v(x) ≠ 1` or `v(x - 1) ≠ 1`
(`AbcInequalityFields.lean`). -/
noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

end

section

namespace AbcStatement

/-- Base-2 power tower (`AbcInequalityFields.lean`). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

end

section

namespace AbcStatement

open NumberField Real Module

/-- Number-field sharp `abc` inequality at degree `d`, slope `1 + ε`, and additive constant `C`
(`AbcInequalityFields.lean`). -/
def SharpInequalityAt (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

end AbcStatement

end

section

namespace AbcStatement

/-- Triple-exponential all-degrees clause (`AbcInequalityFields.lean`). -/
def SharpInequalityAllDegrees : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1))
    (2 ^ 2 ^ 2 ^ ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) : ℕ)

end AbcStatement

end

namespace Arithmetic.FixedDegree

open AbcStatement NumberField

/-- Double-exponential fixed-degree clause (`AbcInequalityFields.lean`). -/
def SharpInequalityFixedDegree : Prop := ∀ d n : ℕ,
  SharpInequalityAt d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

end Arithmetic.FixedDegree

namespace Arithmetic.AllDegreesForm.BoundedDegree

open NumberField Module AbcStatement

/-- Uniform-in-degree slope-`1 + 1/(t+1)` number-field `abc` clause (`AbcInequalityFields.lean`). -/
def InequalityFixedDegree : Prop :=
  ∀ (t : ℕ) (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    absoluteLogHeight x ≤ (1 + 1 / ((t : ℝ) + 1)) * logarithmicRadical x +
      (tower 2 (2 ^ 16 * (t + 2)) : ℕ) *
        (Real.log |(discr F : ℝ)| / finrank ℚ F +
          (1 + Real.log (finrank ℚ F)) ^ 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.AllDegreesForm.BoundedDegree

/-- Full 3-clause target proposition `AbcInequalityFields.Statement`. -/
def Statement : Prop :=
  AbcStatement.SharpInequalityAllDegrees ∧
  Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
  Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree

end AbcInequalityFields

/-! ## 3. Verbatim Primary-Source Definitions: `AbcInequalityRelative.lean` -/

noncomputable section

namespace AbcInequalityRelative

namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module

variable {F : Type} [Field F] [NumberField F]

/-- Absolute logarithmic Weil height (`AbcInequalityRelative.lean`). -/
noncomputable def absoluteLogHeight (x : F) : ℝ := logHeight₁ x / finrank ℚ F

/-- Logarithmic radical (`AbcInequalityRelative.lean`). -/
noncomputable def logarithmicRadical (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end AbcStatement

namespace Arithmetic.RelativeForm

open NumberField Module AbcStatement

/-- Relative `abc` inequality for number-field extensions `F / k` of relative degree `r`
(`AbcInequalityRelative.lean`). -/
def RelativeAt (r n C E : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F],
    finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
      absoluteLogHeight x ≤
        (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          C * (Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ E)

end Arithmetic.RelativeForm

namespace Arithmetic.FixedDegree

open AbcStatement NumberField

/-- Explicit relative fixed-degree `abc` inequality (`AbcInequalityRelative.lean`). -/
def AbcRelativeFixedDegree : Prop := ∀ r n : ℕ,
  RelativeForm.RelativeAt r n
    (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

end Arithmetic.FixedDegree

namespace Arithmetic.ConstantSlope

open NumberField Module

/-- Uniform number-field `abc` template with slopes `(A, B)` and degree term `C (1 + log d)^E`
(`AbcInequalityRelative.lean`). -/
def AllFieldsAt (A B : ℝ) (C E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
    AbcStatement.absoluteLogHeight x ≤
      A * AbcStatement.logarithmicRadical x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) +
        C * (1 + Real.log (finrank ℚ F)) ^ E

/-- Uniform slope-`2 + 1/(t+1)` family (`AbcInequalityRelative.lean`). -/
def SlopeTwoWith (C : ℕ → ℕ) (E : ℕ) : Prop :=
  ∀ t : ℕ, AllFieldsAt (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

/-- Uniform slope-`1 + 1/(t+1)` family (`AbcInequalityRelative.lean`). -/
def SlopeOneWith (B C E : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, AllFieldsAt (1 + 1 / (t + 1)) (B t) (C t) (E t)

/-- Explicit slope-`2 + 1/(t+1)` clause (`AbcInequalityRelative.lean`). -/
def SlopeTwoExplicit : Prop :=
  SlopeTwoWith (fun t => 2 ^ (4096 * (t + 1)) ^ 864) (2 ^ 60)

/-- Explicit slope-`1 + 1/(t+1)` clause (`AbcInequalityRelative.lean`). -/
def SlopeOneExplicit : Prop :=
  SlopeOneWith (fun t => 2 ^ (2 ^ 13 * (t + 2)))
    (fun t => 2 ^ 2 ^ (2 ^ 16 * (t + 2)))
    (fun t => 2 ^ (2 ^ 13 * (t + 2)))

end Arithmetic.ConstantSlope

/-- First top-level clause of `AbcInequalityRelative.lean`. -/
def RelativeForm : Prop :=
  Arithmetic.FixedDegree.AbcRelativeFixedDegree

/-- Second top-level clause of `AbcInequalityRelative.lean`. -/
def AllDegrees : Prop :=
  Arithmetic.ConstantSlope.SlopeTwoExplicit ∧ Arithmetic.ConstantSlope.SlopeOneExplicit

/-- Full target proposition `AbcInequalityRelative.Statement`. -/
def Statement : Prop :=
  RelativeForm ∧ AllDegrees

end AbcInequalityRelative

end

/-! ## 4. Degree-Zero Vacuity, Symbolic Tower Collapse, and Relative-to-Fields Deduction -/

/-- `SharpInequalityAt 0 ε C` holds unconditionally because every number field has positive degree
over `ℚ`. -/
theorem sharpInequalityAt_zero (ε C : ℝ) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt 0 ε C := by
  intro F _ _ hd
  exact absurd hd (Module.finrank_pos (R := ℚ) (M := F)).ne'

/-- `RelativeAt 0 n C E` holds unconditionally because every extension `F / k` of number fields
is finite-dimensional over `k` (`ℚ → k → F`) of positive relative degree. -/
theorem relativeAt_zero (n C E : ℕ) :
    AbcInequalityRelative.Arithmetic.RelativeForm.RelativeAt 0 n C E := by
  intro k F _ _ _ _ _ hr
  have : IsScalarTower ℚ k F :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _).symm
  have : Module.Finite k F := Module.Finite.right ℚ k F
  exact absurd hr (Module.finrank_pos (R := k) (M := F)).ne'

/-- Monotonicity of `SharpInequalityAt d ε C` in the additive constant `C`. -/
theorem sharpInequalityAt_mono_const {d : ℕ} {ε C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (h : AbcInequalityFields.AbcStatement.SharpInequalityAt d ε C₁) :
    AbcInequalityFields.AbcStatement.SharpInequalityAt d ε C₂ := by
  intro F _ _ hd x hx0 hx1
  exact (h F hd x hx0 hx1).trans (by linarith)

private lemma fixed_degree_tower_le_all_degrees_tower (d n : ℕ) :
    2 ^ 2 ^ ((d + 1 + 3).factorial ^ 160 * (n + 2) ^ 2) ≤
      2 ^ 2 ^ 2 ^ ((d + 1 + 3).factorial ^ (80 * (d + 1 + 1)) * (n + 2) ^ (d + 1 + 1)) := by
  have hfac : (d + 1 + 3).factorial ^ 160 ≤ (d + 1 + 3).factorial ^ (80 * (d + 1 + 1)) :=
    Nat.pow_le_pow_right (Nat.factorial_pos _) (by omega)
  have hpow : (n + 2) ^ 2 ≤ (n + 2) ^ (d + 1 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmul := Nat.mul_le_mul hfac hpow
  generalize (d + 1 + 3).factorial ^ 160 * (n + 2) ^ 2 = M at hmul ⊢
  generalize (d + 1 + 3).factorial ^ (80 * (d + 1 + 1)) * (n + 2) ^ (d + 1 + 1) = N at hmul ⊢
  have hN : M ≤ 2 ^ N := le_trans hmul (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hN)

/-- The double-exponential fixed-degree clause `SharpInequalityFixedDegree` unconditionally implies
the triple-exponential clause `SharpInequalityAllDegrees` across all `(d, n : ℕ)`. -/
theorem sharpInequalityFixedDegree_implies_allDegrees
    (h : AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree) :
    AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees := by
  intro d n
  rcases d with _ | d
  · exact sharpInequalityAt_zero _ _
  · refine sharpInequalityAt_mono_const ?_ (h (d + 1) n)
    exact_mod_cast fixed_degree_tower_le_all_degrees_tower d n

/-- Exact non-weakening 3-to-2 collapse of `AbcInequalityFields.Statement`. -/
theorem abcInequalityFieldsStatement_iff_two_clauses :
    AbcInequalityFields.Statement ↔
      AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree ∧
      AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  constructor
  · rintro ⟨_, hFixed, hUnif⟩
    exact ⟨hFixed, hUnif⟩
  · rintro ⟨hFixed, hUnif⟩
    exact ⟨sharpInequalityFixedDegree_implies_allDegrees hFixed, hFixed, hUnif⟩

/-- Every number field `F` satisfies `1 ≤ |(discr F : ℝ)|`. -/
theorem one_le_abs_discr (F : Type) [Field F] [NumberField F] :
    (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  have hcast : ((|NumberField.discr F| : ℤ) : ℝ) = |(NumberField.discr F : ℝ)| := Int.cast_abs
  rw [← hcast]
  exact_mod_cast h1

/-- Every number field `F` satisfies `0 ≤ Real.log |(discr F : ℝ)|`. -/
theorem zero_le_log_abs_discr (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| :=
  Real.log_nonneg (one_le_abs_discr F)

/-- Specializing `AbcRelativeFixedDegree` to base field `k = ℚ` unconditionally yields
`AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree` with identical constant. -/
theorem abcRelativeFixedDegree_implies_sharpInequalityFixedDegree
    (hRel : AbcInequalityRelative.Arithmetic.FixedDegree.AbcRelativeFixedDegree) :
    AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree := by
  intro d n F _ _ hd x hx0 hx1
  have hQ := hRel d n ℚ F hd x hx0 hx1
  have hHeight : AbcInequalityRelative.AbcStatement.absoluteLogHeight x =
      AbcInequalityFields.AbcStatement.absoluteLogHeight x := rfl
  have hLogR : AbcInequalityRelative.AbcStatement.logarithmicRadical x =
      AbcInequalityFields.AbcStatement.logarithmicRadical x := rfl
  rw [hHeight, hLogR, hd] at hQ
  generalize 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) = C at hQ ⊢
  generalize 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) = E at hQ
  have hRatTerm :
      Real.log |(NumberField.discr ℚ : ℝ)| / (Module.finrank ℚ ℚ : ℝ) +
        (1 + Real.log (Module.finrank ℚ ℚ : ℝ)) ^ E = 1 := by
    rw [NumberField.discr_rat, Module.finrank_self ℚ]
    simp
  rw [hRatTerm, mul_one] at hQ
  exact hQ

private lemma slope_one_disc_coeff_le (t : ℕ) :
    2 ^ (2 ^ 13 * (t + 2)) ≤ 2 ^ 2 ^ (2 ^ 16 * (t + 2)) := by
  have hpow : 2 ^ 13 ≤ 2 ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : 2 ^ 13 * (t + 2) ≤ 2 ^ 16 * (t + 2) := Nat.mul_le_mul_right (t + 2) hpow
  generalize 2 ^ 13 * (t + 2) = A at hmul ⊢
  generalize 2 ^ 16 * (t + 2) = B at hmul ⊢
  exact Nat.pow_le_pow_right (by omega) (le_trans hmul (Nat.le_of_lt Nat.lt_two_pow_self))

/-- `AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit` unconditionally implies
`AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree`. -/
theorem slopeOneExplicit_implies_inequalityFixedDegree
    (hSlope : AbcInequalityRelative.Arithmetic.ConstantSlope.SlopeOneExplicit) :
    AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree := by
  intro t F _ _ x hx0 hx1
  have h := hSlope t F x hx0 hx1
  dsimp only [AbcInequalityRelative.Arithmetic.ConstantSlope.AllFieldsAt] at h
  have hHeight : AbcInequalityRelative.AbcStatement.absoluteLogHeight x =
      AbcInequalityFields.AbcStatement.absoluteLogHeight x := rfl
  have hLogR : AbcInequalityRelative.AbcStatement.logarithmicRadical x =
      AbcInequalityFields.AbcStatement.logarithmicRadical x := rfl
  rw [hHeight, hLogR] at h
  change AbcInequalityFields.AbcStatement.absoluteLogHeight x ≤
    (1 + 1 / ((t : ℝ) + 1)) * AbcInequalityFields.AbcStatement.logarithmicRadical x +
      ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) *
        (Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
          (1 + Real.log (Module.finrank ℚ F : ℝ)) ^ 2 ^ (2 ^ 13 * (t + 2)))
  have hCoeff : ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) ≤ ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) := by
    exact_mod_cast slope_one_disc_coeff_le t
  generalize ((2 ^ (2 ^ 13 * (t + 2)) : ℕ) : ℝ) = B at h hCoeff
  generalize ((2 ^ 2 ^ (2 ^ 16 * (t + 2)) : ℕ) : ℝ) = C at h hCoeff ⊢
  generalize 2 ^ (2 ^ 13 * (t + 2)) = E at h ⊢
  have hDiscNonneg : 0 ≤ Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) :=
    div_nonneg (zero_le_log_abs_discr F) (Nat.cast_nonneg _)
  have hDiscLe :
      B * (Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)) ≤
        C * (Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)) :=
    mul_le_mul_of_nonneg_right hCoeff hDiscNonneg
  linarith

/-- Full cross-file deduction: `AbcInequalityRelative.Statement` unconditionally implies
`AbcInequalityFields.Statement`. -/
theorem abcInequalityRelativeStatement_implies_fieldsStatement
    (h : AbcInequalityRelative.Statement) :
    AbcInequalityFields.Statement := by
  rcases h with ⟨hRel, _, hSlopeOne⟩
  exact abcInequalityFieldsStatement_iff_two_clauses.mpr
    ⟨abcRelativeFixedDegree_implies_sharpInequalityFixedDegree hRel,
     slopeOneExplicit_implies_inequalityFixedDegree hSlopeOne⟩

/-! ## 5. Exact Rational Bridge (`F = ℚ`) and Unconditional `ε = 0` Sharpness Barrier -/

/-- For coprime positive naturals `a` and `c`, the absolute logarithmic height of `(a : ℚ) / c`
is at least `Real.log c`. -/
theorem log_le_absoluteLogHeight_rat_div {a c : ℕ} (_ha : 0 < a) (hc : 0 < c)
    (hac : a.Coprime c) :
    Real.log (c : ℝ) ≤ AbcInequalityFields.AbcStatement.absoluteLogHeight ((a : ℚ) / (c : ℚ)) := by
  let x : ℚ := (a : ℚ) / (c : ℚ)
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcInt : IsIntegral ℤ (c • x) := by
    have hcx : c • x = algebraMap ℤ ℚ (a : ℤ) := by
      simp [x, nsmul_eq_mul, mul_div_cancel₀ _ hcQ]
    rw [hcx]
    exact isIntegral_algebraMap
  have hDvdC : Algebra.natDenominator x ∣ c :=
    Algebra.natDenominator_dvd_iff.mpr hcInt
  have hDenPos : 0 < Algebra.natDenominator x :=
    Nat.pos_of_dvd_of_pos hDvdC hc
  have hDenInt : IsIntegral ℤ (Algebra.natDenominator x • x) :=
    Algebra.isIntegral_natDenominator_smul x
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hDenInt
  have hzeq : (z : ℚ) * (c : ℚ) = ((Algebra.natDenominator x * a : ℕ) : ℚ) := by
    have hz' : (z : ℚ) = (Algebra.natDenominator x : ℚ) * ((a : ℚ) / (c : ℚ)) := by
      simpa [x, nsmul_eq_mul] using hz
    rw [hz', mul_assoc, div_mul_cancel₀ _ hcQ]
    push_cast
    ring
  have hzInt : z * (c : ℤ) = ((Algebra.natDenominator x * a : ℕ) : ℤ) := by
    exact_mod_cast hzeq
  have hcDvdMul : c ∣ Algebra.natDenominator x * a := by
    have hIntDvd : (c : ℤ) ∣ ((Algebra.natDenominator x * a : ℕ) : ℤ) :=
      ⟨z, by linarith⟩
    exact Int.ofNat_dvd.mp hIntDvd
  have hcDvdDen : c ∣ Algebra.natDenominator x :=
    hac.symm.dvd_of_dvd_mul_right hcDvdMul
  have hcLeDen : (c : ℝ) ≤ (Algebra.natDenominator x : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hDenPos hcDvdDen
  have hDenLeMul : (Algebra.natDenominator x : ℝ) ≤ Height.mulHeight₁ x :=
    NumberField.natDenominator_le_mulHeight₁ x
  have hLogLe : Real.log (c : ℝ) ≤ Height.logHeight₁ x :=
    Real.log_le_log (Nat.cast_pos.mpr hc) (le_trans hcLeDen hDenLeMul)
  simpa [AbcInequalityFields.AbcStatement.absoluteLogHeight, Module.finrank_self ℚ, x] using hLogLe

section RationalHeightOneSpectrum

open IsDedekindDomain NumberField

private lemma rat_heightOneSpectrum_asIdeal_eq_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ)} ∧
      (Ideal.absNorm v.asIdeal).Prime := by
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  let J : Ideal ℤ := Ideal.comap (e.symm : ℤ →+* 𝓞 ℚ) v.asIdeal
  have hJPrime : J.IsPrime := Ideal.IsPrime.comap (e.symm : ℤ →+* 𝓞 ℚ)
  have hJNeBot : J ≠ ⊥ := by
    intro hBot
    apply v.ne_bot
    rw [Submodule.eq_bot_iff]
    intro r hr
    have her : e r ∈ J := by
      change e.symm (e r) ∈ v.asIdeal
      rw [RingEquiv.symm_apply_apply]
      exact hr
    rw [hBot, Submodule.mem_bot] at her
    exact e.injective (by simpa using her)
  have hPrimeJ : Prime J := Ideal.prime_of_isPrime hJNeBot hJPrime
  set pJ := Ideal.absNorm J
  have hpPrime : pJ.Prime := (Int.prime_absNorm J).mpr hPrimeJ
  have hJSpan : Ideal.span {((pJ : ℕ) : ℤ)} = J :=
    Int.ideal_span_absNorm_eq_self J
  have hvSpan : v.asIdeal = Ideal.span {((pJ : ℕ) : 𝓞 ℚ)} := by
    ext r
    have hmem : r ∈ v.asIdeal ↔ e r ∈ J := by
      change r ∈ v.asIdeal ↔ e.symm (e r) ∈ v.asIdeal
      rw [RingEquiv.symm_apply_apply]
    rw [hmem, ← hJSpan, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨e.symm z, e.injective ?_⟩
      rw [hz, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    · rintro ⟨s, rfl⟩
      exact ⟨e s, by simp [map_mul]⟩
  have hRank : Module.finrank ℤ (𝓞 ℚ) = 1 := by
    rw [RingOfIntegers.rank ℚ, Module.finrank_self ℚ]
  have hNormEq : Ideal.absNorm v.asIdeal = pJ := by
    rw [hvSpan, Ideal.absNorm_span_natCast, hRank, pow_one]
  exact ⟨hNormEq ▸ hvSpan, hNormEq ▸ hpPrime⟩

private lemma rat_heightOneSpectrum_absNorm_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v₁ v₂ hEq
  dsimp only at hEq
  ext1
  rw [(rat_heightOneSpectrum_asIdeal_eq_span v₁).1,
      (rat_heightOneSpectrum_asIdeal_eq_span v₂).1, hEq]

private noncomputable def ratHeightOneSpectrumOfPrime (p : ℕ) (hp : p.Prime) :
    HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {((p : ℕ) : 𝓞 ℚ)}
  isPrime := by
    let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
    have hEq : Ideal.span {((p : ℕ) : 𝓞 ℚ)} =
        Ideal.comap (e : 𝓞 ℚ →+* ℤ) (Ideal.span {((p : ℕ) : ℤ)}) := by
      ext r
      rw [Ideal.mem_span_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨e s, by simp [map_mul]⟩
      · rintro ⟨z, hz⟩
        refine ⟨e.symm z, e.injective ?_⟩
        change (e : 𝓞 ℚ →+* ℤ) r = e (((p : ℕ) : 𝓞 ℚ) * e.symm z)
        rw [hz, map_mul, map_natCast, RingEquiv.apply_symm_apply]
    rw [hEq]
    have hpInt : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (Ideal.span {((p : ℕ) : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr hpInt
    exact Ideal.IsPrime.comap (e : 𝓞 ℚ →+* ℤ)
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero

private lemma ratHeightOneSpectrumOfPrime_absNorm (p : ℕ) (hp : p.Prime) :
    Ideal.absNorm (ratHeightOneSpectrumOfPrime p hp).asIdeal = p := by
  dsimp [ratHeightOneSpectrumOfPrime]
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank ℚ, Module.finrank_self ℚ, pow_one]

private lemma rat_valuation_natCast_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (m : ℕ) :
    v.valuation ℚ (m : ℚ) = 1 ↔ ¬ (Ideal.absNorm v.asIdeal ∣ m) := by
  set p := Ideal.absNorm v.asIdeal
  have hvSpan : v.asIdeal = Ideal.span {((p : ℕ) : 𝓞 ℚ)} :=
    (rat_heightOneSpectrum_asIdeal_eq_span v).1
  have hcast : (m : ℚ) = algebraMap (𝓞 ℚ) ℚ (m : 𝓞 ℚ) := by simp
  rw [hcast, v.valuation_of_algebraMap, v.intValuation_eq_one_iff, hvSpan, Ideal.mem_span_singleton]
  refine not_congr ?_
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  constructor
  · rintro ⟨s, hs⟩
    have hInt : ((p : ℕ) : ℤ) ∣ (m : ℤ) :=
      ⟨e s, by simpa [map_mul] using congrArg e hs⟩
    exact Int.ofNat_dvd.mp hInt
  · rintro ⟨k, rfl⟩
    exact ⟨(k : 𝓞 ℚ), by push_cast; rfl⟩

/-- Exact identity between `AbcInequalityFields.AbcStatement.logarithmicRadical ((a : ℚ) / c)`
and `Real.log (naturalRadical (a * b * c))` for coprime positive naturals `a + b = c`. -/
theorem logarithmicRadical_rat_div_eq_log_naturalRadical {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (habc : a + b = c) :
    AbcInequalityFields.AbcStatement.logarithmicRadical ((a : ℚ) / (c : ℚ)) =
      Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
  have hc : 0 < c := by omega
  have hac : a.Coprime c := by
    rw [← habc, add_comm]
    exact Nat.coprime_add_self_right.mpr hab
  have hbc : b.Coprime c := by
    rw [← habc]
    exact Nat.coprime_add_self_right.mpr hab.symm
  let x : ℚ := (a : ℚ) / (c : ℚ)
  have hxSub : x - 1 = -((b : ℚ) / (c : ℚ)) := by
    have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have habcQ : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
    dsimp [x]
    field_simp [hcQ]
    linarith
  let P : HeightOneSpectrum (𝓞 ℚ) → Prop :=
    fun v => v.valuation ℚ x ≠ 1 ∨ v.valuation ℚ (x - 1) ≠ 1
  have hSuppIff : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      P v ↔ Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
    intro v
    set p := Ideal.absNorm v.asIdeal
    have hp : p.Prime := (rat_heightOneSpectrum_asIdeal_eq_span v).2
    have habcNe : a * b * c ≠ 0 := by positivity
    rw [Nat.mem_primeFactors]
    refine ⟨fun hPv => ⟨hp, ?_, habcNe⟩, fun ⟨_, hpDvd, _⟩ => ?_⟩
    · by_contra hNotDvd
      have hna : ¬ p ∣ a := fun h => hNotDvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) c)
      have hnb : ¬ p ∣ b := fun h => hNotDvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h a) c)
      have hnc : ¬ p ∣ c := fun h => hNotDvd (dvd_mul_of_dvd_right h (a * b))
      have hva : v.valuation ℚ (a : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v a).mpr hna
      have hvb : v.valuation ℚ (b : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v b).mpr hnb
      have hvc : v.valuation ℚ (c : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v c).mpr hnc
      have hvx : v.valuation ℚ x = 1 := by
        dsimp [x]
        rw [map_div₀, hva, hvc, div_one]
      have hvx1 : v.valuation ℚ (x - 1) = 1 := by
        rw [hxSub, Valuation.map_neg, map_div₀, hvb, hvc, div_one]
      rcases hPv with h1 | h2
      · exact h1 hvx
      · exact h2 hvx1
    · rcases hp.dvd_mul.mp hpDvd with hpab | hpc
      · rcases hp.dvd_mul.mp hpab with hpa | hpb
        · left
          have hnc : ¬ p ∣ c := fun hpc' => hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc')
          have hvc : v.valuation ℚ (c : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v c).mpr hnc
          have hva : v.valuation ℚ (a : ℚ) ≠ 1 :=
            fun h => (rat_valuation_natCast_eq_one_iff v a).mp h hpa
          dsimp [x]
          rw [map_div₀, hvc, div_one]
          exact hva
        · right
          have hnc : ¬ p ∣ c := fun hpc' => hp.not_dvd_one (hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb hpc')
          have hvc : v.valuation ℚ (c : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v c).mpr hnc
          have hvb : v.valuation ℚ (b : ℚ) ≠ 1 :=
            fun h => (rat_valuation_natCast_eq_one_iff v b).mp h hpb
          rw [hxSub, Valuation.map_neg, map_div₀, hvc, div_one]
          exact hvb
      · left
        have hna : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hac.gcd_eq_one ▸ Nat.dvd_gcd hpa hpc)
        have hva : v.valuation ℚ (a : ℚ) = 1 := (rat_valuation_natCast_eq_one_iff v a).mpr hna
        have hvc : v.valuation ℚ (c : ℚ) ≠ 1 :=
          fun h => (rat_valuation_natCast_eq_one_iff v c).mp h hpc
        dsimp [x]
        rw [map_div₀, hva, one_div]
        intro hInv
        exact hvc (inv_eq_one.mp hInv)
  classical
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
    (a * b * c).primeFactors.attach.image
      (fun p => ratHeightOneSpectrumOfPrime p.1 (Nat.prime_of_mem_primeFactors p.2))
  have hMemS : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∈ S ↔ P v := by
    intro v
    rw [hSuppIff v]
    constructor
    · intro hv
      rcases Finset.mem_image.mp hv with ⟨⟨p, hpMem⟩, _, rfl⟩
      simpa [ratHeightOneSpectrumOfPrime_absNorm] using hpMem
    · intro hvMem
      refine Finset.mem_image.mpr ⟨⟨Ideal.absNorm v.asIdeal, hvMem⟩, Finset.mem_attach _ _, ?_⟩
      apply rat_heightOneSpectrum_absNorm_injective
      exact ratHeightOneSpectrumOfPrime_absNorm _ (Nat.prime_of_mem_primeFactors hvMem)
  have hInner : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (∑ᶠ (_ : P v), Real.log (Ideal.absNorm v.asIdeal)) =
        if P v then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
    intro v
    by_cases hPv : P v <;> simp [hPv]
  have hFinsum :
      (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)) =
        ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    simp_rw [hInner]
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun v hv => ?_
      have hPv : P v := (hMemS v).mp hv
      simp [hPv]
    · intro v hv
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hv
      exact Finset.mem_coe.mpr ((hMemS v).mpr hv.1)
  have hSumBij :
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) =
        ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) := by
    refine Finset.sum_bij (fun v _ => Ideal.absNorm v.asIdeal) ?_ ?_ ?_ ?_
    · intro v hv
      exact (hSuppIff v).mp ((hMemS v).mp hv)
    · intro v₁ _ v₂ _ hEq
      exact rat_heightOneSpectrum_absNorm_injective hEq
    · intro p hpMem
      refine ⟨ratHeightOneSpectrumOfPrime p (Nat.prime_of_mem_primeFactors hpMem), ?_, ?_⟩
      · exact (hMemS _).mpr ((hSuppIff _).mpr (by
          simpa [ratHeightOneSpectrumOfPrime_absNorm] using hpMem))
      · exact ratHeightOneSpectrumOfPrime_absNorm p (Nat.prime_of_mem_primeFactors hpMem)
    · intro v _
      rfl
  have hLogProd :
      ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) =
        Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
    dsimp [AbcInequalityRationals.AbcStatement.naturalRadical]
    push_cast
    rw [Real.log_prod]
    intro p hpMem
    exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hpMem).ne_zero
  dsimp [AbcInequalityFields.AbcStatement.logarithmicRadical]
  change (∑ᶠ (v : HeightOneSpectrum (𝓞 ℚ)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)) /
      (Module.finrank ℚ ℚ : ℝ) = _
  rw [hFinsum, hSumBij, hLogProd, Module.finrank_self ℚ]
  simp

end RationalHeightOneSpectrum

/-- Specializing `SharpInequalityAt 1 ε C` to `F = ℚ` and `x = (a : ℚ) / c` unconditionally yields
`NaturalInequalityAt ε (Real.exp C)` for every `ε C : ℝ`. -/
theorem sharpInequalityAt_one_implies_naturalInequalityAt (ε C : ℝ)
    (hSharp : AbcInequalityFields.AbcStatement.SharpInequalityAt 1 ε C) :
    AbcInequalityRationals.AbcStatement.NaturalInequalityAt ε (Real.exp C) := by
  intro a b c ha hb hab habc
  have hc : 0 < c := by omega
  have hac : a.Coprime c := by
    rw [← habc, add_comm]
    exact Nat.coprime_add_self_right.mpr hab
  let x : ℚ := (a : ℚ) / (c : ℚ)
  have hcQ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hx0 : x ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hcQ
  have hx1 : x ≠ 1 := by
    intro h1
    have hEqQ : (a : ℚ) = (c : ℚ) := (div_eq_one_iff_eq hcQ).mp h1
    have hEqN : a = c := Nat.cast_injective hEqQ
    omega
  have hQ := hSharp ℚ (Module.finrank_self ℚ) x hx0 hx1
  rw [NumberField.discr_rat, logarithmicRadical_rat_div_eq_log_naturalRadical ha hb hab habc] at hQ
  norm_num at hQ
  have hLogC : Real.log (c : ℝ) ≤
      (1 + ε) * Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) + C :=
    (log_le_absoluteLogHeight_rat_div ha hc hac).trans hQ
  have hRadPos : 0 < (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) := by
    dsimp [AbcInequalityRationals.AbcStatement.naturalRadical]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  calc (c : ℝ)
    _ = Real.exp (Real.log (c : ℝ)) := (Real.exp_log (Nat.cast_pos.mpr hc)).symm
    _ ≤ Real.exp ((1 + ε) *
          Real.log (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) + C) :=
        Real.exp_le_exp.mpr hLogC
    _ = Real.exp C *
          Real.exp (Real.log
            (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) * (1 + ε)) := by
        rw [add_comm, Real.exp_add, mul_comm (1 + ε)]
    _ = Real.exp C *
          (AbcInequalityRationals.AbcStatement.naturalRadical (a * b * c) : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_def_of_pos hRadPos]

/-- 2-adic lifting-the-exponent divisibility: `2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1` for all
`k : ℕ`. -/
theorem two_pow_add_three_dvd_three_pow_two_pow_sub_one (k : ℕ) :
    2 ^ (k + 3) ∣ 3 ^ (2 ^ (k + 1)) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    set X := 3 ^ (2 ^ (k + 1))
    have hXodd : 2 ∣ X + 1 := by
      have hMod : X % 2 = 1 := by
        dsimp [X]
        rw [Nat.pow_mod]
        norm_num
      omega
    have hSq : 3 ^ (2 ^ (k + 2)) - 1 = (X - 1) * (X + 1) := by
      have hPow : 3 ^ (2 ^ (k + 2)) = X * X := by
        dsimp [X]
        rw [← pow_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by ring]
      have hXpos : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
      have hAdd : (X - 1) * (X + 1) + 1 = X * X := by
        zify [hXpos]
        ring
      rw [hPow]
      exact Nat.sub_eq_of_eq_add hAdd.symm
    rw [hSq, show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul ih hXodd

private lemma naturalRadical_le_self {m : ℕ} (hm : 0 < m) :
    AbcInequalityRationals.AbcStatement.naturalRadical m ≤ m := by
  dsimp [AbcInequalityRationals.AbcStatement.naturalRadical]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- Unconditional `ε = 0` sharpness barrier for rational `abc`: for every constant `K : ℝ`,
`NaturalInequalityAt 0 K` is false. -/
theorem not_naturalInequalityAt_zero (K : ℝ) :
    ¬ AbcInequalityRationals.AbcStatement.NaturalInequalityAt 0 K := by
  intro hAt
  let k : ℕ := Nat.ceil (6 * K)
  let c : ℕ := 3 ^ (2 ^ (k + 1))
  let b : ℕ := c - 1
  have hcGe9 : 9 ≤ c := by
    have h2 : 2 ≤ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 1 ≤ k + 1)
    exact le_trans (by decide : 9 ≤ 3 ^ 2)
      (Nat.pow_le_pow_right (n := 3) (by omega) h2)
  have hbPos : 0 < b := by omega
  have hcPos : 0 < c := by omega
  have habc : 1 + b = c := by omega
  obtain ⟨m, hmEq⟩ := two_pow_add_three_dvd_three_pow_two_pow_sub_one k
  have hmEq' : b = 2 ^ (k + 3) * m := hmEq
  have hmPos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hmEq'
      omega
    · exact hpos
  have hSub : (1 * b * c).primeFactors ⊆ insert 2 (insert 3 m.primeFactors) := by
    intro p hpMem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hpDvd : p ∣ b * c := by
      simpa using Nat.dvd_of_mem_primeFactors hpMem
    rcases hp.dvd_mul.mp hpDvd with hpb | hpc
    · rw [hmEq'] at hpb
      rcases hp.dvd_mul.mp hpb with hp2 | hpm
      · have hpDvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hp2
        have hpEq2 : p = 2 :=
          (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two p hpDvd2).resolve_left hp.ne_one
        subst hpEq2
        exact Finset.mem_insert_self 2 _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hp, hpm, hmPos.ne'⟩))
    · have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow hpc
      have hpEq3 : p = 3 :=
        (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three p hp3).resolve_left hp.ne_one
      subst hpEq3
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self 3 _)
  have hRadLe : AbcInequalityRationals.AbcStatement.naturalRadical (1 * b * c) ≤ 6 * m := by
    dsimp [AbcInequalityRationals.AbcStatement.naturalRadical]
    have hOneLe : ∀ p ∈ insert 2 (insert 3 m.primeFactors), p ∉ (1 * b * c).primeFactors → 1 ≤ p := by
      intro p hpIn _
      rcases Finset.mem_insert.mp hpIn with rfl | hpIn3
      · omega
      · rcases Finset.mem_insert.mp hpIn3 with rfl | hpInM
        · omega
        · exact (Nat.prime_of_mem_primeFactors hpInM).one_le
    have hProdSub :
        ∏ p ∈ (1 * b * c).primeFactors, p ≤ ∏ p ∈ insert 2 (insert 3 m.primeFactors), p :=
      Finset.prod_le_prod_of_subset_of_one_le hSub hOneLe
    have hInsert2 :
        ∏ p ∈ insert 2 (insert 3 m.primeFactors), p ≤ 2 * ∏ p ∈ insert 3 m.primeFactors, p := by
      by_cases h2 : 2 ∈ insert 3 m.primeFactors
      · rw [Finset.insert_eq_of_mem h2]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · rw [Finset.prod_insert h2]
    have hInsert3 :
        ∏ p ∈ insert 3 m.primeFactors, p ≤ 3 * ∏ p ∈ m.primeFactors, p := by
      by_cases h3 : 3 ∈ m.primeFactors
      · rw [Finset.insert_eq_of_mem h3]
        exact Nat.le_mul_of_pos_left _ (by omega)
      · rw [Finset.prod_insert h3]
    have hmLe : ∏ p ∈ m.primeFactors, p ≤ m := naturalRadical_le_self hmPos
    nlinarith
  have hIneq := hAt 1 b c Nat.one_pos hbPos (Nat.coprime_one_left b) habc
  rw [add_zero, Real.rpow_one] at hIneq
  have hRadPos : 0 < (AbcInequalityRationals.AbcStatement.naturalRadical (1 * b * c) : ℝ) := by
    dsimp [AbcInequalityRationals.AbcStatement.naturalRadical]
    exact Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hKpos : 0 < K := by
    by_contra hKle
    have hKnonpos : K ≤ 0 := le_of_not_gt hKle
    have hRHS : K * (AbcInequalityRationals.AbcStatement.naturalRadical (1 * b * c) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hKnonpos hRadPos.le
    have hcPosR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcPos
    linarith
  have hRadLeR :
      (AbcInequalityRationals.AbcStatement.naturalRadical (1 * b * c) : ℝ) ≤ 6 * (m : ℝ) := by
    exact_mod_cast hRadLe
  have hbLtC : (2 : ℝ) ^ (k + 3) * (m : ℝ) < (c : ℝ) := by
    have hNat : 2 ^ (k + 3) * m < c := by omega
    exact_mod_cast hNat
  have hPow2Pos : (0 : ℝ) < (2 : ℝ) ^ (k + 3) := by positivity
  have hMul :
      (c : ℝ) * (2 : ℝ) ^ (k + 3) ≤ (6 * K) * (c : ℝ) := by
    calc (c : ℝ) * (2 : ℝ) ^ (k + 3)
      _ ≤ (K * (AbcInequalityRationals.AbcStatement.naturalRadical (1 * b * c) : ℝ)) *
            (2 : ℝ) ^ (k + 3) :=
          mul_le_mul_of_nonneg_right hIneq hPow2Pos.le
      _ ≤ (K * (6 * (m : ℝ))) * (2 : ℝ) ^ (k + 3) := by
          gcongr
      _ = (6 * K) * ((2 : ℝ) ^ (k + 3) * (m : ℝ)) := by ring
      _ ≤ (6 * K) * (c : ℝ) :=
          mul_le_mul_of_nonneg_left hbLtC.le (by positivity)
  have hcPosR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hcPos
  have hPowLe6K : (2 : ℝ) ^ (k + 3) ≤ 6 * K := by
    nlinarith
  have h6KLeK : 6 * K ≤ (k : ℝ) := Nat.le_ceil (6 * K)
  have hKLtPow : (k : ℝ) < (2 : ℝ) ^ (k + 3) := by
    have hNatLt : k < 2 ^ (k + 3) :=
      lt_trans (by omega : k < k + 3) Nat.lt_two_pow_self
    exact_mod_cast hNatLt
  linarith

/-- Unconditional `ε = 0` sharpness barrier for number-field `SharpInequalityAt 1 0 C`:
no additive constant `C : ℝ` satisfies `SharpInequalityAt 1 0 C`. -/
theorem not_sharpInequalityAt_one_zero (C : ℝ) :
    ¬ AbcInequalityFields.AbcStatement.SharpInequalityAt 1 0 C := by
  intro hSharp
  exact not_naturalInequalityAt_zero (Real.exp C)
    (sharpInequalityAt_one_implies_naturalInequalityAt 0 C hSharp)

end TruthMines.RelativeAbcTorsionAndSerre

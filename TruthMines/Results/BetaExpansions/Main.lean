module

public import TruthMines.Results.BetaExpansions.Nonintegral

/-!
# Complexity of β-expansions of algebraic numbers

No restriction on the Mahler measure or on the other conjugates of
the base is imposed. The expansion of one is included.
-/

public section
noncomputable section

namespace TruthMines.BetaExpansions

open Core.NumberTheory.Transcendence.CurvePeriods Core.Combinatorics.Words Filter

variable {β x : ℝ} {q : ℕ}

/-- The algebraic-number form of the complexity theorem. -/
theorem algebraic_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : IsAlgebraic ℚ x)
    (hp : ¬ HasPeriodicTail (greedy β x)) :
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop :=
  greedy_growth ha hβ hx
    ((show IsAlgebraic ℚ (x : ℂ) from hz.algebraMap).extendScalars
      (algebraMap ℚ PeriodComplex).injective) hp

/-- A nonperiodic automatic greedy expansion in an algebraic base
represents a number transcendental even over the field of curve periods. -/
theorem automatic_transcendence (ha : IsAlgebraic ℚ β) (hβ : 1 < β)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : 1 < q) (h : IsAutomatic q (greedy β x))
    (hp : ¬ HasPeriodicTail (greedy β x)) : Transcendental PeriodComplex (x : ℂ) :=
  fun hz => not_automatic_of_growth hq (greedy_growth ha hβ hx hz hp) h

/-- A non-Parry algebraic base has superlinear block complexity in
the Rényi expansion of unity. -/
theorem unity_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β)
    (hp : ¬ HasPeriodicTail (greedy β 1)) :
    Tendsto (fun n : ℕ => (words (greedy β 1) n : ℝ) / n) atTop atTop :=
  algebraic_growth ha hβ ⟨zero_le_one,le_rfl⟩ isAlgebraic_one hp

/-- Automaticity of a nonperiodic expansion of unity forces the base
itself to be transcendental. -/
theorem automatic_unity (hβ : 1 < β) (hq : 1 < q) (h : IsAutomatic q (greedy β 1))
    (hp : ¬ HasPeriodicTail (greedy β 1)) : Transcendental ℚ β :=
  fun ha => not_automatic_of_growth hq (unity_growth ha hβ hp) h

/-- No aperiodicity hypothesis is required for reciprocals of nonzero
algebraic integers in (0,1] if the base is not an algebraic integer. -/
theorem nonintegral_growth (ha : IsAlgebraic ℚ β) (hβ : 1 < β) (hi : ¬ IsIntegral ℤ β)
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) (hx' : IsIntegral ℤ x⁻¹) :
    Tendsto (fun n : ℕ => (words (greedy β x) n : ℝ) / n) atTop atTop := by
  have hz : IsAlgebraic ℚ x := inv_inv x ▸
    (IsIntegral.tower_top (A := ℚ) hx').isAlgebraic.inv
  exact algebraic_growth ha hβ ⟨hx.1.le,hx.2⟩ hz
    (fun hp => hi (integral_of_periodic hβ hx hx' hp))

/-- The expansion of unity in every noninteger rational base greater
than one, in particular 3/2, has superlinear block complexity. -/
theorem rational_unity_growth (b : ℚ) (hb : 1 < b) (hd : b.den ≠ 1) :
    Tendsto (fun n : ℕ => (words (greedy b 1) n : ℝ) / n) atTop atTop := by
  refine nonintegral_growth (isAlgebraic_ratCast ℚ b) (by exact_mod_cast hb) ?_
    ⟨zero_lt_one,le_rfl⟩ (by rw [inv_one]; exact isIntegral_one)
  intro hi
  have hi' : IsIntegral ℤ b :=
    isIntegral_algebraMap_iff (B := ℝ) |>.mp hi
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  apply hd
  rw [← ha]
  exact Rat.den_intCast a

end TruthMines.BetaExpansions

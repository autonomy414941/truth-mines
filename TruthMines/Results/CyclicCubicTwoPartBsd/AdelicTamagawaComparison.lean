module

public import TruthMines.Results.CyclicCubicTwoPartBsd.AdelicGaugeVolume
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic.AdicTamagawaVolume

/-!
# The adelic volume in the BSD period convention

This is the downstream BSD application of the Core adelic volume theorem
with adic Tamagawa numbers. It reuses the existing discriminant-normalized
real and complex periods. It does not assert the conjectural BSD leading
coefficient, the existence of a global minimal equation, or an equality with
a fractional ideal norm or schematic component group.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open NumberField WeierstrassCurve Set
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.Adelic
open scoped Classical ENNReal BigOperators

namespace TruthMines.CyclicCubicTwoPartBsd

/-- The existing BSD scalar period, true finite Euler-corrected Haar factors, and
the existing BSD Tamagawa numbers agree for the same arbitrary equation.
The finite differential factors account for the equation not being minimal. -/
theorem adelicTamagawaVolume_eq_bsd {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    adelicTamagawaMeasure W Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) *
          ∏ᶠ z : FinPlace K, finiteGaugeScale W z := by
  rw [adelicTamagawaVolume_eq_tamagawaProduct]
  simp_rw [infiniteLocalGauge_univ_eq_infinitePlacePeriod]
  have hs : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hp (q : InfinitePlace K) : 0 ≤ infinitePlacePeriod W q := by
    apply (ENNReal.ofReal_pos.mp _).le
    rw [← infiniteLocalGauge_univ_eq_infinitePlacePeriod]
    exact (adelicLocalMass_pos_finite W (Place.inf q)).1
  rw [globalMinimalArchimedeanPeriod, ENNReal.ofReal_div_of_pos hs,
    ENNReal.ofReal_prod_of_nonneg (fun q _ ↦ hp q)]
  simp only [adelicDiscriminantFactor, div_eq_mul_inv]
  ac_rfl

/-- If the BSD model is minimal at all finite places, its period and Tamagawa
product give the adelic volume without a differential correction. -/
theorem adelicTamagawaVolume_eq_bsd_of_globalMinimal {K : Type} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : IsNumberFieldGlobalMinimalModel W) :
    adelicTamagawaMeasure W Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) := by
  rw [adelicTamagawaVolume_eq_bsd]
  have hScale (z : FinPlace K) : finiteGaugeScale W z = 1 :=
    finiteGaugeScale_eq_one_of_adic_isMinimal W z (hW.2 z)
  simp only [hScale, finprod_one, mul_one]


/-- The BSD volume term uses the period on the globally minimal equation
but may use the Tamagawa indices computed from the original equation. -/
theorem adelicTamagawaVolume_eq_bsd_from_globalMinimalModel {K : Type} [Field K] [NumberField K]
    (W W_min : WeierstrassCurve K) [W.IsElliptic] [W_min.IsElliptic]
    (h : IsNumberFieldGlobalMinimalModelFor W W_min) :
    adelicTamagawaMeasure W_min Set.univ =
      ENNReal.ofReal (globalMinimalArchimedeanPeriod W_min) *
        (numberFieldGlobalTamagawa W : ℝ≥0∞) := by
  obtain ⟨⟨A, rfl⟩, hmin⟩ := h
  rw [adelicTamagawaVolume_eq_bsd_of_globalMinimal _ hmin]
  simp only [numberFieldGlobalTamagawa, numberFieldLocalTamagawa_variableChange]

end TruthMines.CyclicCubicTwoPartBsd

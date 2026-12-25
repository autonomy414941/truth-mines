module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoComplexPeriods
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.HeckeCuspMatrix
import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.WeightTwoPrimitiveTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Covariance of weight-two complex periods in rational cusp coordinates

Changing a rational cusp chart by a rational matrix changes the limiting
primitive by the same additive constant at both endpoints. This constructs
the period covariance for the actual arithmetic cusp and slash models.
Unlike the determinant-one chart at a single cusp, it applies to every
rational matrix of positive determinant, including a nonsquare determinant.

For the classical change of variables of the integration pairing, see Stein,
*Modular Forms: A Computational Approach*, Proposition 1.38,
https://www.wstein.org/books/modform/modform/modular_symbols.html.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter OnePoint UpperHalfPlane Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm Topology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols

open HeckeMatrix WeightTwoAdditiveTwist WeightTwoPrimitiveTransport

local notation "twoPiI" => (2 * (Real.pi : ℂ) * Complex.I)

private def cuspChart (r : ℚ) : SL(2, ℚ) :=
  ⟨!![r, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem realEntry (g : Gq) (i j : Fin 2) :
    (g.map (Rat.castHom ℝ)) i j = (g i j : ℝ) := rfl

private theorem translate_infty (g : Gq) :
    rationalCuspTranslate g (maninCuspAt 1) =
      if g 1 0 = 0 then maninCuspAt 1 else rationalManinCusp (g 0 0 / g 1 0) := by
  have hinfty : (maninCuspAt 1).val = (OnePoint.infty : OnePoint ℝ) := by
    rw [← rationalCuspEquiv_infty, rationalCuspEquiv_val, OnePoint.map_infty]
  apply Subtype.ext
  rw [rationalCuspTranslate_val, hinfty, OnePoint.smul_infty_eq_ite, realEntry, realEntry]
  by_cases hc : g 1 0 = 0
  · have hc' : (g 1 0 : ℝ) = 0 := by exact_mod_cast hc
    rw [ite_eq_left hc, ite_eq_left hc', hinfty]
  · have hc' : (g 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
    rw [ite_eq_right hc, ite_eq_right hc', rationalManinCusp_val]
    simp only [Rat.cast_div]

private theorem chart_covers_cusp (x : ManinCusps) :
    ∃ g : Gq, rationalCuspTranslate g (maninCuspAt 1) = x := by
  obtain ⟨q, rfl⟩ := rationalCuspEquiv.surjective x
  induction q using OnePoint.rec
  · refine ⟨1, ?_⟩
    simp [translate_infty]
  · rename_i r
    refine ⟨(cuspChart r).toGL, ?_⟩
    change rationalCuspTranslate (cuspChart r).toGL (maninCuspAt 1) = rationalManinCusp r
    have hc : ((cuspChart r).toGL) 1 0 = (1 : ℚ) := rfl
    have ha : ((cuspChart r).toGL) 0 0 = r := rfl
    simp only [translate_infty, hc, ha, one_ne_zero, ite_false, div_one]

private theorem normalizedChart_lowerLeft (g : Gq) (hc : g 1 0 ≠ 0) :
    (((cuspChart (g 0 0 / g 1 0)).toGL⁻¹) * g) 1 0 = 0 := by
  rw [← map_inv Matrix.SpecialLinearGroup.toGL]
  change (((↑((cuspChart (g 0 0 / g 1 0))⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) *
    (↑g : Matrix (Fin 2) (Fin 2) ℚ)) 1 0) = 0
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  change (-1 : ℚ) * g 0 0 + (g 0 0 / g 1 0) * g 1 0 = 0
  rw [div_mul_cancel₀ _ hc]
  ring

/-- The cusp limit along an arbitrary rational matrix is its actual
endpoint period. The upper triangular change of parameter preserves the
filter at infinity, so no square root of the determinant is needed. -/
theorem tendsto_smul_normalizedPrimitive_rationalChart
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2) (g : Gq) {P : ℂ → ℂ}
    (hP : ∀ z : ℍ, HasDerivAt P (twoPiI * f z) (z : ℂ))
    (hPinf : Tendsto (fun z : ℍ ↦ P (z : ℂ)) atImInfty (𝓝 0)) :
    Tendsto (fun z : ℍ ↦ P ((g.map (Rat.castHom ℝ)) • z : ℍ)) atImInfty
      (𝓝 (cuspPeriodValue f (rationalCuspTranslate g (maninCuspAt 1)))) := by
  rw [translate_infty]
  by_cases hc : g 1 0 = 0
  · rw [ite_eq_left hc, cuspPeriodValue_infty]
    have hc' : (g.map (Rat.castHom ℝ)) 1 0 = 0 := by rw [realEntry, hc, Rat.cast_zero]
    exact hPinf.comp (tendsto_smul_atImInfty hc')
  · rw [ite_eq_right hc, cuspPeriodValue_rational]
    let k := cuspChart (g 0 0 / g 1 0)
    let b := k.toGL⁻¹ * g
    have hb : (b.map (Rat.castHom ℝ)) 1 0 = 0 := by
      rw [realEntry, normalizedChart_lowerLeft g hc, Rat.cast_zero]
    have hg := tendsto_smul_normalizedPrimitive_cusp f k hP hPinf
    have hkb : k.toGL * b = g := by simp [b]
    have h₀ : k 1 0 = (1 : ℚ) := rfl
    have h₁ : k 0 0 = g 0 0 / g 1 0 := rfl
    simp only [h₀, h₁, one_ne_zero, ite_false, div_one] at hg
    simpa only [Function.comp_def, ← mul_smul, ← map_mul, hkb] using hg.comp (tendsto_smul_atImInfty hb)

/-- The actual period of a weight-two slashed form at a cusp equals
the period at the transported cusp, renormalized by the new infinity. -/
theorem cuspPeriodValue_rationalTranslate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (g : Gq) (hg : 0 < g.det.val) (x : ManinCusps) :
    cuspPeriodValue (rationalTranslate f g) x =
      cuspPeriodValue f (rationalCuspTranslate g x) -
      cuspPeriodValue f (rationalCuspTranslate g (maninCuspAt 1)) := by
  obtain ⟨P, hP, hPinf⟩ := exists_normalizedPrimitive f
  obtain ⟨Q, hQ, hQinf⟩ := exists_normalizedPrimitive (rationalTranslate f g)
  have hgr : 0 < (g.map (Rat.castHom ℝ)).det.val := by
    change 0 < ((Rat.castHom ℝ).mapMatrix (g : Matrix (Fin 2) (Fin 2) ℚ)).det
    rw [← RingHom.map_det, Rat.coe_castHom]
    exact_mod_cast hg
  obtain ⟨c, hc⟩ := primitive_transport_constant _ hgr (f : ℍ → ℂ) P Q twoPiI hP hQ
  have h₀ : Tendsto (fun z : ℍ ↦ P ((g.map (Rat.castHom ℝ)) • z : ℍ)) atImInfty (𝓝 c) := by
    simpa only [hc, zero_add] using (hQinf.add (tendsto_const_nhds (x := c)))
  have hc₀ : c = cuspPeriodValue f (rationalCuspTranslate g (maninCuspAt 1)) :=
    tendsto_nhds_unique h₀ (tendsto_smul_normalizedPrimitive_rationalChart f g hP hPinf)
  obtain ⟨k, hk⟩ := chart_covers_cusp x
  have hf := tendsto_smul_normalizedPrimitive_rationalChart f (g * k) hP hPinf
  have hq := tendsto_smul_normalizedPrimitive_rationalChart (rationalTranslate f g) k hQ hQinf
  have h₁ : Tendsto (fun z : ℍ ↦ P (((g * k).map (Rat.castHom ℝ)) • z : ℍ)) atImInfty
      (𝓝 (cuspPeriodValue (rationalTranslate f g) x + c)) := by
    simpa only [map_mul, mul_smul, hc, hk] using (hq.add (tendsto_const_nhds (x := c)))
  rw [rationalCuspTranslate_mul, hk] at hf
  exact eq_sub_iff_add_eq.mpr (hc₀ ▸ tendsto_nhds_unique h₁ hf)

/-- The additive normalization cancels on the oriented edge. This is
the usual change-of-variables identity for the weight-two period pairing. -/
theorem cuspPeriodValue_diff_rationalTranslate
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] (f : CuspForm Γ 2)
    (g : Gq) (hg : 0 < g.det.val) (x y : ManinCusps) :
    cuspPeriodValue (rationalTranslate f g) y - cuspPeriodValue (rationalTranslate f g) x =
      cuspPeriodValue f (rationalCuspTranslate g y) - cuspPeriodValue f (rationalCuspTranslate g x) := by
  simp only [cuspPeriodValue_rationalTranslate f g hg]
  ring

end TruthMines.Core.NumberTheory.EllipticArithmetic.ComplexPeriodSymbols

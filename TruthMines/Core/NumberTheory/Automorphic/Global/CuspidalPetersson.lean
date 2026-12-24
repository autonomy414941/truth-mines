/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSubspace
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalCenter
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Faithfulness and the Petersson pairing in the norm-one realization -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

/-- The Weil measure has full support, so continuous representatives which
agree as square-integrable classes actually agree at every quotient point. -/
instance normOneAutomorphicMeasure_openPos :
    (normOneAutomorphicMeasure n μ).IsOpenPosMeasure := by
  classical
  let H := (rationalNormOneGL n K).range
  let π := inverseCoset H
  have hπ : Continuous π := QuotientGroup.continuous_mk.comp continuous_inv
  have hsurj : Function.Surjective π := inverseCoset_surj _
  let : μ.inv.IsOpenPosMeasure := continuous_inv.isOpenPosMeasure_map (μ := μ) inv_surjective
  constructor
  intro U hU hne hzero
  let B := π ⁻¹' U
  have hB : IsOpen B := hU.preimage hπ
  have hp : μ.inv B ≠ 0 := hB.measure_ne_zero μ.inv (hsurj.nonempty_preimage.mpr hne)
  let f : normOneGL n K → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hB.measurableSet
  have ha : ∀ᵐ q ∂normOneAutomorphicMeasure n μ, q ∉ U := compl_mem_ae_iff.mpr hzero
  have hae : leftAverage H Measure.count f =ᵐ[normOneAutomorphicMeasure n μ] 0 := by
    filter_upwards [ha] with q hq
    have hu (u : H) : (u.val*q.out⁻¹) ∉ B := by
      change inverseCoset H (u.val*q.out⁻¹) ∉ U
      rwa [inverseCoset_subgroup_mul, inverseCoset_out_inv]
    change (∫⁻ u : H, f (u.val*q.out⁻¹) ∂Measure.count) = 0
    simp [f,hu]
  apply hp
  calc
    _ = ∫⁻ x, f x ∂μ.inv := (lintegral_indicator_one hB.measurableSet).symm
    _ = ∫⁻ q, leftAverage H Measure.count f q ∂normOneAutomorphicMeasure n μ :=
      (normOneAutomorphicMeasure_Weil n μ hf).symm
    _ = ∫⁻ _, (0 : ℝ≥0∞) ∂normOneAutomorphicMeasure n μ := lintegral_congr_ae hae
    _ = _ := by simp

/-- An exact injectivity criterion before a split-central character has
been fixed. Values on norm one, not values off norm one, are recovered. -/
theorem cuspToL2_eq_iff (f h : squareIntegrableCusp μ) :
    cuspToL2 μ f = cuspToL2 μ h ↔ ∀ x : normOneGL n K, f.val.val x.val = h.val.val x.val := by
  constructor
  · intro he
    have ha := (cuspToL2_ae μ f).symm
    rw [he] at ha
    have e := Measure.eq_of_ae_eq (ha.trans (cuspToL2_ae μ h))
      (continuous_descentCusp f.val) (continuous_descentCusp h.val)
    intro x
    simpa only [descentCusp_inverseCoset] using congrFun e (inverseCoset (rationalNormOneGL n K).range x)
  · intro he
    apply Lp.ext
    filter_upwards [cuspToL2_ae μ f, cuspToL2_ae μ h] with q h1 h2
    exact h1.trans ((he q.out⁻¹).trans h2.symm)

/-- On a fixed split-central character, norm-one values determine the
entire global function. The character can be nontrivial. -/
theorem cuspToL2_faithful_on_central_character (hn : 0 < n) (w : InfinitePlace K)
    (ω : ℝ → ℂ) (f h : squareIntegrableCusp μ)
    (hf : ∀ g t, f.val.val (g * splitCenter n w t) = ω t * f.val.val g)
    (hh : ∀ g t, h.val.val (g * splitCenter n w t) = ω t * h.val.val g)
    (he : cuspToL2 μ f = cuspToL2 μ h) : f = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let e := normOneCenterHomeomorph hn w
  have eg := e.symm_apply_apply g
  change (normOnePart hn w g).val * splitCenter n w (Real.log (determinantModulus n K g)) = g at eg
  calc
    f.val.val g = f.val.val ((normOnePart hn w g).val * splitCenter n w (Real.log (determinantModulus n K g))) :=
      congrArg f.val.val eg.symm
    _ = h.val.val ((normOnePart hn w g).val * splitCenter n w (Real.log (determinantModulus n K g))) := by
      rw [hf, hh, (cuspToL2_eq_iff μ f h).mp he]
    _ = h.val.val g := congrArg h.val.val eg

omit [μ.IsHaarMeasure] in
/-- The actual Petersson pairing for the native measure, including its
normalization by counting the rational subgroup. -/
theorem cuspToL2_inner (f h : squareIntegrableCusp μ) :
    ⟪cuspToL2 μ f, cuspToL2 μ h⟫_ℂ = ∫ q, star (descentCusp f.val q) * descentCusp h.val q
      ∂normOneAutomorphicMeasure n μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cuspToL2_ae μ f, cuspToL2_ae μ h] with q h1 h2
  rw [h1,h2]
  exact mul_comm _ _

end TruthMines.Core.NumberTheory.Automorphic.Global

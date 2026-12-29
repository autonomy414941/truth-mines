-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CartanRadialDisintegration4

/-! # The actual one-dimensional positive radial Haar shell -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Filter Matrix
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

namespace TruthMines.Results.GL4BeyondEndoscopy

abbrev PositiveScalar4 := Set.Ioi (0:ℝ)

def positiveScalarLebesgue4 : Measure PositiveScalar4 :=
  (volume:Measure ℝ).comap Subtype.val

theorem positiveScalarLebesgue4_sigmaFinite : SigmaFinite positiveScalarLebesgue4 := by
  apply SigmaFinite.of_map positiveScalarLebesgue4 measurable_subtype_coe.aemeasurable
  unfold positiveScalarLebesgue4
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).map_comap,Subtype.range_coe]
  infer_instance

def positiveScalarHaar4 : Measure PositiveScalar4 :=
  positiveScalarLebesgue4.withDensity fun r=>ENNReal.ofReal r.val⁻¹

theorem positiveScalarHaar4_sigmaFinite : SigmaFinite positiveScalarHaar4 := by
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  exact SigmaFinite.withDensity_of_ne_top' fun _=>ENNReal.ofReal_ne_top

/-- The shifted positive radial shell contributes exactly its logarithmic
length, independently of the nonzero Cartan coordinate. -/
theorem positiveScalarHaar4_shell (a b : ℝ) (ha : 0<a) (hb : a≤b) :
    positiveScalarHaar4 {r | r.val∈Icc a b}=ENNReal.ofReal (Real.log (b/a)) := by
  let e : PositiveScalar4→ℝ := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hm : Measurable (fun r : ℝ=>ENNReal.ofReal r⁻¹) := measurable_id.inv.ennreal_ofReal
  change positiveScalarHaar4 (e ⁻¹' Icc a b)=_
  unfold positiveScalarHaar4
  rw [withDensity_apply _ (he.measurable measurableSet_Icc)]
  have hres : Measure.map e (positiveScalarLebesgue4.restrict (e ⁻¹' Icc a b))=
      (volume:Measure ℝ).restrict (Icc a b) := by
    rw [←he.restrict_map,positiveScalarLebesgue4,he.map_comap,Subtype.range_coe,
      Measure.restrict_restrict measurableSet_Icc]
    have hh : Icc a b ⊆ PositiveScalar4 := fun x hx=>ha.trans_le hx.1
    rw [inter_eq_left.mpr hh]
  rw [←he.lintegral_map (μ:=positiveScalarLebesgue4.restrict (e ⁻¹' Icc a b)) (f:=fun r=>ENNReal.ofReal r⁻¹),hres]
  have hI : IntegrableOn (fun x : ℝ=>x⁻¹) (Icc a b) :=
    (continuous_id.continuousOn.inv₀ fun x hx=>(ha.trans_le hx.1).ne').integrableOn_compact isCompact_Icc
  rw [←ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx=>inv_nonneg.mpr (ha.trans_le hx.1).le),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hb,
    integral_inv (by rw [uIcc_of_le hb]; intro h; exact ha.not_ge h.1)]

theorem positiveScalarHaar4_scaledShell (a : ℝ) (ha : 0<a) :
    positiveScalarHaar4 {r | r.val*a∈Icc (1:ℝ) (Real.exp 1)}=1 := by
  have he : 1≤Real.exp 1 := by simpa using Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)
  have hs : {r : PositiveScalar4 | r.val*a∈Icc (1:ℝ) (Real.exp 1)}=
      {r : PositiveScalar4 | r.val∈Icc (1/a) (Real.exp 1/a)} := by
    ext r
    simp only [mem_setOf_eq,mem_Icc,div_le_iff₀ ha,le_div_iff₀ ha]
  rw [hs,positiveScalarHaar4_shell _ _ (div_pos zero_lt_one ha) (div_le_div_of_nonneg_right he ha.le)]
  rw [show Real.exp 1/a/(1/a)=Real.exp 1 by field_simp [ha.ne'],Real.log_exp,ENNReal.ofReal_one]

theorem positiveScalarHaar4_squaredShell (a : ℝ) (ha : 0<a) :
    positiveScalarHaar4 {r | r.val^2*a∈Icc (1:ℝ) (Real.exp 1)}=(2:ℝ≥0∞)⁻¹ := by
  let b := Real.sqrt a
  have hb : 0<b := Real.sqrt_pos.mpr ha
  have hb₂ : b^2=a := Real.sq_sqrt ha.le
  have he : 1≤Real.exp (1/2:ℝ) := by simpa using Real.exp_le_exp.mpr (by norm_num : (0:ℝ)≤1/2)
  have he₂ : (Real.exp (1/2:ℝ))^2=Real.exp 1 := by
    rw [pow_two,←Real.exp_add]; norm_num
  have hs : {r : PositiveScalar4 | r.val^2*a∈Icc (1:ℝ) (Real.exp 1)}=
      {r : PositiveScalar4 | r.val∈Icc (1/b) (Real.exp (1/2:ℝ)/b)} := by
    ext r
    simp only [mem_setOf_eq,mem_Icc,div_le_iff₀ hb,le_div_iff₀ hb]
    rw [←hb₂,←mul_pow,←he₂]
    have hr : 0≤r.val*b := (mul_pos r.property hb).le
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨by nlinarith [sq_nonneg (r.val*b-1)],
        (sq_le_sq₀ hr (Real.exp_pos _).le).mp h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨by nlinarith [sq_nonneg (r.val*b-1)],(sq_le_sq₀ hr (Real.exp_pos _).le).mpr h₂⟩
  rw [hs,positiveScalarHaar4_shell _ _ (div_pos zero_lt_one hb) (div_le_div_of_nonneg_right he hb.le)]
  rw [show Real.exp (1/2:ℝ)/b/(1/b)=Real.exp (1/2:ℝ) by field_simp [hb.ne'],Real.log_exp]
  rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num

def positivePairChart2 (a : positiveDiagonal 2) : PositiveScalar4×PositiveScalar4 :=
  (⟨a.val 0,a.property 0⟩,⟨a.val 1,a.property 1⟩)

theorem positivePairChart2_measurable : Measurable positivePairChart2 :=
  (((measurable_pi_apply 0).comp measurable_subtype_coe).subtype_mk).prodMk
    (((measurable_pi_apply 1).comp measurable_subtype_coe).subtype_mk)

theorem positivePairChart2_preserving : MeasurePreserving positivePairChart2 (positiveDiagonalLebesgue 2)
    (positiveScalarLebesgue4.prod positiveScalarLebesgue4) := by
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let e : PositiveScalar4×PositiveScalar4→ℝ×ℝ := Prod.map Subtype.val Subtype.val
  have he₁ := MeasurableEmbedding.subtype_coe (α:=ℝ) (measurableSet_Ioi (a:=(0:ℝ)))
  have he₂ := MeasurableEmbedding.subtype_coe (isOpen_positiveDiagonal 2).measurableSet
  have he := he₁.prodMap he₁
  have heq : e ∘ positivePairChart2 = (MeasurableEquiv.finTwoArrow (α:=ℝ)) ∘ Subtype.val := rfl
  refine ⟨positivePairChart2_measurable,?_⟩
  apply he.map_injective
  rw [Measure.map_map he.measurable positivePairChart2_measurable,heq,
    ←Measure.map_map (MeasurableEquiv.finTwoArrow (α:=ℝ)).measurable he₂.measurable]
  let : SigmaFinite ((volume:Measure (Fin 2→ℝ)).comap (Subtype.val : positiveDiagonal 2→Fin 2→ℝ)) :=
    positiveDiagonalLebesgue_sigmaFinite4 2
  have hs : (MeasurableEquiv.finTwoArrow (α:=ℝ)) ⁻¹' (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))=positiveDiagonal 2 := by
    ext a
    change (0<a 0 ∧ 0<a 1)↔∀ i,0<a i
    constructor
    · rintro ⟨h0,h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0,h 1⟩
  unfold positiveDiagonalLebesgue
  rw [he₂.map_comap,Subtype.range_coe,←hs,
    ←(MeasurableEquiv.finTwoArrow (α:=ℝ)).measurableEmbedding.restrict_map,
    (volume_preserving_finTwoArrow ℝ).map_eq]
  rw [←Measure.map_prod_map _ _ he₁.measurable he₁.measurable]
  simp only [positiveScalarLebesgue4,he₁.map_comap,Subtype.range_coe]
  exact (Measure.prod_restrict _ _).symm

end TruthMines.Results.GL4BeyondEndoscopy

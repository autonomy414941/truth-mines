/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ParabolicHaar

/-! # Genuine Haar from the parabolic coordinate density -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

local notation "Q" => normOneGL n K × Idele K × (Fin n→Adele K)

variable (μH : Measure (normOneGL n K)) (μA : Measure (Idele K))
variable [μH.IsHaarMeasure] [μA.IsHaarMeasure] [SigmaFinite μH] [SigmaFinite μA]

theorem isHaarMeasure_lineParabolicHaar (hn : 0<n) :
    IsHaarMeasure (lineParabolicHaar hn μH μA) := by
  let e := normOneParabolicIdeleHomeomorph (K:=K) hn
  let μV := dxVec (Fin n) K
  let : IsAddHaarMeasure μV := by unfold μV dxVec; infer_instance
  let : SigmaFinite μV := IsAddHaarMeasure.sigmaFinite μV
  let base := μH.prod (μA.prod μV)
  let : base.IsOpenPosMeasure := by unfold base; infer_instance
  let w : Q→ℝ≥0∞ := fun p=>lineHaarWeight n p.2.1
  have hw : Measurable w := (continuous_lineHaarWeight n).measurable.comp (measurable_fst.comp measurable_snd)
  let ν := lineParabolicHaar hn μH μA
  have he (S : Set (normOneParabolic n K)) (hS : MeasurableSet S) :
      ν S=(base.withDensity w) (e ⁻¹' S) :=
    Measure.map_apply e.continuous.measurable hS
  refine { toIsMulLeftInvariant := ?_, lt_top_of_isCompact := ?_, toIsOpenPosMeasure := ?_ }
  · intro C hC
    have hC' := e.isCompact_preimage.mpr hC
    have hb : Continuous (fun p : Q => (Idele.moduleCharacter p.2.1)^(n+1)) :=
      (Idele.continuous_moduleCharacter.comp (continuous_fst.comp continuous_snd)).pow _
    obtain ⟨B,hB⟩ := hC'.bddAbove_image hb.continuousOn
    rw [he C hC.measurableSet,withDensity_apply _ hC'.measurableSet]
    have hle (p : Q) (hp : p∈e ⁻¹' C) : w p ≤ ENNReal.ofReal B :=
      ENNReal.ofReal_le_ofReal (hB ⟨p,hp,rfl⟩)
    calc
      _ ≤ ∫⁻ p in e ⁻¹' C, ENNReal.ofReal B ∂base := setLIntegral_mono' hC'.measurableSet hle
      _ = ENNReal.ofReal B * base (e ⁻¹' C) := by simp
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC'.measure_lt_top
  · constructor
    intro p
    ext S hS
    let f : normOneParabolic n K→ℝ≥0∞ := S.indicator (fun _=>1)
    have hf : Measurable f := measurable_const.indicator hS
    calc
      _ = ∫⁻ x,f x ∂(lineParabolicHaar hn μH μA).map (p*·) := (lintegral_indicator_one hS).symm
      _ = ∫⁻ x,f (p*x) ∂lineParabolicHaar hn μH μA := lintegral_map hf (measurable_const_mul p)
      _ = ∫⁻ x,f x ∂lineParabolicHaar hn μH μA := lintegral_lineParabolicHaar_left μH μA hn p f hf
      _ = _ := lintegral_indicator_one hS
  · constructor
    intro S hS hne
    by_contra hnz
    have hpre : (e ⁻¹' S).Nonempty := hne.preimage e.surjective
    have ho : IsOpen (e ⁻¹' S) := hS.preimage e.continuous
    have hac : base ≪ base.withDensity w :=
      withDensity_absolutelyContinuous' hw.aemeasurable (ae_of_all _ (fun p=>lineHaarWeight_ne_zero n p.2.1))
    have hzero : (base.withDensity w) (e ⁻¹' S)=0 := by
      rw [← he S hS.measurableSet]
      exact hnz
    exact ho.measure_ne_zero base hpre (hac hzero)

omit [μH.IsHaarMeasure] [μA.IsHaarMeasure] in
/-- The coordinate weight is integrated over the genuine product Borel
set, with no extra modulus hidden in the quotient Haar. -/
theorem lineParabolicHaar_image_prod (hn : 0<n)
    (S : Set (normOneGL n K)) (T : Set (Idele K)) (U : Set (Fin n→Adele K))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hU : MeasurableSet U) :
    lineParabolicHaar hn μH μA (normOneParabolicIdeleHomeomorph hn '' (S×ˢ(T×ˢU))) =
      μH S * (∫⁻ a in T,lineHaarWeight n a ∂μA) * dxVec (Fin n) K U := by
  let : IsAddHaarMeasure (dxVec (Fin n) K) := by unfold dxVec; infer_instance
  let : SigmaFinite (dxVec (Fin n) K) := IsAddHaarMeasure.sigmaFinite _
  let e := normOneParabolicIdeleHomeomorph (K:=K) hn
  have hm : MeasurableSet (e '' (S×ˢ(T×ˢU))) :=
    e.toMeasurableEquiv.measurableSet_image.mpr (hS.prod (hT.prod hU))
  unfold lineParabolicHaar parabolicCoordinateMeasure
  rw [Measure.map_apply e.continuous.measurable hm,preimage_image_eq _ e.injective,
    withDensity_apply _ (hS.prod (hT.prod hU)),
    ← Measure.prod_restrict S (T×ˢU),
    ← Measure.prod_restrict T U]
  have hm₁ : Measurable (fun p : Q=>lineHaarWeight n p.2.1) :=
    (continuous_lineHaarWeight n).measurable.comp (measurable_fst.comp measurable_snd)
  have hm₂ : Measurable (fun p : Idele K×(Fin n→Adele K)=>lineHaarWeight n p.1) :=
    (continuous_lineHaarWeight n).measurable.comp measurable_fst
  rw [lintegral_prod _ hm₁.aemeasurable]
  have hi : (∫⁻ a : Idele K×(Fin n→Adele K),lineHaarWeight n a.1
      ∂(μA.restrict T).prod ((dxVec (Fin n) K).restrict U)) =
      (∫⁻ a in T,lineHaarWeight n a ∂μA)*dxVec (Fin n) K U := by
    rw [lintegral_prod _ hm₂.aemeasurable]
    simp_rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact lintegral_mul_const _ (continuous_lineHaarWeight n).measurable
  simp_rw [hi,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  ac_rfl

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.RankTwoRadialHaar4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanIwasawa4

/-! # Genuine GL4 radial and free coordinates with two independent GL2 blocks -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "G2" => Gn 2 ℝ
local notation "K4" => orthInGL 4
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Z" => M2×K4

def blockCrossHaar4 : Measure Z := (realMatrixMeasure 2).prod (realCompactHaar 4)

def twoBlockHaarMap4 (p : (G2×G2)×Z) : RealGL4 :=
    realBlockDiag4 p.1.1 p.1.2*realCrossUnipotent4 p.2.1*p.2.2.val

theorem measurable_twoBlockHaarMap4 : Measurable twoBlockHaarMap4 := by
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : SecondCountableTopology M2 := inferInstanceAs (SecondCountableTopology (Fin 2→Fin 2→ℝ))
  let : BorelSpace M2 := inferInstanceAs (BorelSpace (Fin 2→Fin 2→ℝ))
  exact (((realBlockDiag_continuous4.comp continuous_fst).mul
    (realCrossUnipotent_continuous4.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).measurable

theorem realGLHaar_twoBlockMeasure4 :
    realGLHaar 4=Measure.map twoBlockHaarMap4 (((realGLHaar 2).prod (realGLHaar 2)).prod blockCrossHaar4) := by
  let : LocallyCompactSpace M2 := inferInstanceAs (LocallyCompactSpace (Fin 2→Fin 2→ℝ))
  let : LocallyCompactSpace G2 := (realGL_chart 2).locallyCompactSpace
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : IsHaarMeasure (realGLHaar 2) := realGLHaar_isHaar 2
  let : SigmaFinite (realGLHaar 2) := inferInstance
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume:Measure (Fin 2→Fin 2→ℝ)))
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let : SigmaFinite blockCrossHaar4 := inferInstanceAs (SigmaFinite ((realMatrixMeasure 2).prod (realCompactHaar 4)))
  apply Measure.ext_of_lintegral
  intro F hF
  have hP : Measurable (fun p : (G2×G2)×Z=>F (twoBlockHaarMap4 p)) := hF.comp measurable_twoBlockHaarMap4
  rw [realGLHaar_twoBlock_lintegral4 F hF,lintegral_map hF measurable_twoBlockHaarMap4,
    lintegral_prod _ hP.aemeasurable,lintegral_prod _ hP.lintegral_prod_right'.aemeasurable]
  apply lintegral_congr
  intro g
  apply lintegral_congr
  intro h
  have h' : Measurable (fun p : Z=>F (twoBlockHaarMap4 ((g,h),p))) :=
    hP.comp (measurable_const.prodMk measurable_id)
  rw [blockCrossHaar4,lintegral_prod _ h'.aemeasurable]
  rfl

section Reorder

variable {A B C D E : Type*}
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]

/-- Reordering the two pairs of genuine radial and free variables. -/
def radialReorder4 : ((A×B)×(C×D))×E ≃ᵐ ((B×D)×E)×(A×C) :=
  let e₁ : (A×B)×(C×D) ≃ᵐ A×(B×(C×D)) := MeasurableEquiv.prodAssoc
  let e₂ : B×(C×D) ≃ᵐ C×(B×D) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc)
  let e₃ : A×(C×(B×D)) ≃ᵐ (B×D)×(A×C) :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  let e₄ : ((B×D)×(A×C))×E ≃ᵐ ((B×D)×E)×(A×C) :=
    MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl (B×D)).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
  ((e₁.trans (((MeasurableEquiv.refl A).prodCongr e₂).trans e₃)).prodCongr
    (MeasurableEquiv.refl E)).trans e₄

theorem radialReorder4_apply (p : ((A×B)×(C×D))×E) :
    radialReorder4 p=(((p.1.1.2,p.1.2.2),p.2),(p.1.1.1,p.1.2.1)) := rfl

theorem radialReorder4_symm_apply (p : ((B×D)×E)×(A×C)) :
    radialReorder4.symm p=(((p.2.1,p.1.1.1),(p.2.2,p.1.1.2)),p.1.2) := rfl

theorem radialReorder4_preserving
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) (e : Measure E)
    [SigmaFinite a] [SigmaFinite b] [SigmaFinite c] [SigmaFinite d] [SigmaFinite e] :
    MeasurePreserving radialReorder4 (((a.prod b).prod (c.prod d)).prod e)
      (((b.prod d).prod e).prod (a.prod c)) := by
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl D)).trans MeasurableEquiv.prodAssoc)
        : B×(C×D) ≃ᵐ C×(B×D)) (b.prod (c.prod d)) (c.prod (b.prod d)) :=
    (((measurePreserving_prodAssoc c b d).comp
      ((measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d))).comp
        (measurePreserving_prodAssoc b c d).symm)
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
        : A×(C×(B×D)) ≃ᵐ (B×D)×(A×C))
      (a.prod (c.prod (b.prod d))) ((b.prod d).prod (a.prod c)) :=
    (measurePreserving_swap (μ:=a.prod c) (ν:=b.prod d)).comp (measurePreserving_prodAssoc a c (b.prod d)).symm
  have h₄ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.trans
        (((MeasurableEquiv.refl (B×D)).prodCongr MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)
        : ((B×D)×(A×C))×E ≃ᵐ ((B×D)×E)×(A×C))
      (((b.prod d).prod (a.prod c)).prod e) (((b.prod d).prod e).prod (a.prod c)) :=
    ((measurePreserving_prodAssoc (b.prod d) e (a.prod c)).symm.comp
      ((MeasurePreserving.id (b.prod d)).prod (measurePreserving_swap (μ:=a.prod c) (ν:=e)))).comp
        (measurePreserving_prodAssoc (b.prod d) (a.prod c) e)
  exact h₄.comp ((h₃.comp (((MeasurePreserving.id a).prod h₂).comp
    (measurePreserving_prodAssoc a b (c.prod d)))).prod (MeasurePreserving.id e))

end Reorder

section Blocks

variable {R₁ Y₁ R₂ Y₂ : Type*}
  [MeasurableSpace R₁] [MeasurableSpace Y₁] [MeasurableSpace R₂] [MeasurableSpace Y₂]

/-- Actual weighted ambient Haar disintegration after both rank-two
radial decompositions. No quotient measure is replaced by a proxy. -/
theorem realGLWeighted_blockRadial4
    (ρ₁ : Measure R₁) (ν₁ : Measure Y₁) (ρ₂ : Measure R₂) (ν₂ : Measure Y₂)
    [SigmaFinite ρ₁] [SigmaFinite ν₁] [SigmaFinite ρ₂] [SigmaFinite ν₂]
    (r₁ : R₁→G2) (s₁ : Y₁→G2) (r₂ : R₂→G2) (s₂ : Y₂→G2)
    (hr₁ : Measurable r₁) (hs₁ : Measurable s₁) (hr₂ : Measurable r₂) (hs₂ : Measurable s₂)
    (h₁ : realGLHaar 2=(4:ℝ≥0∞) • Measure.map (fun p : R₁×Y₁=>r₁ p.1*s₁ p.2) (ρ₁.prod ν₁))
    (h₂ : realGLHaar 2=(4:ℝ≥0∞) • Measure.map (fun p : R₂×Y₂=>r₂ p.1*s₂ p.2) (ρ₂.prod ν₂))
    (F : RealGL4→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ g,F g ∂realGLWeighted 4)=(ENNReal.ofReal (2*Real.pi^4)*16)*
      (∫⁻ y : (Y₁×Y₂)×Z,∫⁻ r : R₁×R₂,
        F (realBlockDiag4 (r₁ r.1) (r₂ r.2)*
          (realBlockDiag4 (s₁ y.1.1) (s₂ y.1.2)*realCrossUnipotent4 y.2.1*y.2.2.val))
        ∂ρ₁.prod ρ₂ ∂(ν₁.prod ν₂).prod blockCrossHaar4) := by
  let : IsProbabilityMeasure (realCompactHaar 4) := realCompactHaar_isProbability 4
  let : SigmaFinite (realMatrixMeasure 2) := inferInstanceAs (SigmaFinite (volume:Measure (Fin 2→Fin 2→ℝ)))
  let : SigmaFinite blockCrossHaar4 := inferInstanceAs
    (SigmaFinite ((realMatrixMeasure 2).prod (realCompactHaar 4)))
  let : SecondCountableTopology G2 := generalLinearGroup_secondCountable 2
  let : MeasurableMul₂ G2 := ⟨continuous_mul.measurable⟩
  let T₁ (p : R₁×Y₁) := r₁ p.1*s₁ p.2
  let T₂ (p : R₂×Y₂) := r₂ p.1*s₂ p.2
  have hT₁ : Measurable T₁ := (hr₁.comp measurable_fst).mul (hs₁.comp measurable_snd)
  have hT₂ : Measurable T₂ := (hr₂.comp measurable_fst).mul (hs₂.comp measurable_snd)
  -- The two copies of GL2 use the same ambient Haar; rewrite the two
  -- factors separately rather than changing one occurrence twice.
  have hprod : (realGLHaar 2).prod (realGLHaar 2)=
      (16:ℝ≥0∞) • Measure.map (Prod.map T₁ T₂) ((ρ₁.prod ν₁).prod (ρ₂.prod ν₂)) := by
    calc
      _ = ((4:ℝ≥0∞) • Measure.map T₁ (ρ₁.prod ν₁)).prod
          ((4:ℝ≥0∞) • Measure.map T₂ (ρ₂.prod ν₂)) := congrArg₂ Measure.prod h₁ h₂
      _ = _ := by rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
          Measure.map_prod_map _ _ hT₁ hT₂]; norm_num
  let W := Prod.map (Prod.map T₁ T₂) (id:Z→Z)
  let H := F ∘ twoBlockHaarMap4 ∘ W
  have hW : Measurable W := (hT₁.prodMap hT₂).prodMap measurable_id
  have hH : Measurable H := (hF.comp measurable_twoBlockHaarMap4).comp hW
  have hmap : (Measure.map (Prod.map T₁ T₂) ((ρ₁.prod ν₁).prod (ρ₂.prod ν₂))).prod blockCrossHaar4 =
      Measure.map W (((ρ₁.prod ν₁).prod (ρ₂.prod ν₂)).prod blockCrossHaar4) := by
    simpa only [Measure.map_id,W] using Measure.map_prod_map ((ρ₁.prod ν₁).prod (ρ₂.prod ν₂))
      blockCrossHaar4 (hT₁.prodMap hT₂) (measurable_id : Measurable (id:Z→Z))
  rw [realGLWeighted4_exact_Haar,realGLHaar_twoBlockMeasure4,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hF measurable_twoBlockHaarMap4,hprod,Measure.prod_smul_left,
    hmap,lintegral_smul_measure,smul_eq_mul]
  have he : (∫⁻ p,F (twoBlockHaarMap4 p) ∂Measure.map W (((ρ₁.prod ν₁).prod (ρ₂.prod ν₂)).prod blockCrossHaar4))=
      ∫⁻ p,H p ∂(((ρ₁.prod ν₁).prod (ρ₂.prod ν₂)).prod blockCrossHaar4) :=
    lintegral_map (hF.comp measurable_twoBlockHaarMap4) hW
  rw [he,←mul_assoc]
  congr 1
  let e := (radialReorder4 : ((R₁×Y₁)×(R₂×Y₂))×Z ≃ᵐ ((Y₁×Y₂)×Z)×(R₁×R₂))
  have hm := radialReorder4_preserving ρ₁ ν₁ ρ₂ ν₂ blockCrossHaar4
  rw [←hm.symm.lintegral_comp hH]
  have hQ : Measurable (fun p : ((Y₁×Y₂)×Z)×(R₁×R₂)=>H (e.symm p)) := hH.comp e.symm.measurable
  change (∫⁻ p,H (e.symm p) ∂(((ν₁.prod ν₂).prod blockCrossHaar4).prod (ρ₁.prod ρ₂)))=_
  rw [lintegral_prod _ hQ.aemeasurable]
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro r
  change F (realBlockDiag4 (r₁ r.1*s₁ y.1.1) (r₂ r.2*s₂ y.1.2)*realCrossUnipotent4 y.2.1*y.2.2.val)=_
  rw [←realBlockDiag4_mul]
  simp only [mul_assoc]

end Blocks
end TruthMines.Results.GL4BeyondEndoscopy

-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.CyclicOrbitalCharts4
public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanIwasawa4

/-! # Conjugation invariance of the true normalized orbit measure

This is the actual Weil quotient measure transported to companion
matrices and multiplied by the discriminant factor. In particular the
choice of a nonzero cyclic reference vector can be changed without any
change of measure. -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V3" => Fin 3→ℝ
local notation "U4" => Fin 3→Fin 4→ℝ

theorem realQuotientMeasureAbelian4_rightTranslation (H : Subgroup RealGL4) (hH : IsClosed (H:Set RealGL4))
    (hComm : ∀ a b : H,a*b=b*a) (B : Set H) (V : ℝ) (g : RealGL4) :
    Measure.map (g⁻¹ • ·) (realQuotientMeasureAbelian4 H hH hComm B V)=realQuotientMeasureAbelian4 H hH hComm B V := by
  let : LocallyCompactSpace M4 := inferInstanceAs (LocallyCompactSpace (Fin 4→Fin 4→ℝ))
  let : LocallyCompactSpace RealGL4 := (realGL_chart 4).locallyCompactSpace
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : SecondCountableTopology H := (Topology.IsInducing.subtypeVal : Topology.IsInducing (Subtype.val : H→RealGL4)).secondCountableTopology
  let : BorelSpace H := Subtype.borelSpace _
  let : IsHaarMeasure (realGLWeighted 4) := realGLWeighted4_isHaar
  let : IsMulRightInvariant (realGLWeighted 4) := by
    rw [realGLWeighted4_exact_Haar]
    let : IsMulRightInvariant (realGLHaar 4) := realGLHaar_rightInvariant 4
    infer_instance
  let μ₀ : Measure H := Measure.haar
  let c := Place.positiveOrOne (V*(μ₀.real B)⁻¹)
  let η := ENNReal.ofReal c • μ₀
  let : IsHaarMeasure η := Measure.IsHaarMeasure.smul μ₀ (ENNReal.ofReal_pos.mpr (Place.positiveOrOne_pos _)).ne' ENNReal.ofReal_ne_top
  let : IsMulRightInvariant η := ⟨fun u=>by
    have hL : Measure.map (u*·) η=η := map_mul_left_eq_self η u
    rwa [show (·*u : H→H)=(u*·) from funext fun a=>hComm a u]⟩
  change Measure.map (g⁻¹ • ·) (quotientMeasureLCSC H (realGLWeighted 4) η hH)=_
  change _=quotientMeasureLCSC H (realGLWeighted 4) η hH
  exact TruthMines.Core.MeasureTheory.CompactOpenWeil.rightTranslation_of_weil_leftAverage (realGLWeighted 4) η _
    (fun hf=>lintegral_quotientMeasureLCSC H (realGLWeighted 4) η hH hf)
    (fun ξ hξ=>quotientMeasureLCSC_unique H (realGLWeighted 4) η hH ξ hξ) g

def abelianOrbitMap4 (H : Subgroup RealGL4) (hComm : ∀ a b : H,a*b=b*a) (t : H) : RealGL4 ⧸ H→RealGL4 :=
  descend H (fun g=>g⁻¹*t.val*g) (fun u g=>by
    have hu : u.val*t.val=t.val*u.val := congrArg Subtype.val (hComm u t)
    calc _=g⁻¹*(u.val⁻¹*(u.val*t.val))*g := by rw [hu]; group
      _=_ := by group)

theorem abelianOrbitMap4_measurable (H : Subgroup RealGL4) (hComm : ∀ a b : H,a*b=b*a) (t : H) :
    Measurable (abelianOrbitMap4 H hComm t) := measurable_descend H
      ((continuous_inv.mul continuous_const).mul continuous_id).measurable _

theorem abelianOrbitMap4_action (H : Subgroup RealGL4) (hComm : ∀ a b : H,a*b=b*a) (t : H)
    (g : RealGL4) (q : RealGL4 ⧸ H) :
    abelianOrbitMap4 H hComm t (g⁻¹ • q)=g⁻¹*abelianOrbitMap4 H hComm t q*g := by
  let u := q.out⁻¹
  have hq : inverseCoset H u=q := inverseCoset_out_inv H q
  rw [←hq,←inverseCoset_mul H u g]
  simp only [abelianOrbitMap4,descend_inverseCoset]
  group

theorem map_abelianOrbitMeasure4_conj (H : Subgroup RealGL4) (hH : IsClosed (H:Set RealGL4))
    (hComm : ∀ a b : H,a*b=b*a) (B : Set H) (V : ℝ) (t : H) (g : RealGL4) :
    Measure.map (fun A : RealGL4=>g⁻¹*A*g)
      (Measure.map (abelianOrbitMap4 H hComm t) (realQuotientMeasureAbelian4 H hH hComm B V))=
        Measure.map (abelianOrbitMap4 H hComm t) (realQuotientMeasureAbelian4 H hH hComm B V) := by
  let F := abelianOrbitMap4 H hComm t
  have hF : Measurable F := abelianOrbitMap4_measurable H hComm t
  have hG : Measurable (fun A : RealGL4=>g⁻¹*A*g) := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hT : Measurable (fun q : RealGL4 ⧸ H=>g⁻¹ • q) :=
    QuotientGroup.measurable_from_quotient.mpr (by
      change Measurable (fun u : RealGL4=>(QuotientGroup.mk (g⁻¹*u):RealGL4 ⧸ H))
      exact QuotientGroup.measurable_coe.comp (measurable_const_mul _))
  rw [Measure.map_map hG hF]
  have he : (fun A : RealGL4=>g⁻¹*A*g) ∘ F=F ∘ (fun q : RealGL4 ⧸ H=>g⁻¹ • q) := by
    funext q
    exact (abelianOrbitMap4_action H hComm t g q).symm
  rw [he,←Measure.map_map hF hT,realQuotientMeasureAbelian4_rightTranslation H hH hComm B V g]

def companionOrbitMeasure4 (b : V3) (c : ℝ) (hc : c≠0) : Measure RealGL4 :=
  frameHaarMeasure4.map (companionFrameOrbit4 b c hc)

theorem measurable_companionFrameOrbit4 (b : V3) (c : ℝ) (hc : c≠0) : Measurable (companionFrameOrbit4 b c hc) := by
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  have hP : Measurable (fun u : U4=>unitsOfMatrix4 (freeFrame4 u)) := measurable_unitsOfMatrix4.comp continuous_freeFrame4.measurable
  exact (hP.mul measurable_const).mul hP.inv

private theorem companionOrbitMeasure4_transport (H : Subgroup RealGL4) (t : H)
    (hComm : ∀ a b : H,a*b=b*a) (S : RealGL4) (b : V3) (c : ℝ) (hc : c≠0)
    (hD : quarticDiscPoly b c≠0)
    (hS : S.val*companionMatrix4 (quarticCompanionCoeff4 b c)=t.val.val*S.val)
    (μ : Measure (RealGL4 ⧸ H))
    (hμ : μ=ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)⁻¹ • frameHaarMeasure4.map
      (fun u=>inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹))) :
    companionOrbitMeasure4 b c hc=ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|) •
      Measure.map (abelianOrbitMap4 H hComm t) μ := by
  let F := abelianOrbitMap4 H hComm t
  let d := ENNReal.ofReal (Real.sqrt |quarticDiscPoly b c|)
  have hd : d≠0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hD))).ne'
  have hF : Measurable F := abelianOrbitMap4_measurable H hComm t
  have hT : Measurable (fun u : U4=>inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹)) := measurable_freeFrameCoset4 H S
  have hSC : S*quarticCompanionGL4 b c hc=t.val*S := Units.ext hS
  have hconj : S⁻¹*t.val*S=quarticCompanionGL4 b c hc := by
    calc _=S⁻¹*(t.val*S) := by group
      _=S⁻¹*(S*quarticCompanionGL4 b c hc) := by rw [hSC]
      _=_ := by group
  change _=d • Measure.map F μ
  have hμ' : μ=d⁻¹ • frameHaarMeasure4.map (fun u=>inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹)) := by
    simpa only [d, ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.mpr (abs_pos.mpr hD))] using hμ
  rw [hμ',Measure.map_smul _ hF.aemeasurable,smul_smul,ENNReal.mul_inv_cancel hd ENNReal.ofReal_ne_top,one_smul,Measure.map_map hF hT]
  unfold companionOrbitMeasure4
  congr 1
  funext u
  symm
  change F (inverseCoset H (S*(unitsOfMatrix4 (freeFrame4 u))⁻¹))=_
  simp only [F,abelianOrbitMap4,descend_inverseCoset]
  let P := unitsOfMatrix4 (freeFrame4 u)
  change (S*P⁻¹)⁻¹*t.val*(S*P⁻¹)=P*quarticCompanionGL4 b c hc*P⁻¹
  calc _=P*(S⁻¹*t.val*S)*P⁻¹ := by group
    _=_ := by rw [hconj]

/-- Actual conjugation preserves the universal normalized companion
orbit measure for all regular characteristic coefficients. -/
theorem companionOrbitMeasure4_conj (b : V3) (c : ℝ) (hc : c≠0) (hD : quarticDiscPoly b c≠0)
    (g : RealGL4) : Measure.map (fun A : RealGL4=>g⁻¹*A*g) (companionOrbitMeasure4 b c hc)=companionOrbitMeasure4 b c hc := by
  have hg : Measurable (fun A : RealGL4=>g⁻¹*A*g) := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  obtain ⟨_,hex,_,_,_⟩ := clause3_quarticSignature_partition (fun _=>0) b c hD hc
  rcases hex with ⟨_,⟨_,u,rfl⟩,ht⟩|⟨_,⟨_,⟨v,w,z⟩,rfl⟩,ht⟩|⟨_,⟨_,⟨z,w⟩,rfl⟩,ht⟩
  · let h := splitEvaluation_data4 u b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (splitEvaluation4 (fun i=>(u i:ℝ))) h.1
    let t : splitTorus4 := ⟨splitTorusHom4 u,⟨u,rfl⟩⟩
    rw [companionOrbitMeasure4_transport splitTorus4 t splitTorus_comm4 S b c hc hD h.2.1 _
      (splitTorusQuotientMeasure4_eq_frameMeasure u b c hD ht)]
    rw [Measure.map_smul _ hg.aemeasurable]
    change _ • Measure.map (fun A : RealGL4=>g⁻¹*A*g) (Measure.map (abelianOrbitMap4 splitTorus4 splitTorus_comm4 t)
      (realQuotientMeasureAbelian4 splitTorus4 isClosed_splitTorus4 splitTorus_comm4 splitShell4 _))=_
    rw [map_abelianOrbitMeasure4_conj]
    rfl
  · let h := mixedEvaluation_data4 v.val w.val z.val b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (mixedEvaluation4 v.val w.val z.val) h.1
    let t : mixedTorus4 := ⟨mixedTorusHom4 (v,w,z),⟨(v,w,z),rfl⟩⟩
    rw [companionOrbitMeasure4_transport mixedTorus4 t mixedTorus_comm4 S b c hc hD h.2.1 _
      (mixedTorusQuotientMeasure4_eq_frameMeasure v w z b c hD ht),Measure.map_smul _ hg.aemeasurable]
    change _ • Measure.map (fun A : RealGL4=>g⁻¹*A*g) (Measure.map (abelianOrbitMap4 mixedTorus4 mixedTorus_comm4 t)
      (realQuotientMeasureAbelian4 mixedTorus4 isClosed_mixedTorus4 mixedTorus_comm4 mixedShell4 _))=_
    rw [map_abelianOrbitMeasure4_conj]
    rfl
  · let h := ellipticEvaluation_data4 z.val w.val b c ht hD
    let S := Matrix.GeneralLinearGroup.mkOfDetNeZero (ellipticEvaluation4 z.val w.val) h.1
    let t : ellipticTorus4 := ⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩
    rw [companionOrbitMeasure4_transport ellipticTorus4 t ellipticTorus_comm4 S b c hc hD h.2.1 _
      (ellipticTorusQuotientMeasure4_eq_frameMeasure z w b c hD ht),Measure.map_smul _ hg.aemeasurable]
    change _ • Measure.map (fun A : RealGL4=>g⁻¹*A*g) (Measure.map (abelianOrbitMap4 ellipticTorus4 ellipticTorus_comm4 t)
      (realQuotientMeasureAbelian4 ellipticTorus4 isClosed_ellipticTorus4 ellipticTorus_comm4 ellipticShell4 _))=_
    rw [map_abelianOrbitMeasure4_conj]
    rfl

end TruthMines.Results.GL4BeyondEndoscopy

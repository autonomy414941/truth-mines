/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.OrbitCoordinates

/-!
# The simultaneous norm and transverse Haar chart

The centralizer's Haar normalization cancels with the quotient
stabilizer mass. The degree-power Jacobian cancels the corresponding
factor in the twisted discriminant, leaving the ordinary discriminant.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal Classical

open TruthMines.Core.MeasureTheory.NonarchimedeanHaar

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {k A B V W : Type*} [NontriviallyNormedField k]
variable [NormedRing A] [NormedAlgebra k A] [CompleteSpace A]
variable [NormedRing B] [NormedAlgebra k B] [CompleteSpace B]
variable [NormedAddCommGroup V] [NormedSpace k V] [IsUltrametricDist V]
variable [NormedAddCommGroup W] [NormedSpace k W]
variable [IsUltrametricDist (V×W)] [CompleteSpace V] [CompleteSpace W]
variable [ProperSpace V] [ProperSpace W] [SecondCountableTopology V] [SecondCountableTopology W]
variable [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W]
variable [MeasurableSpace Aˣ] [BorelSpace Aˣ] [SecondCountableTopology Aˣ]
variable [MeasurableSpace Bˣ] [BorelSpace Bˣ] [SecondCountableTopology Bˣ]

/-- The normalized small stabilizer mass equals the torus unit-ball mass
when the actual subgroup identification has adapted coordinates. -/
theorem stabilizerMass_eq_unitBall (e : (V×W)≃L[k] B) (et : V≃L[k] A)
    (H : Subgroup Bˣ) (θ : Aˣ≃ₜ* H) (hθ : ∀ a : Aˣ, unitCoord e (θ a).val=(unitCoord et a,0))
    {r : ℝ} (h : SmallUnitBallData e r) (ht : SmallUnitBallData et r)
    (τ : Measure Aˣ) :
    (τ.map θ) (compactStabilizer H (coordinateUnitBall e h) 1) =
      τ (coordinateUnitBall et ht : Set Aˣ) := by
  rw [Measure.map_apply (show Measurable (θ : Aˣ→H) from θ.continuous.measurable)
    ((isOpen_compactStabilizer (H:=H) 1 (isOpen_coordinateUnitBall e h)).measurableSet)]
  congr 1
  ext a
  change (1:Bˣ)⁻¹*(θ a).val*1∈coordinateUnitBall e h ↔ a∈coordinateUnitBall et ht
  simp only [inv_one,one_mul,mul_one]
  change unitCoord e (θ a).val∈closedBall 0 r ↔ unitCoord et a∈closedBall 0 r
  rw [hθ,show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
  simp [h.pos.le]

/-- The exact multiplication of the two local chart densities. The
stabilizer normalization and first-factor mass cancel algebraically. -/
private theorem multiplyDensities (g t b : ℝ≥0∞) (J D : ℝ≥0∞)
    (ht : t≠0) (ht' : t≠∞) (hb : b≠0) (hb' : b≠∞) :
    D*((t/b*J)*(t⁻¹*g*b))=g*(J*D) := by
  calc
    _ = g*(J*D)*(t*t⁻¹)*(b⁻¹*b) := by rw [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel ht ht',ENNReal.inv_mul_cancel hb hb',mul_one,mul_one]

/-- The actual local Haar formula before choosing any global cover.
The two analytic coordinate changes have their exact linear Jacobians;
multiplication of their densities leaves the ordinary discriminant. -/
theorem localHaarAssembly (e : (V×W)≃L[k] B) (et : V≃L[k] A)
    (H : Subgroup Bˣ) (hclosed : IsClosed (H : Set Bˣ))
    {r R : ℝ} (h : SmallUnitBallData e r) (hR : SmallUnitBallData e R) (hrR : r≤R)
    (ht : SmallUnitBallData et r)
    (hH : ∀ g : Bˣ, g∈coordinateUnitBall e h → (g∈H ↔ (unitCoord e g).2=0))
    (μ : Measure Bˣ) [μ.IsHaarMeasure] [SigmaFinite μ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η]
    (τ : Measure Aˣ) [τ.IsHaarMeasure]
    (ν : Measure V) [ν.IsAddHaarMeasure] (ω : Measure W) [ω.IsAddHaarMeasure]
    (hMass : η (compactStabilizer H (coordinateUnitBall e h) 1)=τ (coordinateUnitBall et ht : Set Aˣ))
    (P : V→V) (O : V×W→V×W) (J D : ℝ≥0∞)
    (hJ : J≠0) (hJ' : J≠∞) (hD : D≠0) (hD' : D≠∞)
    (hP : ContinuousOn P (closedBall 0 r)) (hPo : IsOpen (P '' closedBall 0 r))
    (hPs : P '' closedBall 0 r⊆closedBall 0 r)
    (hPjac : (ν.restrict (closedBall 0 r)).map P=J⁻¹ • ν.restrict (P '' closedBall 0 r))
    (hO : ContinuousOn O (closedBall 0 r)) (hOo : IsOpen (O '' closedBall 0 r))
    (hOs : O '' closedBall 0 r⊆closedBall 0 R)
    (hOjac : ((ν.prod ω).restrict (closedBall 0 r)).map O=(J*D)⁻¹ • (ν.prod ω).restrict (O '' closedBall 0 r))
    (L : Aˣ × (Bˣ⧸H) → Bˣ) (hL : Measurable L)
    (hEq : ∀ p∈closedBall 0 r, L (coordUnit et (P p.1),quotientCoord e H (-p.2))=coordUnit e (O p)) :
    μ.restrict (coordUnit e '' (O '' closedBall 0 r)) =
      D • ((τ.restrict (coordUnit et '' (P '' closedBall 0 r))).prod
        ((quotientMeasure H (coordinateUnitBall e h) μ η).restrict
          (inverseCoset H '' (coordinateUnitBall e h : Set Bˣ)))).map L := by
  let K := coordinateUnitBall e h
  let B₁ := closedBall (0:V) r
  let B₂ := closedBall (0:W) r
  let B₀ := closedBall (0:V×W) r
  let m := ν.prod ω
  let c := μ (K:Set Bˣ)/m B₀
  let t := τ (coordinateUnitBall et ht : Set Aˣ)
  let q := quotientCoord e H
  let p := coordUnit et ∘ P
  have hB : B₀=B₁×ˢB₂ := (closedBall_prod_same (0:V) (0:W) r).symm
  have hPmap := map_unitJacobian et ht τ ν hJ hJ' hP hPo hPs hPjac
  have hQmap := map_quotientCoord_restrict e H hclosed h hH μ η ν ω
  rw [hMass] at hQmap
  have hOmap := map_unitJacobian e hR μ m (mul_ne_zero hJ hD) (ENNReal.mul_lt_top hJ'.lt_top hD'.lt_top).ne
    hO hOo hOs hOjac
  rw [← smallUnitDensity_eq e h hR hrR μ m] at hOmap
  have hneg : (ω.restrict B₂).map Neg.neg = ω.restrict B₂ := by
    have hh : Neg.neg ⁻¹' B₂=B₂ := by
      ext y; simp [B₂,mem_closedBall,dist_zero_right,norm_neg]
    calc
      _ = (ω.restrict (Neg.neg ⁻¹' B₂)).map Neg.neg := by rw [hh]
      _ = (ω.map Neg.neg).restrict B₂ := (Measure.restrict_map measurable_neg isClosed_closedBall.measurableSet).symm
      _ = _ := by rw [(Measure.measurePreserving_neg ω).map_eq]
  have hQ' : (ω.restrict B₂).map q = (ω.restrict B₂).map (q ∘ Neg.neg) := by
    rw [← Measure.map_map (measurable_quotientCoord e H) measurable_neg,hneg]
  rw [hQ'] at hQmap
  have hp : AEMeasurable p (ν.restrict B₁) :=
    (measurable_coordUnit et).comp_aemeasurable (hP.aemeasurable isClosed_closedBall.measurableSet)
  have hq : Measurable (q ∘ Neg.neg) := (measurable_quotientCoord e H).comp measurable_neg
  have hpair : AEMeasurable (Prod.map p (q ∘ Neg.neg))
      ((ν.restrict B₁).prod (ω.restrict B₂)) :=
    (hp.comp_quasiMeasurePreserving quasiMeasurePreserving_fst).prodMk
      (hq.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd)
  have hcomp : (L ∘ Prod.map p (q ∘ Neg.neg)) =ᵐ[m.restrict B₀] coordUnit e ∘ O := by
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    exact hEq x hx
  have hpos : t≠0 := (isOpen_coordinateUnitBall et ht).measure_ne_zero τ ⟨1,(coordinateUnitBall et ht).one_mem⟩
  have hfin : t≠∞ := (isCompact_coordinateUnitBall et ht).measure_ne_top
  have hν : ν B₁≠0 := (IsUltrametricDist.isOpen_closedBall (0:V) h.pos.ne').measure_ne_zero ν
    ⟨0,mem_closedBall_self h.pos.le⟩
  have hν' : ν B₁≠∞ := (isCompact_closedBall _ _).measure_ne_top
  rw [hOmap,hPmap,hQmap,Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    Measure.map_prod_map_of_aemeasurable _ _ hp hq.aemeasurable,Measure.map_smul _ hL.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable hL.aemeasurable hpair,Measure.prod_restrict,← hB,
    Measure.map_congr hcomp,smul_smul]
  congr 1
  exact (multiplyDensities c t (ν B₁) J D hpos hfin hν hν').symm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

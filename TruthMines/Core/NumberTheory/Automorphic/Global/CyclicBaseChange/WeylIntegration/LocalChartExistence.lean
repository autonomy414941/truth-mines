/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.NonarchimedeanHaar.ChartTopology
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.LocalHaarAssembly

@[expose] public section
noncomputable section

open Set Metric MeasureTheory MeasureTheory.Measure
open TruthMines.Core.MeasureTheory.CompactOpenWeil
open TruthMines.Core.MeasureTheory.InverseCoset
open scoped ENNReal Classical Topology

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

/-- Local simultaneous Haar charts exist on an arbitrarily small
neighborhood compatible with a chosen analytic norm section. -/
theorem exists_localHaarChart (e : (V×W)≃L[k] B) (et : V≃L[k] A)
    (H K₀ : Subgroup Bˣ) [BorelSpace (Bˣ⧸H)] [SecondCountableTopology (Bˣ⧸H)] (hclosed : IsClosed (H : Set Bˣ))
    (hKo : IsOpen (K₀ : Set Bˣ)) (hKc : IsCompact (K₀ : Set Bˣ))
    (θ : Aˣ≃ₜ* H) (hθ : ∀ a : Aˣ, unitCoord e (θ a).val=(unitCoord et a,0))
    (hH : ∀ g : Bˣ, g∈H ↔ (unitCoord e g).2=0)
    (μ : Measure Bˣ) [μ.IsHaarMeasure] [SigmaFinite μ]
    (τ : Measure Aˣ) [τ.IsHaarMeasure] [SigmaFinite τ]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant] [SigmaFinite η] (hη : η=τ.map θ)
    (ν : Measure V) [ν.IsAddHaarMeasure] (ω : Measure W) [ω.IsAddHaarMeasure]
    (P : V→V) (O : V×W→V×W) (J D : ℝ≥0∞) (hJ : J≠0) (hJ' : J≠∞) (hD : D≠0) (hD' : D≠∞)
    (hP0 : P 0=0) (hO0 : O 0=0) (hOcont : ContinuousAt O 0)
    (hPres : ∀ r, SmallUnitBallData et r → P '' closedBall 0 r⊆closedBall 0 r)
    (hPc : ∃ R>0, ∀ r, 0<r → r≤R → IsOpen (P '' closedBall 0 r) ∧
      InjOn P (closedBall 0 r) ∧ ContinuousOn P (closedBall 0 r) ∧
      (ν.restrict (closedBall 0 r)).map P=J⁻¹ • ν.restrict (P '' closedBall 0 r))
    (hOc : ∃ R>0, ∀ r, 0<r → r≤R → IsOpen (O '' closedBall 0 r) ∧
      InjOn O (closedBall 0 r) ∧ ContinuousOn O (closedBall 0 r) ∧
      ((ν.prod ω).restrict (closedBall 0 r)).map O=(J*D)⁻¹ • (ν.prod ω).restrict (O '' closedBall 0 r))
    (S : Set Aˣ) (hS : IsOpen S) (hS₁ : 1∈S)
    (L : Aˣ × (Bˣ⧸H)→Bˣ)
    (hEq : ∀ r (_h : SmallUnitBallData e r) (_ht : SmallUnitBallData et r)
      (p : V×W), p∈closedBall 0 r → coordUnit et p.1∈S →
      L (coordUnit et (P p.1),quotientCoord e H (-p.2))=coordUnit e (O p)) :
    ∃ U : Set (Aˣ × (Bˣ⧸H)), IsOpen U ∧ (1,inverseCoset H 1)∈U ∧
      ∃ Y : Set Bˣ, IsOpen Y ∧ 1∈Y ∧
        ∃ c : U≃ₜ Y, (∀ x : U, (c x).val=L x.val) ∧
          μ.restrict Y = D • (((τ.prod (quotientMeasure H K₀ μ η)).restrict U).map L) := by
  let : IsClosed (H : Set Bˣ) := hclosed
  let : SFinite (quotientMeasure H K₀ μ η) := by unfold quotientMeasure; infer_instance
  obtain ⟨R,hR,_,hRe⟩ := smallUnitBallData_exists e 1 zero_lt_one
  obtain ⟨T,hT,_,hTe⟩ := smallUnitBallData_exists et 1 zero_lt_one
  obtain ⟨Pmax,hPmax,hP⟩ := hPc
  obtain ⟨Omax,hOmax,hO⟩ := hOc
  have hunit0 (x : V) : coordUnit et (0:V)=1 :=
    unitCoord_injective et (by rw [unitCoord_coordUnit et hTe (mem_closedBall_self hT.le)]; simp [unitCoord])
  have hunitcont : ContinuousAt (coordUnit et) 0 :=
    (continuousOn_coordUnit_ball et hTe).continuousAt
      ((IsUltrametricDist.isOpen_closedBall _ hT.ne').mem_nhds (mem_closedBall_self hT.le))
  obtain ⟨s,hs,hsubS⟩ := Metric.mem_nhds_iff.mp (hunitcont.preimage_mem_nhds
    (hS.mem_nhds (by rwa [hunit0 0])))
  obtain ⟨o,ho,hsubO⟩ := Metric.mem_nhds_iff.mp (hOcont.preimage_mem_nhds
    (isOpen_ball.mem_nhds (by rw [hO0]; exact mem_ball_self hR) : ball (0:V×W) R ∈ 𝓝 (O 0)))
  let ε := min R (min T (min Pmax (min Omax (min (s/2) (o/2)))))
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨r,hr,hrε,h⟩ := smallUnitBallData_exists e ε hε
  have hrR : r≤R := hrε.trans (min_le_left _ _)
  have hrT : r≤T := hrε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrP : r≤Pmax := hrε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrO : r≤Omax := hrε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hrs : r≤s/2 := hrε.trans (by dsimp [ε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hro : r≤o/2 := hrε.trans (by dsimp [ε]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  let ht := smallUnitBallData.mono et hTe hr hrT
  obtain ⟨hPo,hPi,hPcont,hPjac⟩ := hP r hr hrP
  obtain ⟨hOo,hOi,hOcont',hOjac⟩ := hO r hr hrO
  have hOs : O '' closedBall 0 r⊆closedBall 0 R := by
    rintro _ ⟨x,hx,rfl⟩
    exact ball_subset_closedBall (hsubO ((mem_closedBall.mp hx).trans_lt (by linarith)))
  have hS' (x : V) (hx : x∈closedBall 0 r) : coordUnit et x∈S :=
    hsubS ((mem_closedBall.mp hx).trans_lt (by linarith))
  let K := coordinateUnitBall e h
  let P₀ := coordUnit et ∘ P
  let Q₀ := quotientCoord e H ∘ Neg.neg
  let O₀ := coordUnit e ∘ O
  let U₁ := coordUnit et '' (P '' closedBall 0 r)
  let U₂ := inverseCoset H '' (K:Set Bˣ)
  let U := U₁ ×ˢ U₂
  let Y := coordUnit e '' (O '' closedBall 0 r)
  have hUo : IsOpen U := (isOpen_coordUnit_image et ht hPo (hPres r ht)).prod
    (isOpenMap_inverseCoset H _ (isOpen_coordinateUnitBall e h))
  have hYo : IsOpen Y := isOpen_coordUnit_image e hRe hOo hOs
  have hPbij : BijOn P₀ (closedBall 0 r) U₁ :=
    (show BijOn (coordUnit et) (P '' closedBall 0 r) U₁ from
      ⟨mapsTo_image _ _,(injOn_coordUnit_ball et ht).mono (hPres r ht),surjOn_image _ _⟩).comp
      ⟨mapsTo_image _ _,hPi,surjOn_image _ _⟩
  have hNeg : BijOn (Neg.neg : W→W) (closedBall 0 r) (closedBall 0 r) := by
    refine ⟨?_,fun x _ y _ hxy => neg_injective hxy,?_⟩
    · intro x hx; simpa [mem_closedBall,dist_zero_right] using hx
    · intro x hx; exact ⟨-x,by simpa [mem_closedBall,dist_zero_right] using hx,neg_neg x⟩
  have hQbij := (quotientCoord_ball_bijective e H h (fun g _ => hH g)).comp hNeg
  have hObij : BijOn O₀ (closedBall 0 r) Y :=
    (show BijOn (coordUnit e) (O '' closedBall 0 r) Y from
      ⟨mapsTo_image _ _,(injOn_coordUnit_ball e hRe).mono hOs,surjOn_image _ _⟩).comp
      ⟨mapsTo_image _ _,hOi,surjOn_image _ _⟩
  have hPcont' : ContinuousOn P₀ (closedBall 0 r) :=
    (continuousOn_coordUnit_ball et ht).comp hPcont (fun x hx => hPres r ht ⟨x,hx,rfl⟩)
  have hQcont : ContinuousOn Q₀ (closedBall 0 r) := by
    apply (continuous_inverseCoset H).comp_continuousOn
    apply (continuousOn_coordUnit_ball e h).comp
      (continuous_const.prodMk continuous_neg).continuousOn
    intro y hy
    rw [show (0:V×W)=(0,0) from rfl,← closedBall_prod_same]
    exact ⟨mem_closedBall_self hr.le,hNeg.mapsTo hy⟩
  have hOcont'' : ContinuousOn O₀ (closedBall 0 r) :=
    (continuousOn_coordUnit_ball e hRe).comp hOcont' (fun x hx => hOs ⟨x,hx,rfl⟩)
  have hB : closedBall (0:V×W) r=closedBall (0:V) r×ˢclosedBall (0:W) r :=
    (closedBall_prod_same _ _ _).symm
  have habij : BijOn (Prod.map P₀ Q₀) (closedBall 0 r) U := hB ▸ hPbij.prodMap hQbij
  have hacont : ContinuousOn (Prod.map P₀ Q₀) (closedBall 0 r) := by
    rw [hB]
    exact (hPcont'.comp continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk
      (hQcont.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  let a := compactChart (Prod.map P₀ Q₀) (isCompact_closedBall _ _) hacont habij
  let b := compactChart O₀ (isCompact_closedBall _ _) hOcont'' hObij
  let c := a.symm.trans b
  have he (x : U) : (c x).val=L x.val := by
    let z := a.symm x
    have hz : z.val∈closedBall (0:V×W) r := z.prop
    have hz' : z.val∈closedBall (0:V) r×ˢclosedBall (0:W) r := by rwa [← hB]
    have hzS : coordUnit et z.val.1∈S := hS' _ hz'.1
    have hx : Prod.map P₀ Q₀ z.val=x.val := congrArg Subtype.val (a.apply_symm_apply x)
    rw [← hx]
    exact (hEq r h ht z.val hz hzS).symm
  have hLc : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp c.continuous).congr (fun x => he x)
  let L' := U.piecewise L (fun _=> (1:Bˣ))
  have hLm : Measurable L' := hLc.measurable_piecewise continuous_const.continuousOn hUo.measurableSet
  have hmass := stabilizerMass_eq_unitBall e et H θ hθ h ht τ
  have hAsm := localHaarAssembly e et H hclosed h hRe hrR ht (fun g _=>hH g) μ η τ ν ω
    (hη ▸ hmass) P O J D hJ hJ' hD hD' hPcont hPo (hPres r ht) hPjac
    hOcont' hOo hOs hOjac L' hLm (fun p hp => by
      have hh := habij.mapsTo hp
      rw [show L' (coordUnit et (P p.1),quotientCoord e H (-p.2)) =
        L (coordUnit et (P p.1),quotientCoord e H (-p.2)) from Set.piecewise_eq_of_mem _ _ _ hh]
      have hp' : p∈closedBall (0:V) r×ˢclosedBall (0:W) r := by rwa [← hB]
      exact hEq r h ht p hp (hS' _ hp'.1))
  have hK : quotientMeasure H K μ η=quotientMeasure H K₀ μ η :=
    quotientMeasure_eq_of_compactOpen μ η hclosed (isOpen_coordinateUnitBall e h)
      (isCompact_coordinateUnitBall e h) hKo hKc
  rw [hK,Measure.prod_restrict] at hAsm
  have hAE : L'=ᵐ[(τ.prod (quotientMeasure H K₀ μ η)).restrict U] L := by
    filter_upwards [ae_restrict_mem hUo.measurableSet] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  rw [Measure.map_congr hAE] at hAsm
  have hzeroT : coordUnit et (P 0)=1 := by rw [hP0,hunit0 0]
  have hzeroG (s : ℝ) (hs : SmallUnitBallData e s) : coordUnit e 0=1 :=
    unitCoord_injective e (by rw [unitCoord_coordUnit e hs (mem_closedBall_self hs.pos.le)]; simp [unitCoord])
  refine ⟨U,hUo,?_,Y,hYo,?_,c,he,hAsm⟩
  · have hh := habij.mapsTo (mem_closedBall_self hr.le)
    change (coordUnit et (P 0),inverseCoset H (coordUnit e (0,-(0:W))))∈U at hh
    rw [hzeroT,neg_zero,← show (0:V×W)=(0,0) from rfl,hzeroG r h] at hh
    exact hh
  · have hh := hObij.mapsTo (mem_closedBall_self hr.le)
    change coordUnit e (O 0)∈Y at hh
    rwa [hO0,hzeroG r h] at hh

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

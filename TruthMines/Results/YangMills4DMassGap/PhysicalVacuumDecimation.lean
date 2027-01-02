/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SpatialVacuumDecimation
import Mathlib.Tactic

/-! # The vacuum decimation on Gauss-invariant states

The weighted coarse domain is the actual fixed subspace of the
coarse gauge pullbacks under its pushed vacuum law. Exact covariance
of the link map and of the positive amplitude gives a physical
isometry and exact center-seam intertwining.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Fine" => SliceSpace (doubledSpatialSides S) 2
local notation "Coarse" => SliceSpace S 2
local notation "FineHaar" => sunProductHaar 2 (SliceLink (doubledSpatialSides S))
local notation "FineL²" => WilsonLinkL2 2 (SliceLink (doubledSpatialSides S))
local notation "FinePh" => (gaugeFixed (S:=doubledSpatialSides S) (N:=2))
local notation "FineG" => SliceGaugeGroup (S:=doubledSpatialSides S) (N:=2)
local notation "CoarseG" => SliceGaugeGroup (S:=S) (N:=2)

def decimationGaugePull (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) (g : CoarseG) :
    Lp ℂ 2 (decimatedVacuumLaw r)→ₗᵢ[ℂ]Lp ℂ 2 (decimatedVacuumLaw r) :=
  Lp.compMeasurePreservingₗᵢ ℂ (sliceGauge g) (decimatedVacuumLaw_gauge r hInv g)

theorem decimationGaugePull_apply_ae (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) (g : CoarseG)
    (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    (decimationGaugePull r hInv g f : Coarse→ℂ)=ᵐ[decimatedVacuumLaw r] f∘sliceGauge g :=
  Lp.coeFn_compMeasurePreserving f (decimatedVacuumLaw_gauge r hInv g)

def decimatedGaugeFixed (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    Submodule ℂ (Lp ℂ 2 (decimatedVacuumLaw r)) :=
  ⨅ g : CoarseG, ((decimationGaugePull r hInv g).toContinuousLinearMap-
    ContinuousLinearMap.id ℂ _).ker

theorem mem_decimatedGaugeFixed (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U)
    (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    f∈decimatedGaugeFixed r hInv ↔ ∀ g : CoarseG,decimationGaugePull r hInv g f=f := by
  rw [decimatedGaugeFixed,Submodule.mem_iInf]
  exact forall_congr' fun g=>by
    change decimationGaugePull r hInv g f-f=0 ↔ _
    exact sub_eq_zero

theorem isClosed_decimatedGaugeFixed (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    IsClosed (decimatedGaugeFixed r hInv : Set (Lp ℂ 2 (decimatedVacuumLaw r))) := by
  rw [decimatedGaugeFixed,Submodule.coe_iInf]
  exact isClosed_iInter fun g => ((decimationGaugePull r hInv g).toContinuousLinearMap-
    ContinuousLinearMap.id ℂ _).isClosed_ker

instance decimatedGaugeFixed_complete (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    CompleteSpace (decimatedGaugeFixed r hInv) :=
  (isClosed_decimatedGaugeFixed r hInv).completeSpace_coe

/-- The genuine pushforward of the vacuum law, by definition. -/
private theorem decimatedVacuumMeasurePreserving (r : C(Fine,ℝ)) :
    MeasurePreserving (spatialDecimation (S:=S) (N:=2)) (vacuumSpatialMeasure r)
      (decimatedVacuumLaw r) :=
  ⟨continuous_spatialDecimation.measurable,rfl⟩

theorem spatialVacuumW_gauge_intertwine (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) (g : FineG)
    (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    gaugePullLp g (spatialVacuumW r hr f)=
      spatialVacuumW r hr (decimationGaugePull r hInv (fun x=>g (spatialDecimationBase x)) f) := by
  apply Lp.ext
  let g' : CoarseG := fun x=>g (spatialDecimationBase x)
  have H := (squareDensity_ac (μ:=FineHaar) r.continuous.measurable hr).ae_eq
    ((decimatedVacuumMeasurePreserving r).quasiMeasurePreserving.ae_eq_comp
      (decimationGaugePull_apply_ae r hInv g' f))
  filter_upwards [gaugePullLp_apply_ae g (spatialVacuumW r hr f),
    (measurePreserving_sliceGauge g).quasiMeasurePreserving.ae_eq_comp
      (spatialVacuumW_apply_ae r hr f),
    spatialVacuumW_apply_ae r hr (decimationGaugePull r hInv g' f),H] with U h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h4
  change (gaugePullLp g (spatialVacuumW r hr f)) U=
    (spatialVacuumW r hr (decimationGaugePull r hInv g' f)) U
  rw [h1,h2,h3,h4,hInv g U,spatialDecimation_gauge]

theorem spatialVacuumW_mem_gaugeFixed (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U)
    {f : Lp ℂ 2 (decimatedVacuumLaw r)} (hf : f∈decimatedGaugeFixed r hInv) :
    spatialVacuumW r hr f∈FinePh := by
  apply mem_gaugeFixed.2
  intro g
  rw [spatialVacuumW_gauge_intertwine r hr hInv, (mem_decimatedGaugeFixed r hInv f).mp hf]

/-- The exact physical decimation isometry on the native Gauss-fixed
domain for the pushed vacuum law. -/
def physicalSpatialVacuumW (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    decimatedGaugeFixed r hInv→ₗᵢ[ℂ]FinePh where
  toFun f := ⟨spatialVacuumW r hr f.1,spatialVacuumW_mem_gaugeFixed r hr hInv f.2⟩
  map_add' f g := Subtype.ext (map_add (spatialVacuumW r hr) f.1 g.1)
  map_smul' z f := Subtype.ext (map_smul (spatialVacuumW r hr) z f.1)
  norm_map' f := (spatialVacuumW r hr).norm_map f.1

theorem physicalSpatialVacuumW_adjoint_comp_self (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    ContinuousLinearMap.adjoint (physicalSpatialVacuumW r hr hInv).toContinuousLinearMap ∘L
      (physicalSpatialVacuumW r hr hInv).toContinuousLinearMap=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (physicalSpatialVacuumW r hr hInv).norm_map

def decimationElectricPull (r : C(Fine,ℝ)) (d : Fin 4) (hd : d≠0)
    (hInv : ∀ U,r (spatialElectricFlip d U)=r U) :
    Lp ℂ 2 (decimatedVacuumLaw r)→ₗᵢ[ℂ]Lp ℂ 2 (decimatedVacuumLaw r) :=
  Lp.compMeasurePreservingₗᵢ ℂ (spatialElectricFlip d) (decimatedVacuumLaw_electric r d hd hInv)

theorem decimationElectricPull_apply_ae (r : C(Fine,ℝ)) (d : Fin 4) (hd : d≠0)
    (hInv : ∀ U,r (spatialElectricFlip d U)=r U) (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    (decimationElectricPull r d hd hInv f : Coarse→ℂ)=ᵐ[decimatedVacuumLaw r]
      f∘spatialElectricFlip d :=
  Lp.coeFn_compMeasurePreserving f (decimatedVacuumLaw_electric r d hd hInv)

theorem spatialVacuumW_electric_intertwine (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (d : Fin 4) (hd : d≠0) (hInv : ∀ U,r (spatialElectricFlip d U)=r U)
    (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    electricPullLp d (spatialVacuumW r hr f)=
      spatialVacuumW r hr (decimationElectricPull r d hd hInv f) := by
  apply Lp.ext
  have H := (squareDensity_ac (μ:=FineHaar) r.continuous.measurable hr).ae_eq
    ((decimatedVacuumMeasurePreserving r).quasiMeasurePreserving.ae_eq_comp
      (decimationElectricPull_apply_ae r d hd hInv f))
  filter_upwards [electricPullLp_apply_ae d (spatialVacuumW r hr f),
    (measurePreserving_spatialElectricFlip d).quasiMeasurePreserving.ae_eq_comp
      (spatialVacuumW_apply_ae r hr f),
    spatialVacuumW_apply_ae r hr (decimationElectricPull r d hd hInv f),H] with U h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h4
  rw [h1,h2,h3,h4,hInv U,spatialDecimation_electric d hd]

/-- The constant coarse vector, in the actual normalized decimated law. -/
def decimatedVacuumOne (r : C(Fine,ℝ)) [IsProbabilityMeasure (decimatedVacuumLaw r)] :
    Lp ℂ 2 (decimatedVacuumLaw r) :=
  (memLp_const (1:ℂ)).toLp (fun _=>1)

theorem decimatedVacuumOne_ae (r : C(Fine,ℝ)) [IsProbabilityMeasure (decimatedVacuumLaw r)] :
    (decimatedVacuumOne r : Coarse→ℂ)=ᵐ[decimatedVacuumLaw r] fun _=>1 :=
  (memLp_const (1:ℂ)).coeFn_toLp

theorem decimatedVacuumOne_mem_gaugeFixed (r : C(Fine,ℝ))
    [IsProbabilityMeasure (decimatedVacuumLaw r)]
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) :
    decimatedVacuumOne r∈decimatedGaugeFixed r hInv := by
  apply (mem_decimatedGaugeFixed r hInv _).2
  intro g
  apply Lp.ext
  filter_upwards [decimationGaugePull_apply_ae r hInv g (decimatedVacuumOne r),
    (decimatedVacuumLaw_gauge r hInv g).quasiMeasurePreserving.ae_eq_comp (decimatedVacuumOne_ae r),
    decimatedVacuumOne_ae r] with U h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- The pushed-law unit vector is sent exactly to the fine ground vector. -/
theorem spatialVacuumW_one (ω : FinePh) (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hRep : ω.1=sliceToLp (realSlice r)) [IsProbabilityMeasure (decimatedVacuumLaw r)] :
    spatialVacuumW r hr (decimatedVacuumOne r)=ω.1 := by
  rw [hRep]
  apply Lp.ext
  have H := (squareDensity_ac (μ:=FineHaar) r.continuous.measurable hr).ae_eq
    ((decimatedVacuumMeasurePreserving r).quasiMeasurePreserving.ae_eq_comp
      (decimatedVacuumOne_ae r))
  filter_upwards [spatialVacuumW_apply_ae r hr (decimatedVacuumOne r), H,
    ContinuousMap.coeFn_toLp (p:=(2:ℝ≥0∞)) FineHaar (𝕜:=ℂ) (realSlice r)] with U h1 h2 h3
  rw [h1,h3]
  change (r U:ℂ)*decimatedVacuumOne r (spatialDecimation U) = (r U:ℂ)
  rw [show decimatedVacuumOne r (spatialDecimation U) = 1 from h2,mul_one]

theorem physicalSpatialVacuumW_one (ω : FinePh) (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U)
    (hRep : ω.1=sliceToLp (realSlice r)) [IsProbabilityMeasure (decimatedVacuumLaw r)] :
    physicalSpatialVacuumW r hr hInv ⟨decimatedVacuumOne r,
      decimatedVacuumOne_mem_gaugeFixed r hInv⟩=ω :=
  Subtype.ext (spatialVacuumW_one ω r hr hRep)

/-- Actual ground existence provides the exact normalized, gauge- and
electric-invariant amplitude used in the decimation. -/
theorem exists_spatialDecimation_ground {β : ℝ} (hβ : 0≤β) :
    ∃ (ω : FinePh) (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
      (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U),
      ‖ω‖=1 ∧ ω.1=sliceToLp (realSlice r) ∧
      spatialPhysicalWilsonTransfer β ω=(‖spatialPhysicalWilsonTransfer
        (S:=doubledSpatialSides S) (N:=2) β‖:ℂ)•ω ∧
      (∀ d : Fin 4,d≠0→∀ U,r (spatialElectricFlip d U)=r U) ∧
      IsProbabilityMeasure (decimatedVacuumLaw r) ∧
      ContinuousLinearMap.adjoint (physicalSpatialVacuumW r hr hInv).toContinuousLinearMap ∘L
        (physicalSpatialVacuumW r hr hInv).toContinuousLinearMap=1 := by
  obtain ⟨ω,r,hNorm,hRep,hr,hEig,hUniq⟩ :=
    exists_unique_positive_Wilson_ground (S:=doubledSpatialSides S) (N:=2) hβ
  let hInv := vacuumRepresentative_gauge ω r hRep
  exact ⟨ω,r,hr,hInv,hNorm,hRep,hEig,
    fun d hd=>vacuumRepresentative_electric hβ ω r hNorm hr hRep hEig hUniq d hd,
    decimatedVacuumLaw_isProbability ω r hr hRep hNorm,
    physicalSpatialVacuumW_adjoint_comp_self r hr hInv⟩

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

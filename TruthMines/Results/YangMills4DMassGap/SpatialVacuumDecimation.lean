/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SpatialElectricTransfer
public import TruthMines.Results.YangMills4DMassGap.VacuumDensityIsometry
import Mathlib.Tactic

/-! # Native vacuum-weighted spatial decimation

The exact pushforward of the fine physical Wilson vacuum law is the
coarse law. Its L² pullback, multiplied by the fine vacuum, has a
Hilbert adjoint which is a genuine left inverse. The construction
does not replace the pushforward with the bare coarse Wilson measure.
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

section VacuumSymmetries
variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Cfg" => SliceSpace S 2
local notation "Haar" => sunProductHaar 2 (SliceLink S)
local notation "Ph" => (gaugeFixed (S:=S) (N:=2))
local notation "Gg" => SliceGaugeGroup (S:=S) (N:=2)

theorem vacuumRepresentative_gauge (ω : Ph) (r : C(Cfg,ℝ))
    (hRep : ω.1=sliceToLp (realSlice r)) (g : Gg) (U : Cfg) :
    r (sliceGauge g U)=r U := by
  have H := mem_gaugeFixed.mp ω.2 g
  rw [hRep,gaugePullLp_toLp] at H
  have E := ContinuousMap.toLp_injective (p:=(2:ℝ≥0∞)) (𝕜:=ℂ) Haar H
  exact Complex.ofReal_injective (congrArg (fun f : C(Cfg,ℂ)=>f U) E)

/-- Uniqueness of the positive normalized vacuum fixes its phase under
every actual electric seam symmetry. -/
theorem vacuumRepresentative_electric {β : ℝ} (hβ : 0≤β)
    (ω : Ph) (r : C(Cfg,ℝ)) (hNorm : ‖ω‖=1) (hr : ∀ U,0<r U)
    (hRep : ω.1=sliceToLp (realSlice r))
    (hEig : spatialPhysicalWilsonTransfer β ω=(‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖:ℂ)•ω)
    (hUnique : ∀ w : Ph,spatialPhysicalWilsonTransfer β w=
      (‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖:ℂ)•w → ∃ z:ℂ,w=z•ω)
    (d : Fin 4) (hd : d≠0) (U : Cfg) :
    r (spatialElectricFlip d U)=r U := by
  have hF : spatialPhysicalWilsonTransfer β (electricPhysical d ω) =
      (‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖:ℂ)•electricPhysical d ω := by
    rw [spatialPhysicalWilsonTransfer_electric hβ d hd,hEig,map_smul]
  obtain ⟨z,hz⟩ := hUnique (electricPhysical d ω) hF
  have hzNorm : ‖z‖=1 := by
    have H := congrArg norm hz
    rw [(electricPhysical d).norm_map,norm_smul,hNorm,mul_one] at H
    exact H.symm
  have hL : sliceToLp (electricPullContinuous d (realSlice r))=
      sliceToLp (z•realSlice r) := by
    have H := congrArg Subtype.val hz
    change electricPullLp d ω.1=z•ω.1 at H
    rw [hRep,electricPullLp_toLp,←map_smul] at H
    exact H
  have E := ContinuousMap.toLp_injective (p:=(2:ℝ≥0∞)) (𝕜:=ℂ) Haar hL
  have hE : (r (spatialElectricFlip d U):ℂ)=z*(r U:ℂ) :=
    congrArg (fun f : C(Cfg,ℂ)=>f U) E
  let a := r (spatialElectricFlip d U)/r U
  have ha : 0<a := div_pos (hr _) (hr _)
  have hzA : z=(a:ℂ) := by
    change z = ((r (spatialElectricFlip d U)/r U : ℝ):ℂ)
    rw [Complex.ofReal_div]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (hr U).ne')).2 hE.symm
  rw [hzA,Complex.norm_real,Real.norm_of_nonneg ha.le] at hzNorm
  change r (spatialElectricFlip d U)/r U=1 at hzNorm
  exact (div_eq_one_iff_eq (hr U).ne').mp hzNorm

end VacuumSymmetries

section WeightedTransport
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Invariant density transports a measure-preserving map to the actual
squared-density law. -/
theorem squareDensity_measurePreserving {μ : Measure X} {r : X→ℝ} (hm : Measurable r)
    {T : X→X} (hT : MeasurePreserving T μ μ) (hrT : ∀ x,r (T x)=r x) :
    MeasurePreserving T (squareDensityMeasure μ r) (squareDensityMeasure μ r) := by
  refine ⟨hT.measurable,Measure.ext fun s hs=>?_⟩
  rw [Measure.map_apply hT.measurable hs,squareDensityMeasure,
    withDensity_apply _ (hT.measurable hs),withDensity_apply _ hs]
  rw [←lintegral_indicator (hT.measurable hs),←lintegral_indicator hs]
  let f : X→ℝ≥0∞ := fun x=>ENNReal.ofReal (r x^2)
  have hf : Measurable f := (hm.pow_const 2).ennreal_ofReal
  have H := hT.lintegral_comp (hf.indicator hs)
  rw [←H]
  apply lintegral_congr
  intro x
  by_cases hx:T x∈s
  · simp [Set.indicator_of_mem hx,Set.indicator_of_mem (show x∈T ⁻¹' s from hx),f,hrT]
  · simp [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x∉T ⁻¹' s from hx),f]

/-- Equivariant pushforward transports an invariant probability law
without any choice of a separate coarse action. -/
theorem map_measurePreserving_of_equivariant {μ : Measure X} {π : X→Y} (hπ : Measurable π)
    {T : X→X} {Q : Y→Y} (hT : MeasurePreserving T μ μ) (hQ : Measurable Q)
    (hE : ∀ x,π (T x)=Q (π x)) :
    MeasurePreserving Q (Measure.map π μ) (Measure.map π μ) := by
  refine ⟨hQ,?_⟩
  rw [Measure.map_map hQ hπ,
    show Q∘π=π∘T from funext fun x=>(hE x).symm,
    ←Measure.map_map hπ hT.measurable,hT.map_eq]

end WeightedTransport

section NativeDecimation
variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Fine" => SliceSpace (doubledSpatialSides S) 2
local notation "Coarse" => SliceSpace S 2
local notation "FineHaar" => sunProductHaar 2 (SliceLink (doubledSpatialSides S))
local notation "FineL²" => WilsonLinkL2 2 (SliceLink (doubledSpatialSides S))
local notation "FinePh" => (gaugeFixed (S:=doubledSpatialSides S) (N:=2))
local notation "FineG" => SliceGaugeGroup (S:=doubledSpatialSides S) (N:=2)
local notation "CoarseG" => SliceGaugeGroup (S:=S) (N:=2)

/-- The actual coarse law obtained by pushing the fine vacuum forward
along ordered two-link spatial decimation. -/
def decimatedVacuumLaw (r : C(Fine,ℝ)) : Measure Coarse :=
  Measure.map spatialDecimation (vacuumSpatialMeasure r)

theorem decimatedVacuumLaw_isProbability (ω : FinePh) (r : C(Fine,ℝ))
    (hr : ∀ U,0<r U) (hRep : ω.1=sliceToLp (realSlice r)) (hNorm : ‖ω‖=1) :
    IsProbabilityMeasure (decimatedVacuumLaw r) := by
  unfold decimatedVacuumLaw
  exact (Measure.isProbabilityMeasure_map_iff (continuous_spatialDecimation (S:=S) (N:=2)).aemeasurable).mpr
    (vacuumSpatialMeasure_isProbability ω r hr hRep hNorm)

def spatialVacuumW (r : C(Fine,ℝ)) (hr : ∀ U,0<r U) :
    Lp ℂ 2 (decimatedVacuumLaw r) →ₗᵢ[ℂ] FineL² :=
  weightedDecimation FineHaar r r.continuous.measurable hr spatialDecimation continuous_spatialDecimation.measurable

theorem spatialVacuumW_apply_ae (r : C(Fine,ℝ)) (hr : ∀ U,0<r U)
    (f : Lp ℂ 2 (decimatedVacuumLaw r)) :
    (spatialVacuumW r hr f : Fine→ℂ)=ᵐ[FineHaar] fun U=>(r U:ℂ)*f (spatialDecimation U) :=
  weightedDecimation_apply_ae FineHaar r r.continuous.measurable hr spatialDecimation
    continuous_spatialDecimation.measurable f

/-- The exact spatial 2:1 decimation satisfies the Hilbert isometry
identity before any estimates on the transfer or discarded modes. -/
theorem spatialVacuumW_adjoint_comp_self (r : C(Fine,ℝ)) (hr : ∀ U,0<r U) :
    ContinuousLinearMap.adjoint (spatialVacuumW r hr).toContinuousLinearMap ∘L
      (spatialVacuumW r hr).toContinuousLinearMap=1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (spatialVacuumW r hr).norm_map

theorem vacuumSpatialMeasure_gauge (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) (g : FineG) :
    MeasurePreserving (sliceGauge g) (vacuumSpatialMeasure r) (vacuumSpatialMeasure r) :=
  squareDensity_measurePreserving r.continuous.measurable (measurePreserving_sliceGauge g) (hInv g)

theorem decimatedVacuumLaw_gauge (r : C(Fine,ℝ))
    (hInv : ∀ (g : FineG) U,r (sliceGauge g U)=r U) (g : CoarseG) :
    MeasurePreserving (sliceGauge g) (decimatedVacuumLaw r) (decimatedVacuumLaw r) := by
  apply map_measurePreserving_of_equivariant continuous_spatialDecimation.measurable
    (vacuumSpatialMeasure_gauge r hInv (extendSpatialGauge g))
    ((continuous_sliceGauge_pair (S:=S) (N:=2)).comp (continuous_const.prodMk continuous_id)).measurable
  intro x
  rw [spatialDecimation_gauge]
  have E : (fun y=>extendSpatialGauge g (spatialDecimationBase y))=g :=
    funext (extendSpatialGauge_base g)
  rw [E]
  rfl

theorem vacuumSpatialMeasure_electric (r : C(Fine,ℝ)) (d : Fin 4)
    (hInv : ∀ U,r (spatialElectricFlip d U)=r U) :
    MeasurePreserving (spatialElectricFlip d) (vacuumSpatialMeasure r) (vacuumSpatialMeasure r) :=
  squareDensity_measurePreserving r.continuous.measurable (measurePreserving_spatialElectricFlip d) hInv

theorem decimatedVacuumLaw_electric (r : C(Fine,ℝ)) (d : Fin 4) (hd : d≠0)
    (hInv : ∀ U,r (spatialElectricFlip d U)=r U) :
    MeasurePreserving (spatialElectricFlip d) (decimatedVacuumLaw r) (decimatedVacuumLaw r) :=
  map_measurePreserving_of_equivariant continuous_spatialDecimation.measurable
    (vacuumSpatialMeasure_electric r d hInv) (continuous_spatialElectricFlip d).measurable
    (spatialDecimation_electric d hd)

end NativeDecimation
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

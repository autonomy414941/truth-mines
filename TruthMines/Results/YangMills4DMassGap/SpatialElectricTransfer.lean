/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SpatialDecimationGeometry
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabMarkov
import Mathlib.Tactic

/-! # Actual electric center symmetry of the physical Wilson transfer

A center seam is a closed link sign field. Simultaneous sign changes
of both slab boundaries leave both spatial half actions and the genuine
temporal plaquette terms invariant. The Haar pullback is an involutive
isometry of the Gauss-invariant Hilbert space and commutes with the
native physical transfer.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Cfg" => SliceSpace S 2
local notation "Haar" => sunProductHaar 2 (SliceLink S)
local notation "L²" => WilsonLinkL2 2 (SliceLink S)
local notation "Ph" => (gaugeFixed (S:=S) (N:=2))
local notation "Gg" => SliceGaugeGroup (S:=S) (N:=2)

private def fullSeamSign (d : Fin 4) (e : Link4D (sliceLengths S)) : Bool :=
  decide (e.2=d ∧ e.1 d=0)

omit [∀ j,NeZero (S j)] in
private theorem fullSeamSign_boundary (d : Fin 4) (p : Plaquette4D (sliceLengths S)) :
    CenterFlux.boundarySign (fullSeamSign d) p=false := by
  rcases p with ⟨⟨x,i,j⟩,hij⟩
  have hji : j≠i := ne_of_gt hij
  by_cases hi:i=d
  · subst i
    simp [CenterFlux.boundarySign,fullSeamSign,hji,shiftSite,Function.update_of_ne (Ne.symm hji)]
  · by_cases hj:j=d
    · subst j
      simp [CenterFlux.boundarySign,fullSeamSign,hi,shiftSite,Function.update_of_ne (Ne.symm hi)]
    · simp [CenterFlux.boundarySign,fullSeamSign,hi,hj]

omit [∀ j,NeZero (S j)] in
private theorem sliceLift_electricFlip (d : Fin 4) (hd : d≠0) (U : Cfg) :
    sliceLift (spatialElectricFlip d U)=CenterFlux.flipConfig (fullSeamSign d) (sliceLift U) := by
  funext e
  by_cases h:e.2≠0
  · simp [sliceLift,spatialElectricFlip,spatialSeamSign,CenterFlux.flipConfig,fullSeamSign,h]
  · have h0 : e.2=0 := not_ne_iff.mp h
    simp [sliceLift,CenterFlux.flipConfig,fullSeamSign,h0,Ne.symm hd]

omit [∀ j,NeZero (S j)] in
/-- A spatial center seam leaves every actual plaquette holonomy on
the one-time lifted field unchanged. -/
theorem sliceHolonomy_electricFlip (d : Fin 4) (hd : d≠0) (U : Cfg)
    (p : Plaquette4D (sliceLengths S)) :
    plaquetteHolonomy (sliceLift (spatialElectricFlip d U)) p =
      plaquetteHolonomy (sliceLift U) p := by
  rw [sliceLift_electricFlip d hd,CenterFlux.plaquetteHolonomy_flipConfig,
    fullSeamSign_boundary,CenterFlux.flip_false]

/-- Spatial plaquette energy is exactly invariant under the center seam. -/
theorem spatialAction_electricFlip (d : Fin 4) (hd : d≠0) (β : ℝ) (U : Cfg) :
    spatialActionOnSlice β (sliceLift (spatialElectricFlip d U)) =
      spatialActionOnSlice β (sliceLift U) := by
  rw [sliceLift_electricFlip d hd]
  unfold spatialActionOnSlice
  simp only [CenterFlux.plaquetteHolonomy_flipConfig,fullSeamSign_boundary,CenterFlux.flip_false]

private theorem flip_middle (s : Bool) (a b c : SUN 2) :
    a*CenterFlux.flip s b*c=CenterFlux.flip s (a*b*c) := by
  calc
    _ = CenterFlux.flip false a * CenterFlux.flip s b * CenterFlux.flip false c := by simp
    _ = _ := by rw [CenterFlux.flip_mul,CenterFlux.flip_mul]; cases s <;> rfl

private theorem flip_pair_cancel (s : Bool) (a b c d : SUN 2) :
    a*CenterFlux.flip s b*c*(CenterFlux.flip s d)⁻¹=a*b*c*d⁻¹ := by
  rw [flip_middle,CenterFlux.flip_inv,CenterFlux.flip_mul]
  cases s <;> simp

theorem spatialElectricFlip_gauge (d : Fin 4) (g : Gg) (U : Cfg) :
    spatialElectricFlip d (sliceGauge g U)=sliceGauge g (spatialElectricFlip d U) := by
  funext e
  simp only [spatialElectricFlip,sliceGauge_apply]
  exact (flip_middle _ _ _ _).symm

theorem temporalEnergy_electricFlip (d : Fin 4) (U V : Cfg) (g : Gg) :
    temporalEnergyWithLinks (spatialElectricFlip d U) (spatialElectricFlip d V) g =
      temporalEnergyWithLinks U V g := by
  unfold temporalEnergyWithLinks
  apply Finset.sum_congr rfl
  intro e _
  simp only [spatialElectricFlip,flip_pair_cancel]

theorem slabWilsonWeight_electricBoth (d : Fin 4) (hd : d≠0) (β : ℝ)
    (U V : Cfg) (g : Gg) :
    slabWilsonWeight β (spatialElectricFlip d U) (spatialElectricFlip d V) g =
      slabWilsonWeight β U V g := by
  unfold slabWilsonWeight
  rw [temporalEnergy_electricFlip,spatialAction_electricFlip d hd,
    spatialAction_electricFlip d hd]

theorem vacuumKernel_electricBoth (d : Fin 4) (hd : d≠0) (β : ℝ)
    (U V : Cfg) :
    vacuumKernel β (spatialElectricFlip d U,spatialElectricFlip d V)=vacuumKernel β (U,V) := by
  rw [vacuumKernel_eq_ofReal_slab,vacuumKernel_eq_ofReal_slab]
  simp_rw [slabWilsonWeight_electricBoth d hd]

omit [∀ j,NeZero (S j)] in
theorem continuous_spatialElectricFlip (d : Fin 4) :
    Continuous (spatialElectricFlip (S:=S) d) :=
  continuous_pi fun e=>continuous_const.mul (continuous_apply e)

def electricPullLp (d : Fin 4) : L²→ₗᵢ[ℂ]L² :=
  Lp.compMeasurePreservingₗᵢ ℂ (spatialElectricFlip d) (measurePreserving_spatialElectricFlip d)

theorem electricPullLp_apply_ae (d : Fin 4) (f : L²) :
    (electricPullLp d f : Cfg→ℂ)=ᵐ[Haar] f ∘ spatialElectricFlip d :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialElectricFlip d)

theorem electricPullLp_involutive (d : Fin 4) :
    Function.Involutive (electricPullLp (S:=S) d) := by
  intro f
  apply Lp.ext
  filter_upwards [electricPullLp_apply_ae d (electricPullLp d f),
    (measurePreserving_spatialElectricFlip d).quasiMeasurePreserving.ae_eq_comp
      (electricPullLp_apply_ae d f)] with U h₁ h₂
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁,h₂,spatialElectricFlip_involutive]

theorem electricPullLp_gauge_commute (d : Fin 4) (g : Gg) (f : L²) :
    gaugePullLp g (electricPullLp d f)=electricPullLp d (gaugePullLp g f) := by
  apply Lp.ext
  filter_upwards [gaugePullLp_apply_ae g (electricPullLp d f),
    (measurePreserving_sliceGauge g).quasiMeasurePreserving.ae_eq_comp (electricPullLp_apply_ae d f),
    electricPullLp_apply_ae d (gaugePullLp g f),
    (measurePreserving_spatialElectricFlip d).quasiMeasurePreserving.ae_eq_comp (gaugePullLp_apply_ae g f)]
    with U h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h3 h4
  rw [h1,h2,h3,h4,spatialElectricFlip_gauge]

theorem electricPullLp_mem_gaugeFixed (d : Fin 4) {f : L²} (hf : f∈Ph) :
    electricPullLp d f∈Ph := by
  apply mem_gaugeFixed.2
  intro g
  rw [electricPullLp_gauge_commute,mem_gaugeFixed.1 hf g]

/-- The center seam is an isometric involution of the actual physical Hilbert space. -/
def electricPhysical (d : Fin 4) : Ph→ₗᵢ[ℂ]Ph where
  toFun f := ⟨electricPullLp d f.1,electricPullLp_mem_gaugeFixed d f.2⟩
  map_add' f g := Subtype.ext (map_add (electricPullLp d) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (electricPullLp d) c f.1)
  norm_map' f := (electricPullLp d).norm_map f.1

theorem electricPhysical_involutive (d : Fin 4) :
    Function.Involutive (electricPhysical (S:=S) d) :=
  fun f=>Subtype.ext (electricPullLp_involutive d f.1)

def electricPullContinuous (d : Fin 4) (f : C(Cfg,ℂ)) : C(Cfg,ℂ) :=
  f.comp ⟨spatialElectricFlip d,continuous_spatialElectricFlip d⟩

theorem electricPullLp_toLp (d : Fin 4) (f : C(Cfg,ℂ)) :
    electricPullLp d (sliceToLp f)=sliceToLp (electricPullContinuous d f) := by
  apply Lp.ext
  exact (electricPullLp_apply_ae d (sliceToLp f)).trans
    (((measurePreserving_spatialElectricFlip d).quasiMeasurePreserving.ae_eq_comp
      (ContinuousMap.coeFn_toLp (p:=(2:ℝ≥0∞)) Haar (𝕜:=ℂ) f)).trans
      (ContinuousMap.coeFn_toLp (p:=(2:ℝ≥0∞)) Haar (𝕜:=ℂ) (electricPullContinuous d f)).symm)

private theorem transferRepresentative_integral {β : ℝ} (hβ : 0≤β)
    (f : L²) (U : Cfg) :
    transferRepresentative β f U=∫ V,vacuumKernel β (U,V)*f V ∂Haar := by
  unfold transferRepresentative
  rw [gaussContinuous_wilsonTransfer_integral hβ]
  apply integral_congr_ae
  filter_upwards with V
  rw [vacuumKernel_eq_ofReal_slab,integral_complex_ofReal]

theorem transferRepresentative_electric {β : ℝ} (hβ : 0≤β)
    (d : Fin 4) (hd : d≠0) (f : L²) (U : Cfg) :
    transferRepresentative β (electricPullLp d f) U =
      transferRepresentative β f (spatialElectricFlip d U) := by
  rw [transferRepresentative_integral hβ,transferRepresentative_integral hβ]
  calc
    _ = ∫ V,vacuumKernel β (U,V)*f (spatialElectricFlip d V) ∂Haar := by
      apply integral_congr_ae
      filter_upwards [electricPullLp_apply_ae d f] with V hV
      rw [hV,Function.comp_apply]
    _ = ∫ V,vacuumKernel β (spatialElectricFlip d U,spatialElectricFlip d V)*
          f (spatialElectricFlip d V) ∂Haar := by
      simp_rw [vacuumKernel_electricBoth d hd]
    _ = _ := by
      let H : Cfg → ℂ := fun V=>vacuumKernel β (spatialElectricFlip d U,V)*f V
      change (∫ V,H (spatialElectricFlip d V) ∂Haar) = ∫ V,H V ∂Haar
      let E : Cfg ≃ᵐ Cfg :=
        { toFun := spatialElectricFlip d
          invFun := spatialElectricFlip d
          left_inv := spatialElectricFlip_involutive d
          right_inv := spatialElectricFlip_involutive d
          measurable_toFun := (continuous_spatialElectricFlip d).measurable
          measurable_invFun := (continuous_spatialElectricFlip d).measurable }
      have hE : MeasurePreserving E Haar Haar := measurePreserving_spatialElectricFlip d
      exact hE.integral_comp' H

/-- The genuine projected transfer commutes with the center operator,
not merely with a separate model of a temporal-gauge transfer. -/
theorem spatialPhysicalWilsonTransfer_electric {β : ℝ} (hβ : 0≤β)
    (d : Fin 4) (hd : d≠0) (f : Ph) :
    spatialPhysicalWilsonTransfer β (electricPhysical d f)=
      electricPhysical d (spatialPhysicalWilsonTransfer β f) := by
  apply Subtype.ext
  change (spatialPhysicalWilsonTransfer β (electricPhysical d f)).1 =
    electricPullLp d (spatialPhysicalWilsonTransfer β f).1
  rw [transferRepresentative_toLp,transferRepresentative_toLp,electricPullLp_toLp]
  apply congrArg (sliceToLp (S:=S) (N:=2))
  ext U
  exact transferRepresentative_electric hβ d hd f.1 U

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SpatialElectricTransfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.GaugeSectors
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! # True magnetic twists as separate transfer blocks

A magnetic label is a spatial center two-cocycle. The Wilson spatial
action is twisted on its actual representative, while the temporal
kinetic kernel retains the original form. Each label has its own
physical transfer, with its own normalization, and the finite labelled
Hilbert sum is orthogonal. These blocks are not eigenspaces of the
untwisted transfer, and their contractions assert no uniform gap.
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

abbrev MagneticPlane := {p : Wegner.PlaneAxes // p.1.1≠0}
abbrev MagneticLabel := MagneticPlane→Bool

/-- The time-containing planes have zero magnetic label. -/
def magneticFullLabel (m : MagneticLabel) : Wegner.FluxLabel :=
  fun p=>if h:p.1.1≠0 then m ⟨p,h⟩ else false

theorem card_magneticLabel : Fintype.card MagneticLabel=8 := by decide

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Cfg" => SliceSpace S 2
local notation "Ph" => (gaugeFixed (S:=S) (N:=2))
local notation "Haar" => sunProductHaar 2 (SliceLink S)
local notation "Gg" => SliceGaugeGroup (S:=S) (N:=2)

def magneticSliceTwist (m : MagneticLabel) : Plaquette4D (sliceLengths S)→Bool :=
  Wegner.faceSector (magneticFullLabel m)

omit [∀ j,NeZero (S j)] in
theorem magneticSliceTwist_closed (m : MagneticLabel) :
    Wegner.delta (Wegner.faceForm (magneticSliceTwist (S:=S) m))=0 := by
  rw [magneticSliceTwist,Wegner.faceForm_faceSector,Wegner.delta_sectorForm]

/-- The actual plaquette representative has precisely the prescribed periods. -/
theorem magneticSliceTwist_label (m : MagneticLabel) (p : MagneticPlane) :
    Wegner.planeEval (Wegner.planeAxesSet p.1)
      (Wegner.faceForm (magneticSliceTwist (S:=S) m))=m p := by
  rw [magneticSliceTwist,Wegner.faceForm_faceSector,Wegner.planeEval_sectorForm,
    Wegner.faceLabel_plane]
  simp [magneticFullLabel,p.2]

/-- Distinct labels therefore describe distinct spatial twisting sectors. -/
theorem magneticSliceTwist_injective :
    Function.Injective (magneticSliceTwist (S:=S)) := by
  intro m m' h
  funext p
  rw [←magneticSliceTwist_label (S:=S) m p,←magneticSliceTwist_label (S:=S) m' p,h]

def magneticSpatialAction (β : ℝ) (m : MagneticLabel) (U : Cfg) : ℝ :=
  β * ∑ p : {p : Plaquette4D (sliceLengths S) // p.1.2.1≠0},
    (1-(CenterFlux.flip (magneticSliceTwist m p.1)
      (plaquetteHolonomy (sliceLift U) p.1)).1.trace.re/2)

theorem continuous_magneticSpatialAction (β : ℝ) (m : MagneticLabel) :
    Continuous (magneticSpatialAction (S:=S) β m) := by
  unfold magneticSpatialAction
  refine continuous_const.mul (continuous_finsetSum _ fun p _=>continuous_const.sub ?_)
  refine (Complex.continuous_re.comp ?_).div_const _
  apply Continuous.matrix_trace
  exact (continuous_const.mul ((continuous_plaquetteHolonomy p.1).comp continuous_sliceLift)).subtype_val

theorem magneticSpatialAction_electric (β : ℝ) (m : MagneticLabel) (d : Fin 4)
    (hd : d≠0) (U : Cfg) :
    magneticSpatialAction β m (spatialElectricFlip d U)=magneticSpatialAction β m U := by
  simp only [magneticSpatialAction,sliceHolonomy_electricFlip d hd]

/-- The correct twisted spatial half weight, not the untwisted weight
with a different name. -/
def magneticSliceWeight (β : ℝ) (m : MagneticLabel) : C(Cfg,ℂ) :=
  ⟨fun U=>(Real.exp (-(magneticSpatialAction β m U/2)):ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_magneticSpatialAction β m).div_const 2).neg)⟩

theorem magneticSliceWeight_nonzero (β : ℝ) (m : MagneticLabel) (U : Cfg) :
    magneticSliceWeight β m U≠0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

/-- Compression of the actual twisted Wilson transfer to its Gauss subspace. -/
def magneticPhysicalTransfer (β : ℝ) (m : MagneticLabel) : Ph→L[ℂ]Ph :=
  (gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto.comp
    ((wilsonTransferL2 β (magneticSliceWeight β m)).comp (gaugeFixed (S:=S) (N:=2)).subtypeL)

theorem magneticPhysicalTransfer_positive {β : ℝ} (hβ:0≤β) (m : MagneticLabel) :
    (magneticPhysicalTransfer (S:=S) β m).IsPositive := by
  apply (ContinuousLinearMap.isPositive_toLinearMap_iff _).1
  apply (LinearMap.isPositive_iff_complex _).2
  intro f
  change ((⟪(gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto
      (wilsonTransferL2 β (magneticSliceWeight β m) f.1), f⟫_ℂ).re:ℂ) =
    ⟪(gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto
      (wilsonTransferL2 β (magneticSliceWeight β m) f.1), f⟫_ℂ ∧
    0≤(⟪(gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto
      (wilsonTransferL2 β (magneticSliceWeight β m) f.1), f⟫_ℂ).re
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact (LinearMap.isPositive_iff_complex _).1
    (wilsonTransferL2_isPositive hβ (magneticSliceWeight (S:=S) β m)).toLinearMap f.1

theorem magneticPhysicalTransfer_compact {β : ℝ} (hβ:0≤β) (m : MagneticLabel) :
    IsCompactOperator (magneticPhysicalTransfer (S:=S) β m) :=
  ((wilsonTransferL2_isCompactOperator hβ (magneticSliceWeight (S:=S) β m)).comp_clm
    (gaugeFixed (S:=S) (N:=2)).subtypeL).clm_comp
      (gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto

theorem magneticPhysicalTransfer_strict {β : ℝ} (hβ:0<β) (m : MagneticLabel)
    {f : Ph} (hf:f≠0) : 0<(⟪f,magneticPhysicalTransfer β m f⟫_ℂ).re := by
  change 0<(⟪f,(gaugeFixed (S:=S) (N:=2)).orthogonalProjectionOnto
    (wilsonTransferL2 β (magneticSliceWeight β m) f.1)⟫_ℂ).re
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact wilsonTransferL2_quadratic_pos hβ (magneticSliceWeight β m)
    (magneticSliceWeight_nonzero β m) (fun h=>hf (Subtype.ext h))

/-- Normalize each magnetic sector by its own operator norm. -/
def normalizedMagneticTransfer (β : ℝ) (m : MagneticLabel) : Ph→L[ℂ]Ph :=
  ((‖magneticPhysicalTransfer (S:=S) β m‖⁻¹:ℝ):ℂ)•magneticPhysicalTransfer β m

theorem normalizedMagneticTransfer_contraction (β : ℝ) (m : MagneticLabel) :
    ‖normalizedMagneticTransfer (S:=S) β m‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  let topNorm := ‖magneticPhysicalTransfer (S:=S) β m‖
  change ‖((topNorm⁻¹:ℝ):ℂ)•magneticPhysicalTransfer β m f‖≤1*‖f‖
  have htop : 0≤topNorm := (magneticPhysicalTransfer (S:=S) β m).opNorm_nonneg
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr htop)]
  calc
    _ ≤ topNorm⁻¹*(topNorm*‖f‖) :=
      mul_le_mul_of_nonneg_left ((magneticPhysicalTransfer β m).le_opNorm f) (inv_nonneg.mpr htop)
    _ ≤ 1*‖f‖ := by
      rw [←mul_assoc]
      by_cases h:topNorm=0
      · rw [h]; simp
      · rw [inv_mul_cancel₀ h]

/-- A finite Hilbert direct sum of individually twisted Hilbert blocks. -/
abbrev MagneticHilbert (S : Fin 3→ℕ) [∀ j,NeZero (S j)] :=
  PiLp 2 (fun _ : MagneticLabel => gaugeFixed (S:=S) (N:=2))

def normalizedMagneticBlockAction (β : ℝ) (f : MagneticHilbert S) : MagneticHilbert S :=
  WithLp.toLp 2 (fun m=>normalizedMagneticTransfer β m (f m))

theorem normalizedMagneticBlockAction_contraction (β : ℝ) (f : MagneticHilbert S) :
    ‖normalizedMagneticBlockAction β f‖≤‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun m _=>pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖normalizedMagneticTransfer β m (f m)‖≤‖f m‖
  calc
    _ ≤ ‖normalizedMagneticTransfer (S:=S) β m‖*‖f m‖ :=
      (normalizedMagneticTransfer β m).le_opNorm _
    _ ≤ 1*‖f m‖ := mul_le_mul_of_nonneg_right (normalizedMagneticTransfer_contraction β m) (norm_nonneg _)
    _ = _ := one_mul _

theorem magneticBlock_orthogonal {m n : MagneticLabel} (hne:m≠n)
    (f g : MagneticHilbert S) (hf : ∀ k,k≠m→f k=0) (hg : ∀ k,k≠n→g k=0) :
    ⟪f,g⟫_ℂ=0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h:k=m
  · subst k
    rw [hg m hne,inner_zero_right]
  · rw [hf k h,inner_zero_left]

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

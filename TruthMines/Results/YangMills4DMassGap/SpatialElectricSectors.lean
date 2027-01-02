/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.PhysicalVacuumDecimation
import Mathlib.Tactic

/-! # Electric flux sectors of the actual finite-volume transfer

The three spatial center pullbacks on the physical Haar Hilbert space
give genuine simultaneous character spaces. Distinct labels are
orthogonal, the native transfer preserves each such space, and its
operator-norm normalization contracts each space. The pushed-law
decimation carries a coarse character into the identical fine character.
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

abbrev ElectricLabel := Fin 3→Bool

def electricCharacter (e : Bool) : ℂ := if e then -1 else 1

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Ph" => (gaugeFixed (S:=S) (N:=2))
local notation "Cfg" => SliceSpace S 2
local notation "Haar" => sunProductHaar 2 (SliceLink S)
local notation "L²" => WilsonLinkL2 2 (SliceLink S)

theorem electricPullLp_commute (i j : Fin 4) (f : L²) :
    electricPullLp i (electricPullLp j f)=electricPullLp j (electricPullLp i f) := by
  apply Lp.ext
  filter_upwards [electricPullLp_apply_ae i (electricPullLp j f),
    electricPullLp_apply_ae j (electricPullLp i f),
    (measurePreserving_spatialElectricFlip i).quasiMeasurePreserving.ae_eq_comp (electricPullLp_apply_ae j f),
    (measurePreserving_spatialElectricFlip j).quasiMeasurePreserving.ae_eq_comp (electricPullLp_apply_ae i f)]
    with U h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h2 h3 h4
  rw [h1,h2,h3,h4,spatialElectricFlip_commute]

theorem electricPhysical_commute (i j : Fin 4) (f : Ph) :
    electricPhysical i (electricPhysical j f)=electricPhysical j (electricPhysical i f) :=
  Subtype.ext (electricPullLp_commute i j f.1)

/-- The electric-flux label specifies simultaneous eigenspaces of
actual center seams, not independent invented transfer operators. -/
def electricSector (e : ElectricLabel) : Submodule ℂ Ph :=
  ⨅ j : Fin 3, ((electricPhysical j.succ).toContinuousLinearMap -
    electricCharacter (e j) • ContinuousLinearMap.id ℂ Ph).ker

theorem mem_electricSector (e : ElectricLabel) (f : Ph) :
    f∈electricSector e ↔ ∀ j : Fin 3,electricPhysical j.succ f=electricCharacter (e j)•f := by
  rw [electricSector,Submodule.mem_iInf]
  exact forall_congr' fun j=>by
    change electricPhysical j.succ f-electricCharacter (e j)•f=0 ↔ _
    exact sub_eq_zero

theorem isClosed_electricSector (e : ElectricLabel) :
    IsClosed (electricSector (S:=S) e : Set Ph) := by
  rw [electricSector,Submodule.coe_iInf]
  exact isClosed_iInter fun j=>((electricPhysical j.succ).toContinuousLinearMap -
    electricCharacter (e j) • ContinuousLinearMap.id ℂ Ph).isClosed_ker

instance electricSector_complete (e : ElectricLabel) : CompleteSpace (electricSector (S:=S) e) :=
  (isClosed_electricSector e).completeSpace_coe

theorem electricSector_orthogonal {e e' : ElectricLabel} (hne:e≠e')
    {f g : Ph} (hf:f∈electricSector e) (hg:g∈electricSector e') : ⟪f,g⟫_ℂ=0 := by
  have hex : ∃ j : Fin 3,e j≠e' j := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := hex
  have H := (electricPhysical (S:=S) j.succ).inner_map_map f g
  rw [(mem_electricSector e f).1 hf j,(mem_electricSector e' g).1 hg j] at H
  cases he:e j <;> cases he':e' j <;> simp_all [electricCharacter] <;> linear_combination -(1/2:ℂ)*H

theorem spatialPhysicalWilsonTransfer_mem_electricSector {β : ℝ} (hβ:0≤β)
    {e : ElectricLabel} {f : Ph} (hf:f∈electricSector e) :
    spatialPhysicalWilsonTransfer β f∈electricSector e := by
  apply (mem_electricSector e _).2
  intro j
  rw [←spatialPhysicalWilsonTransfer_electric hβ j.succ (Fin.succ_ne_zero _),
    (mem_electricSector e _).1 hf j,map_smul]

def electricSectorTransfer {β : ℝ} (hβ:0≤β) (e : ElectricLabel) :
    electricSector (S:=S) e→L[ℂ]electricSector (S:=S) e :=
  ((spatialPhysicalWilsonTransfer β).comp (electricSector e).subtypeL).codRestrict _
    (fun f=>spatialPhysicalWilsonTransfer_mem_electricSector hβ f.2)

theorem electricSectorTransfer_apply_norm_le {β : ℝ} (hβ:0≤β) (e : ElectricLabel)
    (f : electricSector (S:=S) e) :
    ‖electricSectorTransfer hβ e f‖≤‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖*‖f‖ :=
  (spatialPhysicalWilsonTransfer (S:=S) (N:=2) β).le_opNorm f.1

/-- The spectral normalization uses the true top norm of the physical transfer. -/
def normalizedElectricSectorTransfer {β : ℝ} (hβ:0≤β) (e : ElectricLabel) :
    electricSector (S:=S) e→L[ℂ]electricSector (S:=S) e :=
  ((‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖⁻¹ : ℝ):ℂ)•electricSectorTransfer hβ e

theorem normalizedElectricSectorTransfer_contraction {β : ℝ} (hβ:0≤β) (e : ElectricLabel)
    (f : electricSector (S:=S) e) :
    ‖normalizedElectricSectorTransfer hβ e f‖≤‖f‖ := by
  let topNorm := ‖spatialPhysicalWilsonTransfer (S:=S) (N:=2) β‖
  have htop : 0≤topNorm :=
    (spatialPhysicalWilsonTransfer (S:=S) (N:=2) β).opNorm_nonneg
  change ‖((topNorm⁻¹:ℝ):ℂ)•electricSectorTransfer hβ e f‖≤‖f‖
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr htop)]
  calc
    _ ≤ topNorm⁻¹*(topNorm*‖f‖) :=
      mul_le_mul_of_nonneg_left (electricSectorTransfer_apply_norm_le hβ e f) (inv_nonneg.mpr htop)
    _ ≤ ‖f‖ := by
      rw [←mul_assoc]
      by_cases h:topNorm=0
      · rw [h]; simp
      · rw [inv_mul_cancel₀ h,one_mul]

section Decimated
local notation "Fine" => SliceSpace (doubledSpatialSides S) 2
local notation "FineG" => SliceGaugeGroup (S:=doubledSpatialSides S) (N:=2)

theorem physicalSpatialVacuumW_mem_electricSector (r : C(Fine,ℝ))
    (hr : ∀ U,0<r U) (hGauge : ∀ (g : FineG) U,r (sliceGauge g U)=r U)
    (hElectric : ∀ d : Fin 4,d≠0→∀ U,r (spatialElectricFlip d U)=r U)
    (e : ElectricLabel) (f : decimatedGaugeFixed r hGauge)
    (hf : ∀ j : Fin 3,decimationElectricPull r j.succ (Fin.succ_ne_zero j)
        (hElectric j.succ (Fin.succ_ne_zero j)) f.1=electricCharacter (e j)•f.1) :
    physicalSpatialVacuumW r hr hGauge f∈electricSector e := by
  apply (mem_electricSector e _).2
  intro j
  apply Subtype.ext
  change electricPullLp j.succ (spatialVacuumW r hr f.1)=
    electricCharacter (e j)•spatialVacuumW r hr f.1
  rw [spatialVacuumW_electric_intertwine r hr j.succ (Fin.succ_ne_zero j)
    (hElectric j.succ (Fin.succ_ne_zero j)),hf j,map_smul]

end Decimated
end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

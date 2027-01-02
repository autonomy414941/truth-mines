/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist
import Mathlib.Tactic

/-! # Exact spatial two-to-one Wilson decimation

The coarse link is the ordered product of the two actual spatial fine
links based on the aligned sublattice. The time direction remains a
single time slice. Spatial gauge changes and electric center seams are
intertwined exactly, including at the periodic wrap.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal NNReal
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

def doubledSpatialSides (S : Fin 3→ℕ) : Fin 3→ℕ := fun j=>2*S j

instance doubledSpatialSides_neZero (S : Fin 3→ℕ) [∀ j,NeZero (S j)] (j : Fin 3) :
    NeZero (doubledSpatialSides S j) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne (S j))⟩

/-- The native aligned spatial vertex, with a single (zero) time coordinate. -/
def spatialDecimationBase {S : Fin 3→ℕ} (x : Site4D (sliceLengths S)) :
    Site4D (sliceLengths (doubledSpatialSides S)) :=
  Fin.cons 0 (fun j=>alignedWilsonCoordinate 2 (S j) (x j.succ))

@[simp] theorem spatialDecimationBase_time {S : Fin 3→ℕ} (x : Site4D (sliceLengths S)) :
    spatialDecimationBase x 0=0 := rfl

@[simp] theorem spatialDecimationBase_succ {S : Fin 3→ℕ} (x : Site4D (sliceLengths S))
    (j : Fin 3) :
    spatialDecimationBase x j.succ=alignedWilsonCoordinate 2 (S j) (x j.succ) := rfl

theorem spatialDecimationBase_val {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
    (x : Site4D (sliceLengths S)) (j : Fin 3) :
    (spatialDecimationBase x j.succ).val=2*(x j.succ).val := by
  have E := alignedWilsonCoordinate_natCast 2 (S j) (x j.succ).val
  rw [ZMod.natCast_zmod_val] at E
  rw [spatialDecimationBase_succ,E]
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (x j.succ)) (by decide : 0<(2:ℕ)))

theorem spatialDecimationBase_injective {S : Fin 3→ℕ} [∀ j,NeZero (S j)] :
    Function.Injective (spatialDecimationBase (S:=S)) := by
  intro x y h
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · let _ : Subsingleton (ZMod (sliceLengths S 0)) := by
      change Subsingleton (ZMod 1)
      infer_instance
    exact Subsingleton.elim _ _
  · apply ZMod.val_injective
    have H := congrArg (fun z : Site4D (sliceLengths (doubledSpatialSides S))=>
      (z j.succ).val) h
    simp only [spatialDecimationBase_val] at H
    omega

theorem spatialDecimationBase_shift {S : Fin 3→ℕ} (x : Site4D (sliceLengths S))
    (μ : Fin 4) (hμ : μ≠0) :
    spatialDecimationBase (shiftSite x μ)=shiftSiteN (spatialDecimationBase x) μ 2 := by
  funext i
  obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr hμ
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [shiftSiteN_coord,Ne.symm hμ]
  · by_cases h:j=k
    · subst j
      rw [spatialDecimationBase_succ,shiftSiteN_coord,ite_eq_left rfl,spatialDecimationBase_succ,shiftSite,Function.update_self]
      let a : ZMod (S k) := x k.succ
      change alignedWilsonCoordinate 2 (S k) (a+1)=alignedWilsonCoordinate 2 (S k) a+2
      rw [map_add,show alignedWilsonCoordinate 2 (S k) 1=2 by
        simpa using alignedWilsonCoordinate_natCast 2 (S k) 1]
    · have h' : j.succ≠k.succ := fun H=>h (Fin.succ_inj.mp H)
      rw [spatialDecimationBase_succ,shiftSiteN_coord,ite_eq_right h',spatialDecimationBase_succ]
      simp [shiftSite,Function.update_of_ne h']

/-- The actual ordered two-link spatial coarse field. -/
def spatialDecimation {S : Fin 3→ℕ} {N : ℕ}
    (U : SliceSpace (doubledSpatialSides S) N) : SliceSpace S N :=
  fun e=> U ⟨(spatialDecimationBase e.1.1,e.1.2),e.2⟩ *
    U ⟨(shiftSite (spatialDecimationBase e.1.1) e.1.2,e.1.2),e.2⟩

theorem continuous_spatialDecimation {S : Fin 3→ℕ} {N : ℕ} :
    Continuous (spatialDecimation (S:=S) (N:=N)) :=
  continuous_pi fun _ => (continuous_apply _).mul (continuous_apply _)

theorem spatialDecimation_gauge {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N : ℕ}
    (g : SliceGaugeGroup (S:=doubledSpatialSides S) (N:=N))
    (U : SliceSpace (doubledSpatialSides S) N) :
    spatialDecimation (sliceGauge g U) =
      sliceGauge (fun x=>g (spatialDecimationBase x)) (spatialDecimation U) := by
  funext e
  simp only [spatialDecimation,sliceGauge_apply,spatialDecimationBase_shift _ _ e.2]
  have E : shiftSiteN (spatialDecimationBase e.1.1) e.1.2 2 =
      shiftSite (shiftSite (spatialDecimationBase e.1.1) e.1.2) e.1.2 := by rfl
  rw [E]
  group

/-- A fine gauge extending an arbitrary coarse gauge by the identity
away from the aligned coarse vertices. -/
def extendSpatialGauge {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N : ℕ}
    (g : SliceGaugeGroup (S:=S) (N:=N)) :
    SliceGaugeGroup (S:=doubledSpatialSides S) (N:=N) :=
  fun x=>if h:x∈Set.range (spatialDecimationBase (S:=S)) then
    g (Classical.choose h) else 1

theorem extendSpatialGauge_base {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N : ℕ}
    (g : SliceGaugeGroup (S:=S) (N:=N)) (x : Site4D (sliceLengths S)) :
    extendSpatialGauge g (spatialDecimationBase x)=g x := by
  unfold extendSpatialGauge
  rw [dite_eq_left (Set.mem_range_self x)]
  congr 1
  exact spatialDecimationBase_injective (Classical.choose_spec (Set.mem_range_self x))

/-- Center seam on the single spatial time slice, at coordinate zero. -/
def spatialSeamSign {S : Fin 3→ℕ} (μ : Fin 4) (e : SliceLink S) : Bool :=
  decide (e.1.2=μ ∧ e.1.1 μ=0)

def spatialElectricFlip {S : Fin 3→ℕ} (μ : Fin 4) (U : SliceSpace S 2) : SliceSpace S 2 :=
  fun e=>CenterFlux.flip (spatialSeamSign μ e) (U e)

theorem spatialElectricFlip_involutive {S : Fin 3→ℕ} (μ : Fin 4) :
    Function.Involutive (spatialElectricFlip (S:=S) μ) := by
  intro U
  funext e
  simp only [spatialElectricFlip,CenterFlux.flip_flip]
  cases spatialSeamSign μ e <;> simp

theorem spatialElectricFlip_commute {S : Fin 3→ℕ} (μ ν : Fin 4) :
    Function.Commute (spatialElectricFlip (S:=S) μ) (spatialElectricFlip ν) := by
  intro U
  funext e
  simp only [spatialElectricFlip,CenterFlux.flip_flip,Bool.xor_comm]

theorem measurePreserving_spatialElectricFlip {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
    (μ : Fin 4) :
    MeasurePreserving (spatialElectricFlip (S:=S) μ) (sunProductHaar 2 (SliceLink S))
      (sunProductHaar 2 (SliceLink S)) := by
  refine measurePreserving_pi
    (μ:=fun _ : SliceLink S=>sunHaar 2) (ν:=fun _ : SliceLink S=>sunHaar 2)
    (f:=fun e (a:SUN 2)=>CenterFlux.signElement (spatialSeamSign μ e)*a) fun e=>?_
  exact measurePreserving_mul_left (sunHaar 2) _

private theorem spatialDecimationBase_shift_val {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
    (x : Site4D (sliceLengths S)) (j : Fin 3) :
    ((shiftSite (spatialDecimationBase x) j.succ) j.succ).val=
      2*(x j.succ).val+1 := by
  have h := spatialDecimationBase_val x j
  rw [shiftSite,Function.update_self,←ZMod.natCast_zmod_val (spatialDecimationBase x j.succ),h,
    ←Nat.cast_one,←Nat.cast_add]
  apply ZMod.val_natCast_of_lt
  change 2*(x j.succ).val+1<2*S j
  have hv : (x j.succ).val<S j := ZMod.val_lt _
  omega

/-- The electric center character is transported to the coarse seam:
the first fine link carries the seam sign, the next never does. -/
theorem spatialDecimation_electric {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
    (μ : Fin 4) (hμ : μ≠0) (U : SliceSpace (doubledSpatialSides S) 2) :
    spatialDecimation (spatialElectricFlip μ U) =
      spatialElectricFlip μ (spatialDecimation U) := by
  funext e
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hμ
  by_cases h:e.1.2=j.succ
  · have E0 : spatialDecimationBase e.1.1 j.succ=0 ↔ e.1.1 j.succ=0 := by
      constructor
      · intro H
        apply ZMod.val_injective
        have E := congrArg ZMod.val H
        rw [spatialDecimationBase_val,ZMod.val_zero] at E
        simp only [ZMod.val_zero]
        omega
      · intro H
        rw [spatialDecimationBase_succ,H,map_zero]
    have E1 : shiftSite (spatialDecimationBase e.1.1) e.1.2 j.succ≠0 := by
      rw [h]
      intro H
      have E := congrArg ZMod.val H
      rw [spatialDecimationBase_shift_val,ZMod.val_zero] at E
      omega
    have E0' : alignedWilsonCoordinate 2 (S j) (e.1.1 j.succ)=0 ↔ e.1.1 j.succ=0 := E0
    rw [h] at E1
    simp [spatialDecimation,spatialElectricFlip,spatialSeamSign,h,E0',E1]
    simpa using CenterFlux.flip_mul (decide (e.1.1 j.succ=0)) false _ _
  · simp [spatialDecimation,spatialElectricFlip,spatialSeamSign,h]

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

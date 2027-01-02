/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SpatialElectricSectors
import Mathlib.Tactic

/-! # The eight actual electric character components

Successive half-sums of the three commuting seam involutions give
the complete electric decomposition of every physical state.
This is the exact Hilbert-space character decomposition; no
numerical trace or uniform mass-gap estimate is asserted here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory InnerProductSpace Set
open scoped ENNReal NNReal InnerProductSpace
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge
variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)]
local notation "Ph" => (gaugeFixed (S:=S) (N:=2))

def electricHalf (j : Fin 4) (b : Bool) : Ph→ₗ[ℂ]Ph :=
  (1/2:ℂ) • (LinearMap.id + electricCharacter b • (electricPhysical j).toLinearMap)

theorem electricHalf_apply (j : Fin 4) (b : Bool) (f : Ph) :
    electricHalf j b f=(1/2:ℂ)•(f+electricCharacter b•electricPhysical j f) := rfl

theorem electricHalf_eigen (j : Fin 4) (b : Bool) (f : Ph) :
    electricPhysical j (electricHalf j b f)=electricCharacter b•electricHalf j b f := by
  rw [electricHalf_apply,map_smul,map_add,map_smul,electricPhysical_involutive]
  cases b <;> simp [electricCharacter,smul_add,smul_smul,add_comm]

theorem electricPhysical_half_commute (i j : Fin 4) (b : Bool) (f : Ph) :
    electricPhysical i (electricHalf j b f)=electricHalf j b (electricPhysical i f) := by
  rw [electricHalf_apply,electricHalf_apply,map_smul,map_add,map_smul,electricPhysical_commute]

theorem electricHalf_split (j : Fin 4) (f : Ph) :
    electricHalf j false f + electricHalf j true f=f := by
  simp only [electricHalf_apply,electricCharacter,Bool.false_eq_true,ite_false,ite_true,
    one_smul]
  rw [show (-1:ℂ)•electricPhysical j f = -electricPhysical j f from neg_one_smul ℂ (electricPhysical j f : Ph)]
  rw [←smul_add]
  have H : f+electricPhysical j f + (f + -electricPhysical j f)=f+f := by abel
  rw [H,←two_smul ℂ,smul_smul]
  norm_num

def electricWalshProject (e : ElectricLabel) (f : Ph) : Ph :=
  electricHalf 1 (e 0) (electricHalf 2 (e 1) (electricHalf 3 (e 2) f))

theorem electricWalshProject_mem (e : ElectricLabel) (f : Ph) :
    electricWalshProject e f∈electricSector e := by
  apply (mem_electricSector e _).2
  intro j
  fin_cases j
  · exact electricHalf_eigen 1 (e 0) _
  · change electricPhysical 2 (electricHalf 1 (e 0) (electricHalf 2 (e 1) _))=
      electricCharacter (e 1)•electricHalf 1 (e 0) (electricHalf 2 (e 1) _)
    rw [electricPhysical_half_commute,electricHalf_eigen,map_smul]
  · change electricPhysical 3 (electricHalf 1 (e 0) (electricHalf 2 (e 1) (electricHalf 3 (e 2) f)))=_
    rw [electricPhysical_half_commute,electricPhysical_half_commute,electricHalf_eigen,map_smul,map_smul]
    rfl

private def electricLabelEquiv : ElectricLabel ≃ Bool×Bool×Bool where
  toFun e := (e 0,e 1,e 2)
  invFun b := ![b.1,b.2.1,b.2.2]
  left_inv e := by funext i;fin_cases i <;> rfl
  right_inv b := by rcases b with ⟨a,b,c⟩;rfl

/-- All eight sectors exhaust the actual physical space. -/
theorem electricWalshProject_sum (f : Ph) :
    (∑ e : ElectricLabel,electricWalshProject e f)=f := by
  rw [← (electricLabelEquiv.symm.sum_comp (fun e=>electricWalshProject e f))]
  change (∑ b : Bool×Bool×Bool,
    electricHalf 1 b.1 (electricHalf 2 b.2.1 (electricHalf 3 b.2.2 f)))=f
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum (j : Fin 4) (x : Ph) : (∑ b : Bool,electricHalf j b x)=x := by
    rw [Fintype.sum_bool,add_comm]
    exact electricHalf_split j x
  calc
    _ = ∑ a : Bool,∑ b : Bool,electricHalf 1 a (electricHalf 2 b f) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [←map_sum,←map_sum,hsum]
    _ = ∑ a : Bool,electricHalf 1 a f := by
      apply Finset.sum_congr rfl
      intro a _
      rw [←map_sum,hsum]
    _ = f := hsum 1 f

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end

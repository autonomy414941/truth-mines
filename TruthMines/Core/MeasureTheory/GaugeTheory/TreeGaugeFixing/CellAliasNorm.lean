/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.CellAliasTransform
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianModes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact Parseval identity for the cell aliases -/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

theorem scalarWalsh_energy (u : Vertex→ℂ) :
    (∑ v,Complex.normSq (∑ l,(walshSign l v:ℂ)*u l))=
      16*(∑ l,Complex.normSq (u l)) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.normSq_eq_conj_mul_self]
  simp only [map_sum,map_mul,map_intCast]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  have h (m : Vertex) :
      (∑ v : Vertex,(walshSign l v:ℂ)*starRingEnd ℂ (u l)*((walshSign m v:ℂ)*u m)) =
        (if l=m then 16 else 0)*starRingEnd ℂ (u l)*u m := by
    rw [← walsh_orthogonal_complex l m,Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp_rw [h]
  rw [Finset.sum_eq_single l]
  · simp; ring
  · intro m _ hm
    simp [Ne.symm hm]
  · simp

theorem scalarAliasInverse_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : Vertex→ℂ) :
    (∑ v,Complex.normSq (scalarAliasInverse z u v))=∑ l,Complex.normSq (u l) := by
  unfold scalarAliasInverse
  simp only [Complex.normSq_mul]
  have hunit (v : Vertex) : Complex.normSq (phaseProduct z v)=1 := by
    rw [Complex.normSq_eq_norm_sq,phaseProduct_norm hz]
    norm_num
  simp_rw [hunit,mul_one]
  rw [← Finset.mul_sum,scalarWalsh_energy]
  norm_num [Complex.normSq_apply]
  ring

theorem aliasInverse_energy {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : FourierCell) :
    cellEnergy (aliasInverse z u)=cellEnergy u := by
  unfold cellEnergy fourierEnergy aliasInverse
  rw [Finset.sum_comm]
  simp_rw [scalarAliasInverse_energy hz]
  rw [Finset.sum_comm]

theorem scalarAliasInverse_add (z : FourierLink) (u w : Vertex→ℂ) :
    scalarAliasInverse z (u+w)=scalarAliasInverse z u+scalarAliasInverse z w := by
  funext v
  simp [scalarAliasInverse,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem aliasInverse_add (z : FourierLink) (u w : FourierCell) :
    aliasInverse z (u+w)=aliasInverse z u+aliasInverse z w := by
  funext v i
  exact congrFun (scalarAliasInverse_add z (fun l=>u l i) (fun l=>w l i)) v

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

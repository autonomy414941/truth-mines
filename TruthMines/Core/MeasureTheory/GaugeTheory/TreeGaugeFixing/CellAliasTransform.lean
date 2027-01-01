/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianSymbols
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.CellBlochBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Exact unitary sixteen-alias Fourier transform inside a cell

The binary Walsh matrix and unit Bloch phases give the true change of
coordinates from the 64 oriented links of the cell. In particular a
root-zero scalar potential corresponds exactly to gradient
coefficients whose unweighted sum is zero.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def walshSign (l v : Vertex) : ℤ :=
  ∏ i : Axis,if vertexBit l i ∧ vertexBit v i then -1 else 1

theorem walshSign_symm (l v : Vertex) : walshSign l v=walshSign v l := by
  unfold walshSign
  apply Finset.prod_congr rfl
  intro i _
  simp [and_comm]

theorem walshSign_root (l : Vertex) : walshSign l 0=1 := by
  revert l
  decide

private theorem walshSign_zero (l : Vertex) : walshSign 0 l=1 := by rw [walshSign_symm,walshSign_root]

/-- Integer orthogonality of the sixteen actual binary characters. -/
theorem walsh_orthogonal (l m : Vertex) :
    (∑ v : Vertex,walshSign l v*walshSign m v) = if l=m then 16 else 0 := by
  revert l m
  decide

theorem walsh_orthogonal_complex (l m : Vertex) :
    (∑ v : Vertex,(walshSign l v:ℂ)*(walshSign m v:ℂ)) = if l=m then 16 else 0 := by
  have h:=walsh_orthogonal l m
  exact_mod_cast h

def phaseProduct (z : FourierLink) (v : Vertex) : ℂ :=
  ∏ i : Axis,if vertexBit v i then z i else 1

theorem phaseProduct_root (z : FourierLink) : phaseProduct z 0=1 := by
  have h : ∀ i : Axis,vertexBit 0 i=false := by decide
  simp [phaseProduct,h]

theorem phaseProduct_norm {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : Vertex) :
    ‖phaseProduct z v‖=1 := by
  rw [phaseProduct,norm_prod]
  have h (i : Axis) : ‖if vertexBit v i then z i else 1‖=1 := by split <;> simp [hz i]
  simp [h]

theorem phaseProduct_star_mul {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : Vertex) :
    star (phaseProduct z v)*phaseProduct z v=1 := by
  change starRingEnd ℂ (phaseProduct z v)*phaseProduct z v=1
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phaseProduct_norm hz]
  norm_num

theorem phaseProduct_alias (z : FourierLink) (l v : Vertex) :
    phaseProduct (aliasPhase z l) v=(walshSign l v:ℂ)*phaseProduct z v := by
  rw [phaseProduct,phaseProduct,walshSign,Int.cast_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold aliasPhase
  cases h1 : vertexBit l i <;> cases h2 : vertexBit v i <;> simp_all

theorem cellStep_bit (v : Vertex) (a i : Axis) :
    vertexBit (cellStep v a) i=if i=a then !(vertexBit v i) else vertexBit v i := by
  revert v a i
  decide

theorem phaseProduct_step (z : FourierLink) (v : Vertex) (a : Axis) :
    (if vertexBit v a then z a^2 else 1)*phaseProduct z (cellStep v a) =
      z a*phaseProduct z v := by
  unfold phaseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hr : (∏ i∈Finset.univ.erase a,if vertexBit (cellStep v a) i then z i else 1)=
      ∏ i∈Finset.univ.erase a,if vertexBit v i then z i else 1 := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [cellStep_bit,(Finset.mem_erase.mp hi).1]
  rw [hr,cellStep_bit]
  simp only [ite_true]
  cases h : vertexBit v a <;> simp_all
  ring

/-- Inverse transform from alias coordinates to the literal cell vertices. -/
def scalarAliasInverse (z : FourierLink) (u : Vertex→ℂ) (v : Vertex) : ℂ :=
  (1/4:ℂ)*phaseProduct z v*(∑ l,((walshSign l v:ℤ):ℂ)*u l)

def scalarAliasForward (z : FourierLink) (u : Vertex→ℂ) (l : Vertex) : ℂ :=
  (1/4:ℂ)*(∑ v,star (phaseProduct z v)*((walshSign l v:ℤ):ℂ)*u v)

theorem scalarAliasInverse_eq (z : FourierLink) (u : Vertex→ℂ) (v : Vertex) :
    scalarAliasInverse z u v=(1/4:ℂ)*(∑ l,phaseProduct (aliasPhase z l) v*u l) := by
  unfold scalarAliasInverse
  rw [Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [phaseProduct_alias]
  ring

theorem scalarAliasInverse_forward {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : Vertex→ℂ) :
    scalarAliasInverse z (scalarAliasForward z u)=u := by
  funext v
  unfold scalarAliasInverse scalarAliasForward
  have h (l : Vertex) :
      (walshSign l v:ℂ)*((1/4:ℂ)*∑ w,star (phaseProduct z w)*(walshSign l w:ℂ)*u w) =
        (1/4:ℂ)*∑ w,(walshSign l v:ℂ)*(walshSign l w:ℂ)*(star (phaseProduct z w)*u w) := by
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    ring
  simp_rw [h,← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have ho (w : Vertex) :
      (∑ l : Vertex,(walshSign l v:ℂ)*(walshSign l w:ℂ))=if v=w then 16 else 0 := by
    simp_rw [walshSign_symm _ v,walshSign_symm _ w]
    exact walsh_orthogonal_complex v w
  simp_rw [ho]
  rw [Finset.sum_eq_single v]
  · simp
    have hstar := phaseProduct_star_mul hz v
    change starRingEnd ℂ (phaseProduct z v)*phaseProduct z v=1 at hstar
    linear_combination u v*hstar
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

theorem scalarAliasInverse_root (z : FourierLink) (u : Vertex→ℂ) :
    scalarAliasInverse z u 0=(1/4:ℂ)*(∑ l,u l) := by
  simp [scalarAliasInverse,phaseProduct_root,walshSign_root]

def aliasInverse (z : FourierLink) (v : FourierCell) : FourierCell :=
  fun x i=>scalarAliasInverse z (fun l=>v l i) x

def aliasForward (z : FourierLink) (v : FourierCell) : FourierCell :=
  fun l i=>scalarAliasForward z (fun x=>v x i) l

theorem aliasInverse_forward {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : FourierCell) :
    aliasInverse z (aliasForward z v)=v := by
  funext x i
  exact congrFun (scalarAliasInverse_forward hz (fun j=>v j i)) x

/-- The transform of a zero-sum longitudinal variation is the actual
root-pinned Bloch gradient, with no toron direction silently removed. -/
theorem aliasInverse_gradient (z : FourierLink) (u : Vertex→ℂ) (v : Vertex) (i : Axis) :
    aliasInverse z (fun l=>fun j=>fineGradient (aliasPhase z l) j*u l) v i =
      (if vertexBit v i then z i^2 else 1)*scalarAliasInverse z u (cellStep v i)-
        scalarAliasInverse z u v := by
  unfold aliasInverse
  rw [scalarAliasInverse_eq,scalarAliasInverse_eq,scalarAliasInverse_eq]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  have h := phaseProduct_step (aliasPhase z l) v i
  rw [aliasPhase_square] at h
  unfold fineGradient
  linear_combination -(1/4:ℂ)*u l*h

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BalancedCellTree
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.LatticeCochains
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exact alias-fiber algebra for the 81-shift blocked Hessian

The sixteen aliases are the actual binary cell vertices. Each alias
either keeps or exchanges the two half-angle squares in that coordinate.
The Shapley polynomial and the pairwise four-fiber identities are
verified as polynomial identities over the full real domain, not at a
finite set of test momenta. The two transverse/longitudinal coupling
caps are consequently the exact rational 3/8 and 73/72.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
open Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

open Wegner

def aliasC (s : Axis→ℝ) (l : Vertex) (i : Axis) : ℝ :=
  if vertexBit l i then s i else 1-s i

def aliasS (s : Axis→ℝ) (l : Vertex) (i : Axis) : ℝ :=
  1-aliasC s l i

def baseU (s : Axis→ℝ) (i : Axis) : ℝ := 4*s i*(1-s i)

def aliasAv (s : Axis→ℝ) (l : Vertex) : ℝ := ∏ i : Axis,aliasC s l i

def aliasSigma (s : Axis→ℝ) (l : Vertex) : ℝ := ∑ i : Axis,aliasS s l i

theorem aliasC_nonneg (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1)
    (l : Vertex) (i : Axis) : 0≤aliasC s l i := by
  unfold aliasC
  split <;> linarith [hs i,hs' i]

theorem aliasC_le_one (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1)
    (l : Vertex) (i : Axis) : aliasC s l i≤1 := by
  unfold aliasC
  split <;> linarith [hs i,hs' i]

theorem aliasS_nonneg (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1)
    (l : Vertex) (i : Axis) : 0≤aliasS s l i := sub_nonneg.mpr (aliasC_le_one s hs hs' l i)

theorem aliasSC (s : Axis→ℝ) (l : Vertex) (i : Axis) :
    aliasS s l i*aliasC s l i=baseU s i/4 := by
  unfold aliasS aliasC baseU
  split <;> ring

theorem aliasSigma_lower (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1)
    (l : Vertex) : (∑ i,baseU s i)/4≤aliasSigma s l := by
  unfold aliasSigma
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i _
  rw [← aliasSC s l i]
  exact mul_le_of_le_one_right (aliasS_nonneg s hs hs' l i) (aliasC_le_one s hs hs' l i)

theorem baseU_nonneg (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) (i : Axis) :
    0≤baseU s i := by unfold baseU;exact mul_nonneg (mul_nonneg (by norm_num) (hs i)) (by linarith [hs' i])

theorem baseU_le_one (s : Axis→ℝ) (i : Axis) : baseU s i≤1 := by
  unfold baseU
  nlinarith [sq_nonneg (2*s i-1)]

private theorem axis_univ : (Finset.univ : Finset Axis) = {0,1,2,3} := by decide

private theorem all_planes : (Finset.univ : Finset PlaneAxes) =
    {⟨(0,1),by decide⟩,⟨(0,2),by decide⟩,⟨(0,3),by decide⟩,
      ⟨(1,2),by decide⟩,⟨(1,3),by decide⟩,⟨(2,3),by decide⟩} := by decide

def pairOthers (p : PlaneAxes) : Finset Axis := Finset.univ \ planeAxesSet p

private theorem eraseAxis0 : (Finset.univ : Finset Axis).erase 0 = {1,2,3} := by decide
private theorem eraseAxis1 : (Finset.univ : Finset Axis).erase 1 = {0,2,3} := by decide
private theorem eraseAxis2 : (Finset.univ : Finset Axis).erase 2 = {0,1,3} := by decide
private theorem eraseAxis3 : (Finset.univ : Finset Axis).erase 3 = {0,1,2} := by decide
private theorem pairOthers01 : pairOthers ⟨(0,1),by decide⟩ = {2,3} := by decide
private theorem pairOthers02 : pairOthers ⟨(0,2),by decide⟩ = {1,3} := by decide
private theorem pairOthers03 : pairOthers ⟨(0,3),by decide⟩ = {1,2} := by decide
private theorem pairOthers12 : pairOthers ⟨(1,2),by decide⟩ = {0,3} := by decide
private theorem pairOthers13 : pairOthers ⟨(1,3),by decide⟩ = {0,2} := by decide
private theorem pairOthers23 : pairOthers ⟨(2,3),by decide⟩ = {0,1} := by decide
private theorem vertex_univ : (Finset.univ : Finset Vertex) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide

def shapley (c : Axis→ℝ) (i : Axis) : ℝ :=
  1/16+(∑ j∈Finset.univ.erase i,c j)/48+
    (∑ p : PlaneAxes, if i∈planeAxesSet p then 0 else c p.1.1*c p.1.2)/48+
    (∏ j∈Finset.univ.erase i,c j)/16

def shapleyRest (c : Axis→ℝ) (p : PlaneAxes) : ℝ :=
  (1+(∑ i∈pairOthers p,c i)+3*(∏ i∈pairOthers p,c i))/48

private theorem eraseAxisExplicit0 : ({0,1,2,3} : Finset Axis).erase 0 = {1,2,3} := by decide
private theorem eraseAxisExplicit1 : ({0,1,2,3} : Finset Axis).erase 1 = {0,2,3} := by decide
private theorem eraseAxisExplicit2 : ({0,1,2,3} : Finset Axis).erase 2 = {0,1,3} := by decide
private theorem eraseAxisExplicit3 : ({0,1,2,3} : Finset Axis).erase 3 = {0,1,2} := by decide

theorem shapley_partition (c : Axis→ℝ) :
    (∏ i : Axis,c i)+(∑ i : Axis,4*(1-c i)*shapley c i)=1 := by
  simp [shapley,all_planes,planeAxesSet,eraseAxisExplicit1,eraseAxisExplicit2,eraseAxisExplicit3,axis_univ]
  ring

private theorem shapley_difference_01 (c : Axis→ℝ) :
    shapley c (⟨(0,1),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(0,1),by decide⟩ : PlaneAxes).1.2=(c (⟨(0,1),by decide⟩ : PlaneAxes).1.2-c (⟨(0,1),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(0,1),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis0,eraseAxis1,pairOthers01]
  ring

private theorem shapley_difference_02 (c : Axis→ℝ) :
    shapley c (⟨(0,2),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(0,2),by decide⟩ : PlaneAxes).1.2=(c (⟨(0,2),by decide⟩ : PlaneAxes).1.2-c (⟨(0,2),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(0,2),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis0,eraseAxis2,pairOthers02]
  ring

private theorem shapley_difference_03 (c : Axis→ℝ) :
    shapley c (⟨(0,3),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(0,3),by decide⟩ : PlaneAxes).1.2=(c (⟨(0,3),by decide⟩ : PlaneAxes).1.2-c (⟨(0,3),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(0,3),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis0,eraseAxis3,pairOthers03]
  ring

private theorem shapley_difference_12 (c : Axis→ℝ) :
    shapley c (⟨(1,2),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(1,2),by decide⟩ : PlaneAxes).1.2=(c (⟨(1,2),by decide⟩ : PlaneAxes).1.2-c (⟨(1,2),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(1,2),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis1,eraseAxis2,pairOthers12]
  ring

private theorem shapley_difference_13 (c : Axis→ℝ) :
    shapley c (⟨(1,3),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(1,3),by decide⟩ : PlaneAxes).1.2=(c (⟨(1,3),by decide⟩ : PlaneAxes).1.2-c (⟨(1,3),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(1,3),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis1,eraseAxis3,pairOthers13]
  ring

private theorem shapley_difference_23 (c : Axis→ℝ) :
    shapley c (⟨(2,3),by decide⟩ : PlaneAxes).1.1-shapley c (⟨(2,3),by decide⟩ : PlaneAxes).1.2=(c (⟨(2,3),by decide⟩ : PlaneAxes).1.2-c (⟨(2,3),by decide⟩ : PlaneAxes).1.1)*shapleyRest c (⟨(2,3),by decide⟩ : PlaneAxes) := by
  simp [shapley,shapleyRest,all_planes,planeAxesSet,eraseAxis2,eraseAxis3,pairOthers23]
  ring

theorem shapley_difference (c : Axis→ℝ) (p : PlaneAxes) :
    shapley c p.1.1-shapley c p.1.2=(c p.1.2-c p.1.1)*shapleyRest c p := by
  have hp : p∈(Finset.univ : Finset PlaneAxes) := Finset.mem_univ _
  rw [all_planes] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact shapley_difference_01 c
  · exact shapley_difference_02 c
  · exact shapley_difference_03 c
  · exact shapley_difference_12 c
  · exact shapley_difference_13 c
  · exact shapley_difference_23 c

/-- First exact pairwise alias sum, including the two unchanged axes. -/
private theorem aliasPartA_pair_identity_01 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(0,1),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,1),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,1),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,1),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,1),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(0,1),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers01,vertex_univ,axis_univ,vertexBit]
  ring

private theorem aliasPartA_pair_identity_02 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(0,2),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,2),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,2),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,2),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,2),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(0,2),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers02,vertex_univ,axis_univ,vertexBit]
  ring

private theorem aliasPartA_pair_identity_03 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(0,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,3),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(0,3),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(0,3),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers03,vertex_univ,axis_univ,vertexBit]
  ring

private theorem aliasPartA_pair_identity_12 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(1,2),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(1,2),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(1,2),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(1,2),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(1,2),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(1,2),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers12,vertex_univ,axis_univ,vertexBit]
  ring

private theorem aliasPartA_pair_identity_13 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(1,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(1,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(1,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(1,3),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(1,3),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(1,3),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers13,vertex_univ,axis_univ,vertexBit]
  ring

private theorem aliasPartA_pair_identity_23 (s : Axis→ℝ) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l (⟨(2,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(2,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(2,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(2,3),by decide⟩ : PlaneAxes).1.2)^2) =
      baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.2/64*
        (baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.1+baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.2-2*baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.1*baseU s (⟨(2,3),by decide⟩ : PlaneAxes).1.2)*
        (∏ i∈pairOthers (⟨(2,3),by decide⟩ : PlaneAxes),(1-baseU s i/2)) := by
  norm_num [aliasAv,aliasS,aliasC,baseU,pairOthers23,vertex_univ,axis_univ,vertexBit]
  ring

theorem aliasPartA_pair_identity (s : Axis→ℝ) (p : PlaneAxes) :
    (∑ l : Vertex, (aliasAv s l)^2*aliasS s l p.1.1*aliasS s l p.1.2*
      (aliasC s l p.1.1-aliasC s l p.1.2)^2) =
      baseU s p.1.1*baseU s p.1.2/64*
        (baseU s p.1.1+baseU s p.1.2-2*baseU s p.1.1*baseU s p.1.2)*
        (∏ i∈pairOthers p,(1-baseU s i/2)) := by
  have hp : p∈(Finset.univ : Finset PlaneAxes) := Finset.mem_univ _
  rw [all_planes] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact aliasPartA_pair_identity_01 s
  · exact aliasPartA_pair_identity_02 s
  · exact aliasPartA_pair_identity_03 s
  · exact aliasPartA_pair_identity_12 s
  · exact aliasPartA_pair_identity_13 s
  · exact aliasPartA_pair_identity_23 s

def partBPair (u : Axis→ℝ) (p : PlaneAxes) : ℝ :=
  (5/256-17/4608*(∑ i∈pairOthers p,u i)+9/9216*(∏ i∈pairOthers p,u i))*
    ((u p.1.1+u p.1.2)/4-u p.1.1*u p.1.2/2)

/-- Second true four-fiber identity, factoring the two disjoint pairs
of coordinates. -/
private theorem aliasPartB_pair_identity_01 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(0,1),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,1),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,1),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,1),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(0,1),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(0,1),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers01,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

private theorem aliasPartB_pair_identity_02 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(0,2),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,2),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,2),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,2),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(0,2),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(0,2),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers02,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

private theorem aliasPartB_pair_identity_03 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(0,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(0,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(0,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(0,3),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(0,3),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(0,3),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers03,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

private theorem aliasPartB_pair_identity_12 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(1,2),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(1,2),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(1,2),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(1,2),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(1,2),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(1,2),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers12,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

private theorem aliasPartB_pair_identity_13 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(1,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(1,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(1,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(1,3),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(1,3),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(1,3),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers13,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

private theorem aliasPartB_pair_identity_23 (s : Axis→ℝ) :
    (∑ l : Vertex, aliasS s l (⟨(2,3),by decide⟩ : PlaneAxes).1.1*aliasS s l (⟨(2,3),by decide⟩ : PlaneAxes).1.2*
      (aliasC s l (⟨(2,3),by decide⟩ : PlaneAxes).1.1-aliasC s l (⟨(2,3),by decide⟩ : PlaneAxes).1.2)^2*(shapleyRest (aliasC s l) (⟨(2,3),by decide⟩ : PlaneAxes))^2) =
        partBPair (baseU s) (⟨(2,3),by decide⟩ : PlaneAxes) := by
  norm_num [aliasS,aliasC,baseU,pairOthers23,vertex_univ,axis_univ,vertexBit,shapleyRest,partBPair]
  ring

theorem aliasPartB_pair_identity (s : Axis→ℝ) (p : PlaneAxes) :
    (∑ l : Vertex, aliasS s l p.1.1*aliasS s l p.1.2*
      (aliasC s l p.1.1-aliasC s l p.1.2)^2*(shapleyRest (aliasC s l) p)^2) =
        partBPair (baseU s) p := by
  have hp : p∈(Finset.univ : Finset PlaneAxes) := Finset.mem_univ _
  rw [all_planes] at hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  · exact aliasPartB_pair_identity_01 s
  · exact aliasPartB_pair_identity_02 s
  · exact aliasPartB_pair_identity_03 s
  · exact aliasPartB_pair_identity_12 s
  · exact aliasPartB_pair_identity_13 s
  · exact aliasPartB_pair_identity_23 s

theorem pairProducts_le_three_eighth (u : Axis→ℝ) :
    (∑ p : PlaneAxes,u p.1.1*u p.1.2)≤3/8*(∑ i,u i)^2 := by
  simp [all_planes,Fin.sum_univ_succ]
  nlinarith [sq_nonneg (u 0-u 1),sq_nonneg (u 0-u 2),sq_nonneg (u 0-u 3),
    sq_nonneg (u 1-u 2),sq_nonneg (u 1-u 3),sq_nonneg (u 2-u 3)]

theorem aliasPartA_cap (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1)
    (hpos : 0<∑ i,baseU s i) :
    64/(∑ i,baseU s i)^2*
      (∑ l : Vertex, ∑ p : PlaneAxes,(aliasAv s l)^2*aliasS s l p.1.1*aliasS s l p.1.2*
        (aliasC s l p.1.1-aliasC s l p.1.2)^2) ≤ 3/8 := by
  rw [Finset.sum_comm]
  simp_rw [aliasPartA_pair_identity]
  have hU (i : Axis) : 0≤baseU s i := baseU_nonneg s hs hs' i
  have hU' (i : Axis) : baseU s i≤1 := baseU_le_one s i
  have hpair (p : PlaneAxes) :
      baseU s p.1.1*baseU s p.1.2/64*
      (baseU s p.1.1+baseU s p.1.2-2*baseU s p.1.1*baseU s p.1.2)*
        (∏ i∈pairOthers p,(1-baseU s i/2)) ≤ baseU s p.1.1*baseU s p.1.2/64 := by
    let a := baseU s p.1.1
    let b := baseU s p.1.2
    have ha : 0≤a := hU _
    have hb : 0≤b := hU _
    have ha' : a≤1 := hU' _
    have hb' : b≤1 := hU' _
    have hc : 0≤a+b-2*a*b := by nlinarith [mul_nonneg ha (sub_nonneg.mpr hb'),mul_nonneg hb (sub_nonneg.mpr ha')]
    have hc' : a+b-2*a*b≤1 := by nlinarith [mul_nonneg ha hb,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
    have hrest : 0≤(∏ i∈pairOthers p,(1-baseU s i/2)) :=
      Finset.prod_nonneg (fun i _ => by linarith [hU' i])
    have hrest' : (∏ i∈pairOthers p,(1-baseU s i/2))≤1 :=
      by
        calc
          _ ≤ ∏ _i∈pairOthers p, (1:ℝ) :=
            Finset.prod_le_prod₀ (fun i _ => by linarith [hU' i])
              (fun i _ => by linarith [hU i])
          _ = _ := by simp
    change (a*b/64)*(a+b-2*a*b)*(∏ i∈pairOthers p,(1-baseU s i/2))≤a*b/64
    exact ((mul_le_of_le_one_right (by positivity) hrest').trans (mul_le_of_le_one_right (by positivity) hc'))
  have hsum := Finset.sum_le_sum (fun p (_ : p∈Finset.univ) => hpair p)
  rw [← Finset.sum_div] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hh := pairProducts_le_three_eighth (baseU s)
  have hn : 0<(∑ i,baseU s i)^2 := by positivity
  -- Cancel the positive denominator explicitly in the inequality.
  field_simp [hn.ne']
  nlinarith

def partBPolynomial (u : Axis→ℝ) : ℝ := 64*∑ p : PlaneAxes,partBPair u p

def cornerCoordinates (l : Vertex) (i : Axis) : ℝ := if vertexBit l i then 1 else 0

private theorem partBPolynomial_expanded (u : Axis→ℝ) :
    partBPolynomial u = 64*((5/256-17/4608*(u 2+u 3)+9/9216*(u 2*u 3))*((u 0+u 1)/4-u 0*u 1/2) +
      (5/256-17/4608*(u 1+u 3)+9/9216*(u 1*u 3))*((u 0+u 2)/4-u 0*u 2/2) +
      (5/256-17/4608*(u 1+u 2)+9/9216*(u 1*u 2))*((u 0+u 3)/4-u 0*u 3/2) +
      (5/256-17/4608*(u 0+u 3)+9/9216*(u 0*u 3))*((u 1+u 2)/4-u 1*u 2/2) +
      (5/256-17/4608*(u 0+u 2)+9/9216*(u 0*u 2))*((u 1+u 3)/4-u 1*u 3/2) +
      (5/256-17/4608*(u 0+u 1)+9/9216*(u 0*u 1))*((u 2+u 3)/4-u 2*u 3/2)) := by
  simp [partBPolynomial,partBPair,all_planes,pairOthers01,pairOthers02,pairOthers03,pairOthers12,pairOthers13,pairOthers23]
  ring

private theorem partB_affine (u : Axis→ℝ) (i : Axis) :
    partBPolynomial u =
      (1-u i)*partBPolynomial (Function.update u i 0)+u i*partBPolynomial (Function.update u i 1) := by
  fin_cases i <;>
    norm_num [partBPolynomial,partBPair,all_planes,pairOthers01,pairOthers02,pairOthers03,pairOthers12,pairOthers13,pairOthers23,Function.update] <;> ring

private theorem partB_round (u : Axis→ℝ) (i : Axis) (h0 : 0≤u i) (h1 : u i≤1) :
    ∃ b : ℝ, (b=0∨b=1) ∧ partBPolynomial u≤partBPolynomial (Function.update u i b) := by
  rw [partB_affine u i]
  by_cases h : partBPolynomial (Function.update u i 0)≤partBPolynomial (Function.update u i 1)
  · refine ⟨1,Or.inr rfl,?_⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · refine ⟨0,Or.inl rfl,?_⟩
    have h' := le_of_not_ge h
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h')]

private theorem partB_corner_0 : partBPolynomial (cornerCoordinates 0)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_1 : partBPolynomial (cornerCoordinates 1)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_2 : partBPolynomial (cornerCoordinates 2)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_3 : partBPolynomial (cornerCoordinates 3)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_4 : partBPolynomial (cornerCoordinates 4)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_5 : partBPolynomial (cornerCoordinates 5)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_6 : partBPolynomial (cornerCoordinates 6)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_7 : partBPolynomial (cornerCoordinates 7)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_8 : partBPolynomial (cornerCoordinates 8)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_9 : partBPolynomial (cornerCoordinates 9)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_10 : partBPolynomial (cornerCoordinates 10)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_11 : partBPolynomial (cornerCoordinates 11)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_12 : partBPolynomial (cornerCoordinates 12)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_13 : partBPolynomial (cornerCoordinates 13)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_14 : partBPolynomial (cornerCoordinates 14)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

private theorem partB_corner_15 : partBPolynomial (cornerCoordinates 15)≤73/72 := by
  rw [partBPolynomial_expanded]
  norm_num [cornerCoordinates,vertexBit]

theorem partB_corner_cap (l : Vertex) : partBPolynomial (cornerCoordinates l)≤73/72 := by
  have h : l∈(Finset.univ : Finset Vertex) := Finset.mem_univ _
  rw [vertex_univ] at h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact partB_corner_0
  · exact partB_corner_1
  · exact partB_corner_2
  · exact partB_corner_3
  · exact partB_corner_4
  · exact partB_corner_5
  · exact partB_corner_6
  · exact partB_corner_7
  · exact partB_corner_8
  · exact partB_corner_9
  · exact partB_corner_10
  · exact partB_corner_11
  · exact partB_corner_12
  · exact partB_corner_13
  · exact partB_corner_14
  · exact partB_corner_15

theorem partBPolynomial_cap (u : Axis→ℝ) (hu : ∀ i,0≤u i) (hu' : ∀ i,u i≤1) :
    partBPolynomial u≤73/72 := by
  obtain ⟨b0,hb0,h0⟩ := partB_round u 0 (hu 0) (hu' 0)
  let u0 := Function.update u 0 b0
  obtain ⟨b1,hb1,h1⟩ := partB_round u0 1 (by simpa [u0] using hu 1) (by simpa [u0] using hu' 1)
  let u1 := Function.update u0 1 b1
  obtain ⟨b2,hb2,h2⟩ := partB_round u1 2 (by simpa [u1,u0] using hu 2) (by simpa [u1,u0] using hu' 2)
  let u2 := Function.update u1 2 b2
  obtain ⟨b3,hb3,h3⟩ := partB_round u2 3 (by simpa [u2,u1,u0] using hu 3) (by simpa [u2,u1,u0] using hu' 3)
  let u3 := Function.update u2 3 b3
  have h := h0.trans (h1.trans (h2.trans h3))
  refine h.trans ?_
  rcases hb0 with rfl|rfl <;> rcases hb1 with rfl|rfl <;>
    rcases hb2 with rfl|rfl <;> rcases hb3 with rfl|rfl
  · convert partB_corner_0 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_1 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_2 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_3 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_4 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_5 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_6 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_7 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_8 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_9 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_10 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_11 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_12 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_13 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_14 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]
  · convert partB_corner_15 using 1
    congr 1
    funext i
    fin_cases i <;> norm_num [u3,u2,u1,u0,cornerCoordinates,vertexBit,Function.update]

theorem aliasPartB_cap (s : Axis→ℝ) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤1) :
    64*(∑ l : Vertex,∑ p : PlaneAxes,aliasS s l p.1.1*aliasS s l p.1.2*
      (aliasC s l p.1.1-aliasC s l p.1.2)^2*(shapleyRest (aliasC s l) p)^2) ≤ 73/72 := by
  rw [Finset.sum_comm]
  simp_rw [aliasPartB_pair_identity]
  exact partBPolynomial_cap _ (baseU_nonneg s hs hs') (baseU_le_one s)

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

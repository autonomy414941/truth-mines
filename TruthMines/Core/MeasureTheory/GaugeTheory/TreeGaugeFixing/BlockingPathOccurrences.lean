/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianActivePaths
import Mathlib.Tactic

/-! # Unsigned link occurrences of the genuine active blocking paths

A path first moves through the nonzero shift coordinates, then takes
the two central steps in direction μ, then returns through the reverse
shift order. Counts are at the *positive* origin of each traversed fine
link; negative traversals are counted positively, with multiplicity.
They are not the signed Laurent coefficients of the linear block.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

abbrev FinePoint := Axis→ℤ

def shiftPoint (m : ShiftVector) : FinePoint := fun i=>stepSign (m i)

def moveFine (x : FinePoint) (μ : Axis) (d : ℤ) : FinePoint :=
  fun i=>x i+if i=μ then d else 0

/-- The actual fine-cell reduction modulo two, in the existing
lexicographic binary vertex numbering. -/
def fineParity (x : FinePoint) : Vertex :=
  ⟨(∑ i : Axis,(if x i % 2=0 then 0 else 2^(3-i.val)))%16,Nat.mod_lt _ (by decide)⟩

theorem fineParity_move_two (x : FinePoint) (μ : Axis) :
    fineParity (moveFine x μ 2)=fineParity x := by
  have h : (∑ i : Axis,(if moveFine x μ 2 i % 2=0 then 0 else 2^(3-i.val)))=
      ∑ i : Axis,(if x i % 2=0 then 0 else 2^(3-i.val)) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i=μ
    · simp [moveFine,hi]
    · simp [moveFine,hi]
  apply Fin.ext
  exact congrArg (fun n : ℕ=>n%16) h

/-- Positive-link origin on the forward shortest connector. -/
def forwardPositiveOrigin (m : ShiftVector) (p : ActiveOrderKey) (j : Axis) : FinePoint :=
  fun i=>(if p (i,j) then stepSign (m i) else 0)+if i=j then min 0 (stepSign (m j)) else 0

/-- Positive-link origin on the returning connector: before traversing
-j, the earlier forward coordinates and j itself remain shifted. -/
def returnPositiveOrigin (m : ShiftVector) (p : ActiveOrderKey) (μ j : Axis) : FinePoint :=
  fun i=>(if p (i,j) || decide (i=j) then stepSign (m i) else 0)+
    (if i=j then min 0 (-stepSign (m j)) else 0)+(if i=μ then 2 else 0)

theorem activeKey_diagonal (m : ShiftVector) (o : AxisOrder) (j : Axis) :
    activeKey m o (j,j)=false := by simp [activeKey]

theorem activeKey_mem_diagonal {m : ShiftVector} {p : ActiveOrderKey} (hp : p∈activeKeys m) (j : Axis) :
    p (j,j)=false := by
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hp
  exact activeKey_diagonal m o j

theorem forwardPositiveOrigin_eq {m : ShiftVector} {p : ActiveOrderKey} (hp : p∈activeKeys m)
    (j : Axis) : forwardPositiveOrigin m p j=shiftPoint (activePrefix m p j) := by
  funext i
  by_cases hi : i=j
  · subst i
    unfold forwardPositiveOrigin shiftPoint activePrefix
    simp only [activeKey_mem_diagonal hp j,Bool.false_eq_true,ite_false,eq_self,true_and,ite_true,zero_add]
    generalize m j=d
    fin_cases d <;> norm_num [stepSign]
  · unfold forwardPositiveOrigin shiftPoint activePrefix
    cases p (i,j) <;> simp [hi,stepSign]

theorem returnPositiveOrigin_eq {m : ShiftVector} {p : ActiveOrderKey} (hp : p∈activeKeys m)
    (μ j : Axis) : returnPositiveOrigin m p μ j=moveFine (forwardPositiveOrigin m p j) μ 2 := by
  funext i
  by_cases hi : i=j
  · subst i
    simp only [returnPositiveOrigin,forwardPositiveOrigin,moveFine,activeKey_mem_diagonal hp j,
      Bool.false_or,decide_true,ite_true,Bool.false_eq_true,ite_false,zero_add]
    generalize stepSign (m j)=s
    have h : s+min 0 (-s)=min 0 s := by
      by_cases hs : 0≤s
      · rw [min_eq_right (by linarith : -s≤0),min_eq_left hs];ring
      · rw [min_eq_left (by linarith : 0≤ -s),min_eq_right (by linarith : s≤0)]
        ring
    rw [h]
  · unfold returnPositiveOrigin forwardPositiveOrigin moveFine
    simp [hi]

/-- A traversal contributes one to its actual positive-origin cell row. -/
def unsignedLinkHit (x : FinePoint) (j : Axis) (e : CellEdge) : ℤ :=
  if j=e.2 ∧ fineParity x=e.1 then 1 else 0

def centralPathHits (m : ShiftVector) (e : CellEdge) : ℤ :=
  unsignedLinkHit (shiftPoint m) e.2 e+
    unsignedLinkHit (moveFine (shiftPoint m) e.2 1) e.2 e

def connectorPathHit (m : ShiftVector) (p : ActiveOrderKey) (e : CellEdge) : ℤ :=
  if m e.2≠1 then unsignedLinkHit (shiftPoint (activePrefix m p e.2)) e.2 e else 0

def pathOccurrenceCount (m : ShiftVector) (p : ActiveOrderKey) (μ : Axis) (e : CellEdge) : ℤ :=
  unsignedLinkHit (shiftPoint m) μ e+
    unsignedLinkHit (moveFine (shiftPoint m) μ 1) μ e+
    ∑ j : Axis,if m j≠1 then
      unsignedLinkHit (forwardPositiveOrigin m p j) j e+
        unsignedLinkHit (returnPositiveOrigin m p μ j) j e else 0

theorem pathOccurrenceCount_nonneg (m : ShiftVector) (p : ActiveOrderKey) (μ : Axis) (e : CellEdge) :
    0≤pathOccurrenceCount m p μ e := by
  have hh (x : FinePoint) (j : Axis) : 0≤unsignedLinkHit x j e := by
    unfold unsignedLinkHit
    split <;> norm_num
  unfold pathOccurrenceCount
  apply add_nonneg (add_nonneg (hh _ _) (hh _ _))
  apply Finset.sum_nonneg
  intro j _
  split
  · exact add_nonneg (hh _ _) (hh _ _)
  · norm_num

/-- Both connector traversals have the same positive-origin cell
modulo two, even though their orientations are opposite. -/
theorem pathOccurrenceCount_eq {m : ShiftVector} {p : ActiveOrderKey} (hp : p∈activeKeys m)
    (μ : Axis) (e : CellEdge) :
    pathOccurrenceCount m p μ e=(if μ=e.2 then centralPathHits m e else 0)+2*connectorPathHit m p e := by
  unfold pathOccurrenceCount
  have hcentral : unsignedLinkHit (shiftPoint m) μ e+
      unsignedLinkHit (moveFine (shiftPoint m) μ 1) μ e =
      if μ=e.2 then centralPathHits m e else 0 := by
    by_cases h : μ=e.2
    · rw [h]
      simp [centralPathHits]
    · simp [unsignedLinkHit,h]
  rw [hcentral,Finset.sum_eq_single e.2]
  · by_cases h : m e.2≠1
    · rw [ite_eq_left h,returnPositiveOrigin_eq hp,forwardPositiveOrigin_eq hp,connectorPathHit,ite_eq_left h]
      simp only [unsignedLinkHit,fineParity_move_two,eq_self,true_and]
      ring
    · simp [connectorPathHit,h]
  · intro j _ hj
    simp [unsignedLinkHit,hj]
  · simp

theorem pathOccurrenceCount_sum_direction {m : ShiftVector} {p : ActiveOrderKey} (hp : p∈activeKeys m)
    (e : CellEdge) :
    (∑ μ : Axis,pathOccurrenceCount m p μ e)=centralPathHits m e+8*connectorPathHit m p e := by
  simp_rw [pathOccurrenceCount_eq hp]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const]
  norm_num [Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Actual geometric length, including both traversals of every active
shift direction and the two central edges. -/
def blockingPathLength (m : ShiftVector) : ℕ := 2*activeCount m+2

theorem unsignedLinkHit_sum (x : FinePoint) (j : Axis) :
    (∑ e : CellEdge,unsignedLinkHit x j e)=1 := by
  rw [Finset.sum_eq_single (fineParity x,j)]
  · simp [unsignedLinkHit]
  · intro e _ he
    have hn : ¬(j=e.2 ∧ fineParity x=e.1) := by
      rintro ⟨h1,h2⟩
      apply he
      exact Prod.ext h2.symm h1.symm
    simp [unsignedLinkHit,hn]
  · simp

/-- The full unsigned occurrence measure has precisely the geometric
path length, so the moment below is a moment of actual traversals. -/
theorem pathOccurrenceCount_sum_edges (m : ShiftVector) (p : ActiveOrderKey) (μ : Axis) :
    (∑ e : CellEdge,pathOccurrenceCount m p μ e)=(blockingPathLength m:ℤ) := by
  unfold pathOccurrenceCount
  simp only [Finset.sum_add_distrib,unsignedLinkHit_sum]
  rw [Finset.sum_comm]
  have h : (∑ j : Axis,∑ e : CellEdge,
      if m j≠1 then unsignedLinkHit (forwardPositiveOrigin m p j) j e+
        unsignedLinkHit (returnPositiveOrigin m p μ j) j e else 0)=
        ∑ j : Axis,if m j≠1 then 2 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : m j≠1
    · simp [hj,Finset.sum_add_distrib,unsignedLinkHit_sum]
    · simp [hj]
  rw [h]
  unfold blockingPathLength activeCount
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,←Finset.sum_filter]
  simp
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

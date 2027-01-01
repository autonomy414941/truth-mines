/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianPathSymbol
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The 633 genuine active shortest paths

Zero-shift axes are omitted from the order. The cardinal of every
fiber of the full-permutation-to-active-order map is exactly 24/k!,
and the original integer weight is recovered. This verifies the
equivalence between the padding used in LaurentAlgebra and the
original 633-path definition.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

abbrev ActiveOrderKey := Axis×Axis→Bool

def maskKey (l : Vertex) (o : AxisOrder) : ActiveOrderKey :=
  fun p=>vertexBit l p.1 && vertexBit l p.2 && decide (axisRank o p.1<axisRank o p.2)

def maskCount (l : Vertex) : ℕ := (Finset.univ.filter fun i : Axis=>vertexBit l i=true).card

def maskFiber (l : Vertex) (o : AxisOrder) : Finset AxisOrder :=
  Finset.univ.filter fun r=>maskKey l r=maskKey l o

set_option maxRecDepth 2000 in
private theorem maskFiber_0 (o : AxisOrder) :
    (maskFiber 0 o).card=24/Nat.factorial (maskCount 0) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_1 (o : AxisOrder) :
    (maskFiber 1 o).card=24/Nat.factorial (maskCount 1) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_2 (o : AxisOrder) :
    (maskFiber 2 o).card=24/Nat.factorial (maskCount 2) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_3 (o : AxisOrder) :
    (maskFiber 3 o).card=24/Nat.factorial (maskCount 3) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_4 (o : AxisOrder) :
    (maskFiber 4 o).card=24/Nat.factorial (maskCount 4) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_5 (o : AxisOrder) :
    (maskFiber 5 o).card=24/Nat.factorial (maskCount 5) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_6 (o : AxisOrder) :
    (maskFiber 6 o).card=24/Nat.factorial (maskCount 6) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_7 (o : AxisOrder) :
    (maskFiber 7 o).card=24/Nat.factorial (maskCount 7) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_8 (o : AxisOrder) :
    (maskFiber 8 o).card=24/Nat.factorial (maskCount 8) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_9 (o : AxisOrder) :
    (maskFiber 9 o).card=24/Nat.factorial (maskCount 9) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_10 (o : AxisOrder) :
    (maskFiber 10 o).card=24/Nat.factorial (maskCount 10) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_11 (o : AxisOrder) :
    (maskFiber 11 o).card=24/Nat.factorial (maskCount 11) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_12 (o : AxisOrder) :
    (maskFiber 12 o).card=24/Nat.factorial (maskCount 12) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_13 (o : AxisOrder) :
    (maskFiber 13 o).card=24/Nat.factorial (maskCount 13) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_14 (o : AxisOrder) :
    (maskFiber 14 o).card=24/Nat.factorial (maskCount 14) := by
  revert o
  decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_0 :
    (maskFiber 15 0).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_1 :
    (maskFiber 15 1).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_2 :
    (maskFiber 15 2).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_3 :
    (maskFiber 15 3).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_4 :
    (maskFiber 15 4).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_5 :
    (maskFiber 15 5).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_6 :
    (maskFiber 15 6).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_7 :
    (maskFiber 15 7).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_8 :
    (maskFiber 15 8).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_9 :
    (maskFiber 15 9).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_10 :
    (maskFiber 15 10).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_11 :
    (maskFiber 15 11).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_12 :
    (maskFiber 15 12).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_13 :
    (maskFiber 15 13).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_14 :
    (maskFiber 15 14).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_15 :
    (maskFiber 15 15).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_16 :
    (maskFiber 15 16).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_17 :
    (maskFiber 15 17).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_18 :
    (maskFiber 15 18).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_19 :
    (maskFiber 15 19).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_20 :
    (maskFiber 15 20).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_21 :
    (maskFiber 15 21).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_22 :
    (maskFiber 15 22).card=24/Nat.factorial (maskCount 15) := by decide

set_option maxRecDepth 2000 in
private theorem maskFiber_15_23 :
    (maskFiber 15 23).card=24/Nat.factorial (maskCount 15) := by decide

private theorem maskFiber_15 (o : AxisOrder) :
    (maskFiber 15 o).card=24/Nat.factorial (maskCount 15) := by
  fin_cases o
  · exact maskFiber_15_0
  · exact maskFiber_15_1
  · exact maskFiber_15_2
  · exact maskFiber_15_3
  · exact maskFiber_15_4
  · exact maskFiber_15_5
  · exact maskFiber_15_6
  · exact maskFiber_15_7
  · exact maskFiber_15_8
  · exact maskFiber_15_9
  · exact maskFiber_15_10
  · exact maskFiber_15_11
  · exact maskFiber_15_12
  · exact maskFiber_15_13
  · exact maskFiber_15_14
  · exact maskFiber_15_15
  · exact maskFiber_15_16
  · exact maskFiber_15_17
  · exact maskFiber_15_18
  · exact maskFiber_15_19
  · exact maskFiber_15_20
  · exact maskFiber_15_21
  · exact maskFiber_15_22
  · exact maskFiber_15_23

theorem maskFiber_exact (l : Vertex) (o : AxisOrder) :
    (maskFiber l o).card=24/Nat.factorial (maskCount l) := by
  fin_cases l
  · exact maskFiber_0 o
  · exact maskFiber_1 o
  · exact maskFiber_2 o
  · exact maskFiber_3 o
  · exact maskFiber_4 o
  · exact maskFiber_5 o
  · exact maskFiber_6 o
  · exact maskFiber_7 o
  · exact maskFiber_8 o
  · exact maskFiber_9 o
  · exact maskFiber_10 o
  · exact maskFiber_11 o
  · exact maskFiber_12 o
  · exact maskFiber_13 o
  · exact maskFiber_14 o
  · exact maskFiber_15 o
set_option maxRecDepth 2000 in
theorem maskImage_count (l : Vertex) :
    (Finset.univ.image (maskKey l)).card=Nat.factorial (maskCount l) := by
  revert l
  decide

def activeKey (m : ShiftVector) (o : AxisOrder) : ActiveOrderKey :=
  fun p=>decide (m p.1≠1 ∧ m p.2≠1 ∧ axisRank o p.1<axisRank o p.2)

def activeKeys (m : ShiftVector) : Finset ActiveOrderKey := Finset.univ.image (activeKey m)

def activeCount (m : ShiftVector) : ℕ := (Finset.univ.filter fun i : Axis=>m i≠1).card

theorem bitMask_exists (m : ShiftVector) : ∃ l : Vertex,∀ i,vertexBit l i=decide (m i≠1) := by
  obtain ⟨q,rfl⟩ := shiftCode_surjective m
  revert q
  decide

theorem activeMask_eq (m : ShiftVector) (l : Vertex)
    (hl : ∀ i,vertexBit l i=decide (m i≠1)) :
    activeKey m=maskKey l ∧ activeCount m=maskCount l := by
  constructor
  · funext o p
    simp [activeKey,maskKey,hl,Bool.decide_and,Bool.and_assoc]
  · unfold activeCount maskCount
    simp [hl]

theorem activeKeys_card (m : ShiftVector) : (activeKeys m).card=Nat.factorial (activeCount m) := by
  obtain ⟨l,hl⟩ := bitMask_exists m
  obtain ⟨he,hc⟩ := activeMask_eq m l hl
  rw [activeKeys,he,hc,maskImage_count]

theorem activeKey_fiber_card (m : ShiftVector) (o : AxisOrder) :
    (Finset.univ.filter fun r=>activeKey m r=activeKey m o).card=24/Nat.factorial (activeCount m) := by
  obtain ⟨l,hl⟩ := bitMask_exists m
  obtain ⟨he,hc⟩ := activeMask_eq m l hl
  rw [he,hc]
  exact maskFiber_exact l o

theorem genuine_shortest_path_count : (∑ m : ShiftVector,(activeKeys m).card)=633 := by
  simp_rw [activeKeys_card]
  rw [← Fintype.sum_equiv shiftEquiv (fun q=>Nat.factorial (activeCount (shiftCode q))) _ (fun _=>rfl)]
  decide

theorem activeCount_le (m : ShiftVector) : activeCount m≤4 := by
  unfold activeCount
  exact (Finset.card_filter_le _ _).trans (by decide)

theorem pathNumerator_eq_power (m : ShiftVector) :
    pathNumerator m=2^(4-activeCount m) := by
  obtain ⟨q,rfl⟩ := shiftCode_surjective m
  revert q
  decide

def originalPathNumerator (m : ShiftVector) : ℤ :=
  6144/(2^(4+activeCount m)*(Nat.factorial (activeCount m):ℤ))

theorem originalWeight_eq_padded (m : ShiftVector) :
    ((24/Nat.factorial (activeCount m):ℕ):ℤ)*pathNumerator m=originalPathNumerator m := by
  rw [pathNumerator_eq_power]
  unfold originalPathNumerator
  have h := activeCount_le m
  interval_cases activeCount m <;> norm_num

/-- The active relative-order code determines the path prefix at its
nonzero step; at a zero step the derivative coefficient is zero. -/
def activePrefix (m : ShiftVector) (p : ActiveOrderKey) (j : Axis) : ShiftVector :=
  fun i=>if p (i,j) then m i else if i=j ∧ m j=0 then 0 else 1

theorem activePrefix_eq {m : ShiftVector} (o : AxisOrder) {j : Axis} (hj : m j≠1) :
    activePrefix m (activeKey m o) j=pathPrefix m o j := by
  funext i
  unfold activePrefix activeKey pathPrefix prefixAt
  by_cases hi : m i=1
  · have hij : i≠j := fun he=>hj (he ▸ hi)
    simp [hi,hij]
  · simp [hi,hj]
    by_cases h : axisRank o i<axisRank o j <;> simp [h]
    by_cases h' : i=j ∧ m i=0
    · obtain ⟨rfl,h0⟩ := h'
      simp [h0]
    · have hn : ¬(i=j ∧ m j=0) := fun ⟨hij,hj0⟩=>h' ⟨hij,hij.symm ▸ hj0⟩
      simp [h',hn]

def activeTerm (z : FourierLink) (m : ShiftVector) (j : Axis) (p : ActiveOrderKey) : ℂ :=
  (stepSign (m j):ℂ)*shiftMonomial z (activePrefix m p j)

theorem padded_activeTerm (z : FourierLink) (m : ShiftVector) (j : Axis) (o : AxisOrder) :
    ((pathNumerator m*stepSign (m j):ℤ):ℂ)*shiftMonomial z (pathPrefix m o j)=
      (pathNumerator m:ℂ)*activeTerm z m j (activeKey m o) := by
  unfold activeTerm
  by_cases hj : m j=1
  · simp [stepSign,hj]
  · rw [activePrefix_eq o hj,Int.cast_mul]
    ring

/-- Multiplicity correction for any function of the genuine active
shortest path, not merely for a fixed Fourier symbol. -/
theorem active_order_sum (m : ShiftVector) (f : ActiveOrderKey→ℂ) :
    (∑ o : AxisOrder,(pathNumerator m:ℂ)*f (activeKey m o)) =
      ∑ p∈activeKeys m,(originalPathNumerator m:ℂ)*f p := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g:=activeKey m) (t:=activeKeys m)
    (fun o (_ : o∈Finset.univ)=>Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩)]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hp
  have he : (∑ r∈Finset.univ.filter (fun r=>activeKey m r=activeKey m o),
      (pathNumerator m:ℂ)*f (activeKey m r)) =
      ∑ _r∈Finset.univ.filter (fun r=>activeKey m r=activeKey m o),
        (pathNumerator m:ℂ)*f (activeKey m o) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [(Finset.mem_filter.mp hr).2]
  rw [he,Finset.sum_const,activeKey_fiber_card,nsmul_eq_mul]
  have h := congrArg (fun n:ℤ=>(n:ℂ)) (originalWeight_eq_padded m)
  simp only [Int.cast_mul,Int.cast_natCast] at h
  rw [← mul_assoc,h]

/-- The original weighted Laurent sum over 633 active paths. -/
def genuinePathLaurent (z : FourierLink) (j : Axis) : ℂ :=
  (1/6144:ℂ)*∑ m : ShiftVector,∑ p∈activeKeys m,
    (originalPathNumerator m:ℂ)*activeTerm z m j p

theorem genuinePathLaurent_eq (z : FourierLink) (j : Axis) :
    genuinePathLaurent z j=actualPathLaurent z j := by
  unfold genuinePathLaurent actualPathLaurent
  refine congrArg (fun t:ℂ=>(1/6144:ℂ)*t) ?_
  apply Finset.sum_congr rfl
  intro m _
  simp_rw [padded_activeTerm]
  exact (active_order_sum m (activeTerm z m j)).symm

def genuineAverageLaurent (z : FourierLink) : ℂ :=
  (1/6144:ℂ)*∑ m : ShiftVector,∑ _p∈activeKeys m,
    (originalPathNumerator m:ℂ)*shiftMonomial z m

theorem genuineAverageLaurent_eq (z : FourierLink) :
    genuineAverageLaurent z=actualAverageLaurent z := by
  unfold genuineAverageLaurent actualAverageLaurent
  refine congrArg (fun t:ℂ=>(1/6144:ℂ)*t) ?_
  apply Finset.sum_congr rfl
  intro m _
  exact (active_order_sum m (fun _=>shiftMonomial z m)).symm

def genuinePathBlock (z v : FourierLink) : FourierLink := fun i=>
  genuineAverageLaurent z*(1+z i)*v i-
    coarseGradient z i*(∑ j,genuinePathLaurent z j*v j)

theorem genuinePathBlock_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : FourierLink) :
    genuinePathBlock z v=blockedSymbol z v := by
  have h : genuinePathBlock z v=actualPathBlock z v := by
    funext i
    simp [genuinePathBlock,actualPathBlock,genuineAverageLaurent_eq,genuinePathLaurent_eq]
  rw [h,actualPathBlock_eq hz]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

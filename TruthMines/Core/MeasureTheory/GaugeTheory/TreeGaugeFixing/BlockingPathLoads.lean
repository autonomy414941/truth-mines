/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockingPathOccurrences
import Mathlib.Tactic

/-! # Exact unsigned path-length-weighted Schur loads

The original 633 active orders are counted with their original weights.
The calculation reuses the proved full-order multiplicity correction;
the link loads count physical occurrences, not cancellations in the
Fourier derivative. All rows are rational, with common denominator 6144.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

theorem active_order_sum_int (m : ShiftVector) (f : ActiveOrderKey→ℤ) :
    (∑ o : AxisOrder,pathNumerator m*f (activeKey m o))=
      ∑ p∈activeKeys m,originalPathNumerator m*f p := by
  exact_mod_cast active_order_sum m (fun p=>(f p:ℂ))

def originalLengthSquareNumerator : ℤ :=
  ∑ m : ShiftVector,∑ _p∈activeKeys m,originalPathNumerator m*(blockingPathLength m:ℤ)^2

def originalUnsignedLoadNumerator (e : CellEdge) : ℤ :=
  ∑ μ : Axis,∑ m : ShiftVector,∑ p∈activeKeys m,
    originalPathNumerator m*(blockingPathLength m:ℤ)*pathOccurrenceCount m p μ e

def blockingLengthSquare : ℚ := (originalLengthSquareNumerator:ℚ)/6144

def blockingUnsignedLoad (e : CellEdge) : ℚ := (originalUnsignedLoadNumerator e:ℚ)/6144

/-- The exact same unsigned connector load using the padded full relative order. -/
def paddedConnectorHit (m : ShiftVector) (o : AxisOrder) (e : CellEdge) : ℤ :=
  if m e.2≠1 then unsignedLinkHit (shiftPoint (pathPrefix m o e.2)) e.2 e else 0

theorem connectorPathHit_padded (m : ShiftVector) (o : AxisOrder) (e : CellEdge) :
    connectorPathHit m (activeKey m o) e=paddedConnectorHit m o e := by
  unfold connectorPathHit paddedConnectorHit
  by_cases h : m e.2≠1
  · simp [h,activePrefix_eq o h]
  · simp [h]

def paddedUnsignedLoadNumerator (e : CellEdge) : ℤ :=
  ∑ m : ShiftVector,∑ o : AxisOrder,pathNumerator m*(blockingPathLength m:ℤ)*
    (centralPathHits m e+8*paddedConnectorHit m o e)

theorem originalUnsignedLoadNumerator_eq (e : CellEdge) :
    originalUnsignedLoadNumerator e=paddedUnsignedLoadNumerator e := by
  unfold originalUnsignedLoadNumerator paddedUnsignedLoadNumerator
  calc
    _ = ∑ μ : Axis,∑ m : ShiftVector,∑ o : AxisOrder,
        pathNumerator m*(blockingPathLength m:ℤ)*pathOccurrenceCount m (activeKey m o) μ e := by
      apply Finset.sum_congr rfl
      intro μ _
      apply Finset.sum_congr rfl
      intro m _
      simpa only [mul_assoc] using
        (active_order_sum_int m (fun p=>(blockingPathLength m:ℤ)*pathOccurrenceCount m p μ e)).symm
    _ = ∑ m : ShiftVector,∑ o : AxisOrder,∑ μ : Axis,
        pathNumerator m*(blockingPathLength m:ℤ)*pathOccurrenceCount m (activeKey m o) μ e := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro o _
      rw [←Finset.mul_sum,pathOccurrenceCount_sum_direction
        (Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩),connectorPathHit_padded]

theorem originalLengthSquareNumerator_eq :
    originalLengthSquareNumerator=
      24*∑ q : Fin 81,pathNumerator (shiftCode q)*(blockingPathLength (shiftCode q):ℤ)^2 := by
  unfold originalLengthSquareNumerator
  calc
    _ = ∑ m : ShiftVector,∑ _o : AxisOrder,pathNumerator m*(blockingPathLength m:ℤ)^2 := by
      apply Finset.sum_congr rfl
      intro m _
      exact (active_order_sum_int m (fun _=>(blockingPathLength m:ℤ)^2)).symm
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←Finset.mul_sum]
      congr 1

set_option maxRecDepth 3000 in
theorem blockingLengthSquare_eq :
    blockingLengthSquare=40 := by
  unfold blockingLengthSquare
  rw [originalLengthSquareNumerator_eq]
  have h : (24*∑ q : Fin 81,pathNumerator (shiftCode q)*(blockingPathLength (shiftCode q):ℤ)^2)=245760 := by decide
  rw [h]
  norm_num

/-- Finite executable reindexing of the exact padded load, using the
proved 81-shift equivalence rather than recoding the path probabilities. -/
def codedUnsignedLoadNumerator (e : CellEdge) : ℤ :=
  ∑ q : Fin 81,pathNumerator (shiftCode q)*(blockingPathLength (shiftCode q):ℤ)*
    (24*centralPathHits (shiftCode q) e+8*∑ o : AxisOrder,paddedConnectorHit (shiftCode q) o e)

theorem paddedUnsignedLoadNumerator_eq_code (e : CellEdge) :
    paddedUnsignedLoadNumerator e=codedUnsignedLoadNumerator e := by
  unfold paddedUnsignedLoadNumerator codedUnsignedLoadNumerator
  rw [← Fintype.sum_equiv shiftEquiv (fun q=>∑ o : AxisOrder,pathNumerator (shiftCode q)*
    (blockingPathLength (shiftCode q):ℤ)*(centralPathHits (shiftCode q) e+
      8*paddedConnectorHit (shiftCode q) o e)) _ (fun _=>rfl)]
  apply Finset.sum_congr rfl
  intro q _
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,←Finset.mul_sum]
  norm_num [Fintype.card_fin,nsmul_eq_mul]

/-- Exact independent reference row values, with denominator 6144. -/
def loadNumeratorTable : Vertex→Axis→ℤ :=
  ![![38400,38400,38400,38400],![13824,13824,13824,38400],
    ![13824,13824,38400,13824],![10752,10752,13824,13824],
    ![13824,38400,13824,13824],![10752,13824,10752,13824],
    ![10752,13824,13824,10752],![10752,10752,10752,10752],
    ![38400,13824,13824,13824],![13824,10752,10752,13824],
    ![13824,10752,13824,10752],![10752,10752,10752,10752],
    ![13824,13824,10752,10752],![10752,10752,10752,10752],
    ![10752,10752,10752,10752],![10752,10752,10752,10752]]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end

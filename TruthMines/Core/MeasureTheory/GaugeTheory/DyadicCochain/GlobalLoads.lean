/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.CellBackground

/-!
# Volume-independent physical occurrence loads

A fixed relative fine-site occurrence translates bijectively through
the coarse cells, carrying its actual binary-cell row. Thus the
unsigned path-load certificate controls the literal sum of squared
tangent lengths on the complete periodic lattice. The Wilson
plaquette count is the six actual occurrences per link.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

abbrev BlockPath := ShiftVector × AxisOrder

def pathProbability (p : BlockPath) : ℝ := (pathNumerator p.1 : ℝ)/6144

theorem pathProbability_nonneg (p : BlockPath) : 0≤pathProbability p := by
  unfold pathProbability pathNumerator
  apply div_nonneg _ (by norm_num)
  exact_mod_cast (Finset.prod_nonneg (fun i _=>by unfold shiftWeight; split <;> norm_num))

theorem pathProbability_sum : (∑ p : BlockPath,pathProbability p)=1 := by
  unfold pathProbability
  simp only [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_div]
  have h := congrArg (fun n : ℤ => (n:ℝ)) path_total_numerator
  push_cast at h
  norm_num at h ⊢
  linarith

def pathLen (p : BlockPath) : ℝ := blockingPathLength p.1

private theorem paddedLengthOne :
    (24*∑ m : Fin 81,pathNumerator (shiftCode m)*(blockingPathLength (shiftCode m):ℤ))=36864 := by
  decide +kernel

theorem pathLength_mean : (∑ p : BlockPath,pathProbability p*pathLen p)=6 := by
  have h : (∑ m : ShiftVector,∑ _o : AxisOrder,
      pathNumerator m*(blockingPathLength m:ℤ))=36864 := by
    rw [← Fintype.sum_equiv shiftEquiv (fun q=>∑ _o : AxisOrder,
      pathNumerator (shiftCode q)*(blockingPathLength (shiftCode q):ℤ)) _ (fun _=>rfl)]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    exact paddedLengthOne
  have he := congrArg (fun n : ℤ => (n:ℝ)) h
  push_cast at he
  unfold pathProbability pathLen
  rw [Fintype.sum_prod_type]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  norm_num at he ⊢
  linarith

theorem pathLength_square_mean : (∑ p : BlockPath,pathProbability p*pathLen p^2)=40 := by
  have h : (∑ m : ShiftVector,∑ _o : AxisOrder,
      pathNumerator m*(blockingPathLength m:ℤ)^2)=originalLengthSquareNumerator := by
    unfold originalLengthSquareNumerator
    apply Finset.sum_congr rfl
    intro m _
    exact active_order_sum_int m (fun _=>(blockingPathLength m:ℤ)^2)
  have hs : originalLengthSquareNumerator=245760 := by
    have he := blockingLengthSquare_eq
    unfold blockingLengthSquare at he
    exact_mod_cast (show (originalLengthSquareNumerator:ℚ)=245760 by linarith)
  rw [hs] at h
  have he := congrArg (fun n : ℤ => (n:ℝ)) h
  push_cast at he
  unfold pathProbability pathLen
  rw [Fintype.sum_prod_type]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  norm_num at he ⊢
  linarith

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def physicalEnergy (X : FineLink K → Mat J) (e : FineLink K) : ℝ := hsLength (X e)^2

def cellRowEnergy (X : FineLink K → Mat J) (e : CellEdge) : ℝ :=
  ∑ c : Site4D K,physicalEnergy K X (c,e)

def fieldEnergy (X : FineLink K → Mat J) : ℝ :=
  ∑ e : CellEdge,cellRowEnergy K X e

omit [DecidableEq J] [Nonempty J] in
theorem cellRowEnergy_nonneg (X : FineLink K → Mat J) (e : CellEdge) :
    0≤cellRowEnergy K X e := Finset.sum_nonneg fun _ _=>sq_nonneg _

omit [DecidableEq J] [Nonempty J] in
theorem fieldEnergy_nonneg (X : FineLink K → Mat J) :
    0≤fieldEnergy K X := Finset.sum_nonneg fun e _=>cellRowEnergy_nonneg K X e

def occurrenceEnergy (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) : ℝ :=
  (l.map fun p=>physicalEnergy K X (physicalEdge K c p)).sum

def wordCellCount (l : List Occurrence) (e : CellEdge) : ℤ :=
  (l.map fun p=>unsignedLinkHit p.1 p.2.1 e).sum

omit [DecidableEq J] [Nonempty J] in
private theorem occurrenceEnergy_cellSum (X : FineLink K → Mat J) (p : Occurrence) :
    (∑ c : Site4D K,physicalEnergy K X (physicalEdge K c p)) =
      ∑ e : CellEdge,(unsignedLinkHit p.1 p.2.1 e:ℝ)*cellRowEnergy K X e := by
  rw [sum_physicalEdge]
  symm
  rw [Finset.sum_eq_single (fineParity p.1,p.2.1)]
  · simp [unsignedLinkHit,cellRowEnergy]
  · intro e _ he
    have hn : ¬(p.2.1=e.2 ∧ fineParity p.1=e.1) := by
      intro h
      exact he (Prod.ext h.2.symm h.1.symm)
    simp [unsignedLinkHit,hn]
  · simp

omit [DecidableEq J] [Nonempty J] in
theorem occurrenceEnergy_total (X : FineLink K → Mat J) (l : List Occurrence) :
    (∑ c : Site4D K,occurrenceEnergy K X c l) =
      ∑ e : CellEdge,(wordCellCount l e:ℝ)*cellRowEnergy K X e := by
  induction l with
  | nil => simp [occurrenceEnergy,wordCellCount]
  | cons p l ih =>
    have h (c : Site4D K) : occurrenceEnergy K X c (p::l) =
        physicalEnergy K X (physicalEdge K c p)+occurrenceEnergy K X c l := rfl
    simp_rw [h,Finset.sum_add_distrib,occurrenceEnergy_cellSum,ih]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    simp [wordCellCount]
    ring

theorem weighted_occurrenceEnergy_total {R : Type*} [Fintype R]
    (X : FineLink K → Mat J) (w : R→ℝ) (l : R→List Occurrence) :
    (∑ c : Site4D K, ∑ r : R,w r*occurrenceEnergy K X c (l r)) =
      ∑ e : CellEdge,(∑ r : R,w r*(wordCellCount (l r) e:ℝ))*cellRowEnergy K X e := by
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,occurrenceEnergy_total,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_mul]

abbrev PlaquetteRow := Vertex × Plane
abbrev BlockingRow := Axis × BlockPath

def plaquetteRowWord (r : PlaquetteRow) : List Occurrence := plaquetteWord r.1 r.2

def blockingRowWord (r : BlockingRow) : List Occurrence :=
  blockingWord r.2.1 r.2.2 r.1

def blockingRowWeight (r : BlockingRow) : ℝ := pathProbability r.2*pathLen r.2

/-- The actual local plaquette count gives the global fine-link load six. -/
theorem wilson_occurrenceEnergy (X : FineLink K → Mat J) :
    (∑ c : Site4D K,∑ r : PlaquetteRow,occurrenceEnergy K X c (plaquetteRowWord r)) =
      6*fieldEnergy K X := by
  have he := weighted_occurrenceEnergy_total K X (fun _ : PlaquetteRow=>1) plaquetteRowWord
  simp only [one_mul] at he
  rw [he,fieldEnergy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h : (∑ r : PlaquetteRow, wordCellCount (plaquetteRowWord r) e)=6 := by
    rw [Fintype.sum_prod_type]
    exact plaquetteCellLoad e
  have hh : (∑ r : PlaquetteRow,(wordCellCount (plaquetteRowWord r) e:ℝ))=6 := by exact_mod_cast h
  rw [hh]

/-- Equality to the existing independently verified 633-path unsigned
occurrence numerator, before making any inequality. -/
theorem blockingRowLoad (e : CellEdge) :
    (∑ r : BlockingRow,blockingRowWeight r*(wordCellCount (blockingRowWord r) e:ℝ)) =
      (blockingUnsignedLoad e:ℝ) := by
  have h : (∑ μ : Axis,∑ m : ShiftVector,∑ o : AxisOrder,
      pathNumerator m*(blockingPathLength m:ℤ)*pathOccurrenceCount m (activeKey m o) μ e) =
      originalUnsignedLoadNumerator e := by
    unfold originalUnsignedLoadNumerator
    apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro m _
    simpa [mul_assoc] using (active_order_sum_int m
      (fun p=>(blockingPathLength m:ℤ)*pathOccurrenceCount m p μ e))
  have hc := congrArg (fun x:ℤ => (x:ℝ)) h
  push_cast at hc
  unfold blockingRowWeight blockingRowWord wordCellCount
  simp only [Fintype.sum_prod_type,blockingWord_count,pathProbability,pathLen]
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  have hg : (blockingUnsignedLoad e:ℝ)=(originalUnsignedLoadNumerator e:ℝ)/6144 := by
    simp [blockingUnsignedLoad]
  rw [hc,hg]

theorem blocking_occurrenceEnergy (X : FineLink K → Mat J) :
    (∑ c : Site4D K,∑ r : BlockingRow,
        blockingRowWeight r*occurrenceEnergy K X c (blockingRowWord r)) ≤
      (25/4:ℝ)*fieldEnergy K X := by
  rw [weighted_occurrenceEnergy_total K X blockingRowWeight blockingRowWord,fieldEnergy,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [blockingRowLoad]
  have hr : ((blockingUnsignedLoad e:ℚ):ℝ)≤((25/4:ℚ):ℝ) :=
    Rat.cast_le.mpr (blockingUnsignedLoad_le e)
  push_cast at hr
  exact mul_le_mul_of_nonneg_right hr (cellRowEnergy_nonneg K X e)

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

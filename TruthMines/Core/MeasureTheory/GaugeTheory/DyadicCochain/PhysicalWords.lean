/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PathHessianBounds
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.RealInterpolation
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockingPathLoadCertificate
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Literal signed physical path words and periodic cell links

The fine lattice is described in its even-cell coordinates. Every
directed occurrence stores the positive physical link origin, axis,
and orientation; in particular return connectors remain separate
occurrences. Hence an ordered word has exactly the proved unsigned
load, rather than the load of its simplified signed coefficient.
-/

@[expose] public noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator
open Matrix

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell DyadicCochain

/-- Physical positive-link origin, axis, and forward-or-backward traversal. -/
abbrev Occurrence := FinePoint × Axis × Bool

def vertexPoint (v : Vertex) : FinePoint :=
  fun i => if vertexBit v i then 1 else 0

theorem fineParity_vertexPoint (v : Vertex) : fineParity (vertexPoint v)=v := by
  revert v
  decide

theorem fineParity_vertexStep (v : Vertex) (i : Axis) :
    fineParity (moveFine (vertexPoint v) i 1)=cellStep v i := by
  revert v i
  decide

def forwardOccurrence (m : ShiftVector) (o : AxisOrder) (j : Axis) : Occurrence :=
  (shiftPoint (pathPrefix m o j),j,decide (m j=2))

def returnOccurrence (m : ShiftVector) (o : AxisOrder) (μ j : Axis) : Occurrence :=
  (moveFine (shiftPoint (pathPrefix m o j)) μ 2,j,decide (m j=0))

def centralOccurrences (m : ShiftVector) (μ : Axis) : List Occurrence :=
  [(shiftPoint m,μ,true),(moveFine (shiftPoint m) μ 1,μ,true)]

/-- Existing full axis ranks, used as a genuinely ordered word. -/
def rankEquiv (o : AxisOrder) : Axis ≃ Axis :=
  Equiv.ofBijective (axisRank o) (Finite.injective_iff_bijective.mp (axisRank_injective o))

def activeDirections (m : ShiftVector) (o : AxisOrder) : List Axis :=
  (List.ofFn fun k : Axis => (rankEquiv o).symm k).filter fun j=>decide (m j≠1)

private theorem list_sum_filter {A B : Type*} [AddCommMonoid B]
    (t : List A) (b : A → Bool) (f : A → B) :
    ((t.filter b).map f).sum=(t.map fun j=>if b j then f j else 0).sum := by
  induction t with
  | nil => rfl
  | cons j t ih =>
    cases h : b j <;> simp [h,ih]

theorem activeDirections_sum {A : Type*} [AddCommMonoid A]
    (m : ShiftVector) (o : AxisOrder) (f : Axis → A) :
    ((activeDirections m o).map f).sum = ∑ j,if m j≠1 then f j else 0 := by
  unfold activeDirections
  rw [list_sum_filter]
  simp only [List.map_ofFn,List.sum_ofFn,decide_eq_true_eq]
  exact Fintype.sum_equiv (rankEquiv o).symm _ _ fun _=>rfl

theorem activeDirections_length (m : ShiftVector) (o : AxisOrder) :
    (activeDirections m o).length=activeCount m := by
  have h := activeDirections_sum m o (fun _ => (1:ℕ))
  rw [activeCount,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hl (t : List Axis) : (t.map fun _=>(1:ℕ)).sum=t.length := by
    induction t with
    | nil => rfl
    | cons a t ih => simp [Nat.add_comm]
  rw [hl] at h
  exact h

/-- Shortest connector, doubled central link, and reverse connector,
with zero directions omitted and the exact relative order retained. -/
def blockingWord (m : ShiftVector) (o : AxisOrder) (μ : Axis) : List Occurrence :=
  (activeDirections m o).map (forwardOccurrence m o) ++
    centralOccurrences m μ ++
    (activeDirections m o).reverse.map (returnOccurrence m o μ)

theorem blockingWord_length (m : ShiftVector) (o : AxisOrder) (μ : Axis) :
    (blockingWord m o μ).length=blockingPathLength m := by
  simp [blockingWord,centralOccurrences,activeDirections_length,blockingPathLength]
  omega

theorem blockingWord_sum {A : Type*} [AddCommMonoid A]
    (m : ShiftVector) (o : AxisOrder) (μ : Axis) (f : Occurrence→A) :
    ((blockingWord m o μ).map f).sum =
      f (shiftPoint m,μ,true)+f (moveFine (shiftPoint m) μ 1,μ,true)+
        ∑ j,if m j≠1 then f (forwardOccurrence m o j)+f (returnOccurrence m o μ j) else 0 := by
  simp only [blockingWord,List.map_append,List.sum_append,List.map_map,
    List.map_reverse,List.sum_reverse,centralOccurrences,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero]
  rw [activeDirections_sum,activeDirections_sum]
  have he : (∑ j,if m j≠1 then (f (forwardOccurrence m o j)) else 0) +
      (∑ j,if m j≠1 then (f (returnOccurrence m o μ j)) else 0) =
      ∑ j,if m j≠1 then f (forwardOccurrence m o j)+f (returnOccurrence m o μ j) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : m j≠1 <;> simp [h]
  rw [← he]
  ac_rfl

/-- Exact load from the actual word, without signed cancellation. -/
theorem blockingWord_count (m : ShiftVector) (o : AxisOrder) (μ : Axis) (e : CellEdge) :
    ((blockingWord m o μ).map fun p=>unsignedLinkHit p.1 p.2.1 e).sum =
      pathOccurrenceCount m (activeKey m o) μ e := by
  rw [blockingWord_sum]
  unfold pathOccurrenceCount
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : m j≠1
  · have hp : activeKey m o ∈ activeKeys m := Finset.mem_image.mpr ⟨o,Finset.mem_univ _,rfl⟩
    simp [h,forwardOccurrence,returnOccurrence,returnPositiveOrigin_eq hp,
      forwardPositiveOrigin_eq hp,activePrefix_eq o h]
  · simp [h]

/-- The four real oriented links in a fine plaquette based in one cell. -/
def plaquetteWord (v : Vertex) (p : Plane) : List Occurrence :=
  let x := vertexPoint v
  let i := p.val.1
  let j := p.val.2
  [(x,i,true),(moveFine x i 1,j,true),(moveFine x j 1,i,false),(x,j,false)]

theorem plaquetteWord_length (v : Vertex) (p : Plane) :
    (plaquetteWord v p).length=4 := rfl

def plaquetteCellHit (v : Vertex) (p : Plane) (e : CellEdge) : ℤ :=
  ((plaquetteWord v p).map fun q=>unsignedLinkHit q.1 q.2.1 e).sum

theorem plaquetteCellLoad (e : CellEdge) :
    (∑ v : Vertex,∑ p : Plane,plaquetteCellHit v p e)=6 := by
  revert e
  decide

section Periodic

variable (K : Fin 4 → ℕ) [∀ i,NeZero (K i)]

/-- A fine link in the even-cell coordinates of the periodic lattice. -/
abbrev FineLink := Site4D K × CellEdge
abbrev CoarseLink := Site4D K × Axis

def coarseOffset (x : FinePoint) : Site4D K :=
  fun i => (x i/2 : ℤ)

/-- Actual physical link reached by a relative fine-site coordinate. -/
def physicalEdge (c : Site4D K) (p : Occurrence) : FineLink K :=
  (c+coarseOffset K p.1,(fineParity p.1,p.2.1))

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

/-- Left exponential on positive links and right negative exponential
on inversely oriented links, in their true order. -/
def occurrenceFactors (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (p : Occurrence) : List (Factor J) :=
  let e := physicalEdge K c p
  if p.2.2 then [.generator (X e),.fixed (U e)]
  else [.fixed (U e)⁻¹,.generator (-X e)]

def wordFactors (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) : List (Factor J) :=
  l.flatMap (occurrenceFactors K U X c)

omit [Nonempty J] in
private theorem hsLength_neg (A : Mat J) : hsLength (-A)=hsLength A := by
  rw [← neg_one_smul ℝ A,hsLength_smul]
  norm_num

omit [Nonempty J] in
private theorem inverse_chord (u : unitary (Mat J)) :
    ‖((u⁻¹ : unitary (Mat J)):Mat J)-1‖ = ‖(u:Mat J)-1‖ := by
  have h : ((u⁻¹ : unitary (Mat J)):Mat J)*(u:Mat J)=1 :=
    congrArg (fun v : unitary (Mat J)=>(v:Mat J)) (inv_mul_cancel u)
  have he : ((u⁻¹ : unitary (Mat J)):Mat J)-1 =
      ((u⁻¹ : unitary (Mat J)):Mat J)*(1-(u:Mat J)) := by rw [mul_sub,mul_one,h]
  rw [he,CStarRing.norm_coe_unitary_mul,norm_sub_rev]

omit [Nonempty J] in
private theorem tangentSize_append (a b : List (Factor J)) :
    tangentSize (a++b)=tangentSize a+tangentSize b := by
  induction a with
  | nil => simp [tangentSize]
  | cons p a ih =>
    cases p <;> simp [tangentSize,ih,add_assoc]

omit [Nonempty J] in
private theorem backgroundSize_append (a b : List (Factor J)) :
    backgroundSize (a++b)=backgroundSize a+backgroundSize b := by
  induction a with
  | nil => simp [backgroundSize]
  | cons p a ih =>
    cases p <;> simp [backgroundSize,ih,add_assoc]

omit [Nonempty J] [∀ i,NeZero (K i)] in
theorem wordFactors_tangentSize (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) :
    tangentSize (wordFactors K U X c l) =
      (l.map fun p=>hsLength (X (physicalEdge K c p))).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change tangentSize (occurrenceFactors K U X c p ++ wordFactors K U X c l)=_
    rw [tangentSize_append,ih]
    cases h : p.2.2 <;> simp [occurrenceFactors,h,tangentSize,hsLength_neg]

omit [Nonempty J] [∀ i,NeZero (K i)] in
theorem wordFactors_backgroundSize (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) :
    backgroundSize (wordFactors K U X c l) =
      (l.map fun p=>‖(U (physicalEdge K c p):Mat J)-1‖).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change backgroundSize (occurrenceFactors K U X c p ++ wordFactors K U X c l)=_
    rw [backgroundSize_append,ih]
    cases h : p.2.2
    · simp [occurrenceFactors,h,backgroundSize]
      have he := inverse_chord (U (physicalEdge K c p))
      exact he
    · simp [occurrenceFactors,h,backgroundSize]

omit [Nonempty J] in
private theorem flatPath_append (a b : List (Factor J)) :
    flatPath (a++b)=flatPath a++flatPath b := by
  induction a with
  | nil => rfl
  | cons p a ih => cases p <;> simp [flatPath,ih]

omit [∀ i,NeZero (K i)] [Nonempty J] in
theorem flat_wordFactors (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) :
    flatPath (wordFactors K U X c l)=wordFactors K (fun _=>1) X c l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change flatPath (occurrenceFactors K U X c p ++wordFactors K U X c l)=
      occurrenceFactors K (fun _=>1) X c p ++wordFactors K (fun _=>1) X c l
    rw [flatPath_append,ih]
    cases h : p.2.2 <;> simp [occurrenceFactors,h,flatPath]

omit [∀ i,NeZero (K i)] [Nonempty J] in
/-- The background size for any actual word is bounded by one chord
budget per occurrence, including inverse occurrences. -/
theorem wordFactors_background_le (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence)
    (ε : ℝ) (h : ∀ e, ‖(U e:Mat J)-1‖≤ε/2) :
    backgroundSize (wordFactors K U X c l) ≤ ε/2*l.length := by
  rw [wordFactors_backgroundSize]
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    linarith [h (physicalEdge K c p)]

omit [∀ i,NeZero (K i)] [Nonempty J] in
/-- Sum of occurrence tangent lengths squared is controlled by the
literal path length times the sum of squared tangent lengths. -/
theorem wordFactors_tangentSq_le (U : FineLink K → unitary (Mat J))
    (X : FineLink K → Mat J) (c : Site4D K) (l : List Occurrence) :
    tangentSize (wordFactors K U X c l)^2 ≤
      (l.length:ℝ)*(l.map fun p=>hsLength (X (physicalEdge K c p))^2).sum := by
  rw [wordFactors_tangentSize]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin l.length=>(1:ℝ))
    (fun i => hsLength (X (physicalEdge K c (l.get i))))
  have e1 : (∑ i : Fin l.length,hsLength (X (physicalEdge K c (l.get i)))) =
      (l.map fun p=>hsLength (X (physicalEdge K c p))).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum
      (List.ofFn_getElem_eq_map l (fun p=>hsLength (X (physicalEdge K c p))))
  have e2 : (∑ i : Fin l.length,hsLength (X (physicalEdge K c (l.get i)))^2) =
      (l.map fun p=>hsLength (X (physicalEdge K c p))^2).sum := by
    rw [← List.sum_ofFn]
    exact congrArg List.sum
      (List.ofFn_getElem_eq_map l (fun p=>hsLength (X (physicalEdge K c p))^2))
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,e1,e2] using h

/-- Moving the coarse cell while fixing an occurrence's relative
coordinate is a bijective translation onto the same physical parity row. -/
theorem sum_physicalEdge {A : Type*} [AddCommMonoid A]
    (p : Occurrence) (F : FineLink K → A) :
    (∑ c : Site4D K,F (physicalEdge K c p)) =
      ∑ c : Site4D K,F (c,(fineParity p.1,p.2.1)) :=
  Fintype.sum_equiv (Equiv.addRight (coarseOffset K p.1)) _ _ fun _=>rfl

end Periodic

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

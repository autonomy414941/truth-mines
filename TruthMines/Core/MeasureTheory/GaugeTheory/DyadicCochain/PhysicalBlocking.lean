/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.RationalChains
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianActivePaths

/-!
# Physical-space rows of the 633-path symmetric blocking operator

The existing exact Laurent-coefficient theorem is used for the literal
path prefix in the physical lattice. The compressed rows are integer
numerators with denominator 6144; their evaluations are proved equal to
the original sum over shifts and padded orders, for arbitrary fields.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

open BalancedCell

def shiftOffset (q : ShiftVector) : SiteZ4 :=
  fun i => (q i).val - (1 : ℤ)

def physicalPrefix (x : SiteZ4) (q : ShiftVector) : SiteZ4 :=
  fun i => 2 * x i + shiftOffset q i

def shiftTwice (x : SiteZ4) (i : Fin 4) : SiteZ4 :=
  shiftSiteZ4 (shiftSiteZ4 x i) i

/-- Evaluating a single signed connector, the central doubled directed
link, and the reversed connector translated by two fine steps. -/
def pathValue (a : LinkField ℚ) (x : SiteZ4) (μ : Fin 4)
    (m : ShiftVector) (o : AxisOrder) : ℚ :=
  (∑ j : Fin 4, (stepSign (m j) : ℚ) *
    (a (physicalPrefix x (pathPrefix m o j),j) -
      a (shiftTwice (physicalPrefix x (pathPrefix m o j)) μ,j))) +
    (a (physicalPrefix x m,μ) + a (shiftSiteZ4 (physicalPrefix x m) μ,μ))

/-- The symmetric blocking map. Full axis orders duplicate each
active order exactly 24/k! times by the existing active-path theorem,
so this is precisely the original 633 shortest-path average. -/
def Qsym (a : LinkField ℚ) (p : LinkZ4) : ℚ :=
  (∑ m : ShiftVector, ∑ o : AxisOrder,
    (pathNumerator m : ℚ) * pathValue a p.1 p.2 m o) / 6144

private theorem prefix_sum (j : Fin 4) (f : ShiftVector → ℚ) :
    (∑ m : ShiftVector, ∑ o : AxisOrder,
      ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) * f (pathPrefix m o j)) =
    ∑ q : ShiftVector, (targetPathCoefficient j q : ℚ) * f q := by
  calc
    _ = ∑ m : ShiftVector, ∑ o : AxisOrder, ∑ q : ShiftVector,
        (if pathPrefix m o j = q then
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) else 0) * f q := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro o _
      symm
      rw [Finset.sum_eq_single (pathPrefix m o j)]
      · simp
      · intro q _ hq
        simp [Ne.symm hq]
      · simp
    _ = ∑ m : ShiftVector, ∑ q : ShiftVector, ∑ o : AxisOrder,
        (if pathPrefix m o j = q then
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) else 0) * f q := by
      apply Finset.sum_congr rfl
      intro m _
      exact Finset.sum_comm
    _ = ∑ q : ShiftVector, ∑ m : ShiftVector, ∑ o : AxisOrder,
        (if pathPrefix m o j = q then
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) else 0) * f q :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      rw [← pathCoefficient_exact j q]
      simp only [← Finset.sum_mul, actualPathCoefficient, Int.cast_sum, Int.cast_ite,
        Int.cast_zero]

/-- Two central link occurrences of one shift. -/
def centralTerms (x : SiteZ4) (μ : Fin 4) (q : ShiftVector) : Terms LinkZ4 :=
  [((physicalPrefix x q,μ),24 * pathNumerator q),
   ((shiftSiteZ4 (physicalPrefix x q) μ,μ),24 * pathNumerator q)]

/-- Two connector occurrences of one compressed prefix. -/
def connectorTerms (x : SiteZ4) (μ j : Fin 4) (q : ShiftVector) : Terms LinkZ4 :=
  [((physicalPrefix x q,j),targetPathCoefficient j q),
   ((shiftTwice (physicalPrefix x q) μ,j),-targetPathCoefficient j q)]

def shiftTerms (g : ShiftVector → Terms LinkZ4) : Terms LinkZ4 :=
  (List.ofFn fun m : Fin 81 => g (shiftCode m)).flatten

private theorem pair_shiftTerms (g : ShiftVector → Terms LinkZ4) (a : LinkField ℚ) :
    pair (shiftTerms g) a = ∑ q : ShiftVector,pair (g q) a := by
  unfold shiftTerms
  rw [show (List.ofFn fun m : Fin 81 => g (shiftCode m)).flatten =
      (List.ofFn (fun m : Fin 81 => m)).flatMap (fun m => g (shiftCode m)) by
    simp [List.flatMap]]
  rw [pair_flatMap]
  simp only [List.map_ofFn,List.sum_ofFn]
  exact Fintype.sum_equiv shiftEquiv _ _ (fun _ => rfl)

def axisTerms (g : Fin 4 → Terms LinkZ4) : Terms LinkZ4 :=
  (List.ofFn g).flatten

private theorem pair_axisTerms (g : Fin 4 → Terms LinkZ4) (a : LinkField ℚ) :
    pair (axisTerms g) a = ∑ j,pair (g j) a := by
  unfold axisTerms
  rw [show (List.ofFn g).flatten = (List.ofFn (fun j : Fin 4 => j)).flatMap g by
    simp [List.flatMap]]
  rw [pair_flatMap]
  simp [Fin.sum_univ_succ]

/-- A compact row with the same signed fine-link multiplicities as
the original path sum, including repeated links and boundary crossings. -/
def blockNumeratorTerms (x : SiteZ4) (μ : Fin 4) : Terms LinkZ4 :=
  shiftTerms (centralTerms x μ) ++ axisTerms (fun j => shiftTerms (connectorTerms x μ j))

theorem pair_blockNumeratorTerms (x : SiteZ4) (μ : Fin 4) (a : LinkField ℚ) :
    pair (blockNumeratorTerms x μ) a = 6144 * Qsym a (x,μ) := by
  simp only [blockNumeratorTerms,pair_append,pair_shiftTerms,pair_axisTerms]
  let center : ShiftVector → ℚ := fun m =>
    a (physicalPrefix x m,μ) + a (shiftSiteZ4 (physicalPrefix x m) μ,μ)
  let conn : Fin 4 → ShiftVector → ℚ := fun j q =>
    a (physicalPrefix x q,j) - a (shiftTwice (physicalPrefix x q) μ,j)
  have hc : (∑ q : ShiftVector, pair (centralTerms x μ q) a) =
      ∑ m : ShiftVector, ∑ _o : AxisOrder,(pathNumerator m : ℚ) * center m := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro m _
    simp [centralTerms,center]
    ring
  have hs : (∑ j : Fin 4, ∑ q : ShiftVector, pair (connectorTerms x μ j q) a) =
      ∑ m : ShiftVector, ∑ o : AxisOrder,
        (pathNumerator m : ℚ) * (∑ j : Fin 4,
        (stepSign (m j) : ℚ) * conn j (pathPrefix m o j)) := by
    calc
      _ = ∑ j : Fin 4, ∑ q : ShiftVector,
          (targetPathCoefficient j q : ℚ) * conn j q := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro q _
        simp [connectorTerms,conn]
        ring
      _ = ∑ j : Fin 4, ∑ m : ShiftVector, ∑ o : AxisOrder,
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) * conn j (pathPrefix m o j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (prefix_sum j (conn j)).symm
      _ = ∑ m : ShiftVector, ∑ j : Fin 4, ∑ o : AxisOrder,
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) * conn j (pathPrefix m o j) :=
        Finset.sum_comm
      _ = ∑ m : ShiftVector, ∑ o : AxisOrder, ∑ j : Fin 4,
          ((pathNumerator m * stepSign (m j) : ℤ) : ℚ) * conn j (pathPrefix m o j) := by
        apply Finset.sum_congr rfl
        intro m _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m _
        apply Finset.sum_congr rfl
        intro o _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Int.cast_mul,mul_assoc]
  rw [hc,hs,← Finset.sum_add_distrib]
  unfold Qsym
  have hr : (6144 : ℚ) *
      ((∑ m : ShiftVector, ∑ o : AxisOrder,
        (pathNumerator m : ℚ) * pathValue a x μ m o) / 6144) =
      (∑ m : ShiftVector, ∑ o : AxisOrder,
        (pathNumerator m : ℚ) * pathValue a x μ m o) := by ring
  rw [hr]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro o _
  unfold pathValue
  change _ = (pathNumerator m : ℚ) *
    ((∑ j : Fin 4, (stepSign (m j) : ℚ) * conn j (pathPrefix m o j)) + center m)
  ring

/-- A compact normalized form of the same numerator row. -/
def blockTerms (x : SiteZ4) (μ : Fin 4) : Terms LinkZ4 :=
  normalizeLinkTerms (blockNumeratorTerms x μ)

theorem pair_blockTerms (x : SiteZ4) (μ : Fin 4) (a : LinkField ℚ) :
    pair (blockTerms x μ) a = 6144 * Qsym a (x,μ) := by
  rw [blockTerms,pair_normalizeLinkTerms,pair_blockNumeratorTerms]

/-- Coarse plaquette at the origin in the first coordinate plane. -/
def basePlane : Plane := ⟨(0,1),by decide⟩

def basePlaquette : FaceZ4 := (0,basePlane)

/-- The literal blocked boundary of the coarse plaquette, before
division by the common path denominator. -/
def blockedBoundaryTerms : Terms LinkZ4 :=
  blockTerms 0 0 ++ blockTerms (shiftSiteZ4 0 0) 1 ++
    scaleTerms (-1) (blockTerms (shiftSiteZ4 0 1) 0) ++ scaleTerms (-1) (blockTerms 0 1)

theorem pair_blockedBoundaryTerms (a : LinkField ℚ) :
    pair blockedBoundaryTerms a = 6144 * d₁ (Qsym a) basePlaquette := by
  simp [blockedBoundaryTerms,pair_blockTerms,d₁,axisDiff,basePlaquette,basePlane]
  ring

/-- The exact dyadic integer numerator on every axis, with denominator two. -/
def axisNum (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4) (d : Fin 2) : ℤ :=
  if i ∈ J then (if d = 0 then 1 else 0)
  else if ε i = 0 then (if d = 0 then 2 else 0) else 1

theorem axisWeight_eq_num (J : Finset (Fin 4)) (ε : Bits) (i : Fin 4) (d : Fin 2) :
    axisWeight J ε i d = (axisNum J ε i d : ℚ)/2 := by
  by_cases h : i ∈ J <;> by_cases he : ε i = 0 <;> by_cases hd : d = 0 <;>
    norm_num [axisWeight,vertexWeight,axisNum,h,he,hd]

def weightNum (J : Finset (Fin 4)) (ε δ : Bits) : ℤ :=
  ∏ i, axisNum J ε i (δ i)

theorem weight_eq_num (J : Finset (Fin 4)) (ε δ : Bits) :
    weight J ε δ = (weightNum J ε δ : ℚ)/16 := by
  simp only [weight,axisWeight_eq_num,Finset.prod_div_distrib,weightNum,Int.cast_prod]
  norm_num

/-- The existing binary cell-vertex numbering, as an actual bit pattern. -/
def binaryCode (v : Vertex) : Bits :=
  fun i => if vertexBit v i then 1 else 0

theorem binaryCode_injective : Function.Injective binaryCode := by decide

theorem binaryCode_surjective : Function.Surjective binaryCode := by decide

noncomputable def binaryEquiv : Vertex ≃ Bits :=
  Equiv.ofBijective binaryCode ⟨binaryCode_injective,binaryCode_surjective⟩

/-- Integral numerator of the transpose of I₁ on an individual fine
link term. The denominator is multiplied by sixteen. -/
def liftEdge (p : LinkZ4 × ℤ) : Terms LinkZ4 :=
  List.ofFn fun v : Vertex =>
    let δ := binaryCode v
    ((addBits (coarseSite p.1.1) δ,p.1.2),
      p.2 * weightNum {p.1.2} (parity p.1.1) δ)

theorem pair_liftEdge (p : LinkZ4 × ℤ) (a : LinkField ℚ) :
    pair (liftEdge p) a = 16 * (p.2 : ℚ) * I₁ a p.1 := by
  rw [liftEdge,pair_ofFn]
  simp only [Int.cast_mul]
  have he : (∑ v : Vertex, (p.2 : ℚ) *
      (weightNum {p.1.2} (parity p.1.1) (binaryCode v) : ℚ) *
          a (addBits (coarseSite p.1.1) (binaryCode v),p.1.2)) =
      ∑ δ : Bits, (p.2 : ℚ) *
      (weightNum {p.1.2} (parity p.1.1) δ : ℚ) *
          a (addBits (coarseSite p.1.1) δ,p.1.2) :=
    Fintype.sum_equiv binaryEquiv _ _ (fun _ => rfl)
  rw [he]
  unfold I₁ interp cellInterp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  rw [weight_eq_num]
  ring

def liftTerms (t : Terms LinkZ4) : Terms LinkZ4 := t.flatMap liftEdge

theorem pair_liftTerms (t : Terms LinkZ4) (a : LinkField ℚ) :
    pair (liftTerms t) a = 16 * pair t (I₁ a) := by
  induction t with
  | nil => simp [liftTerms]
  | cons p t ih =>
    change pair (liftEdge p ++ liftTerms t) a = _
    rw [pair_append,pair_liftEdge,ih,pair_cons]
    ring

/-- Actual row of the mismatch Qsym I₁ - Id at a coarse origin link,
using the denominator 6144 * 16 = 98304. -/
def mismatchTerms (μ : Fin 4) : Terms LinkZ4 :=
  liftTerms (blockTerms 0 μ) ++ [((0,μ),-98304)]

theorem pair_mismatchTerms (μ : Fin 4) (a : LinkField ℚ) :
    pair (mismatchTerms μ) a = 98304 * (Qsym (I₁ a) (0,μ) - a (0,μ)) := by
  simp [mismatchTerms,pair_liftTerms,pair_blockTerms]
  ring

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

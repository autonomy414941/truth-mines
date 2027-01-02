module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definitions and Claims for the Four-Cell Rectangle-Content Conjecture

Defines `Cell`, `CellMultigraph`, `CellMultigraph.CellLeg`, `CellMultigraph.CellTensor`,
`CellMultigraph.graphTensor`, `CellMultigraph.mergeMatrix`, `FourCellConfig`, `FourCellEdge`,
`k4MinusDiagonalConfig`, `fourCycleConfig`, and all seven headline claims resolving Problem 3
of Majdoddin (`arXiv:2610.41622v1`).
-/

@[expose] public section

namespace TruthMines.Combinatorics.FourCellRectangleContent

open Finset Matrix

/-- The `2^p` cells carved out by `p` binary merges. -/
abbrev Cell (p : ℕ) : Type := Fin p → Bool

/-- A multigraph on the `2^p` cells `Cell p`, with edge index type `E` (allowing parallel edges
and self-loops) and per-edge bond alphabet `Ω : E → Type*`. -/
structure CellMultigraph (p : ℕ) (E : Type*) (Ω : E → Type*) where
  u : E → Cell p
  v : E → Cell p

/-- The leg space held by cell `z : Cell p`: an internal cell state `loc : Loc z`, together with
`z`'s endpoint copies of every edge string incident to `z`. -/
structure CellMultigraph.CellLeg {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (z : Cell p) where
  loc : Loc z
  leftVal : (x : {e : E // G.u e = z}) → Ω x.1
  rightVal : (x : {e : E // G.v e = z}) → Ω x.1

def cellLegEquiv {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (z : Cell p) :
    G.CellLeg Loc z ≃
      Loc z × ((x : {e : E // G.u e = z}) → Ω x.1) × ((x : {e : E // G.v e = z}) → Ω x.1) where
  toFun l := (l.loc, l.leftVal, l.rightVal)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv l := by cases l; rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

noncomputable instance instFintypeCellLeg {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    [Fintype E] [∀ e, Fintype (Ω e)] [∀ z, Fintype (Loc z)] (z : Cell p) :
    Fintype (G.CellLeg Loc z) := by
  classical
  exact Fintype.ofEquiv _ (cellLegEquiv G Loc z).symm

/-- An arbitrary `2^p`-cell piece/tensor over `F` (with no restriction against over-fullness). -/
abbrev CellMultigraph.CellTensor {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (F : Type*) :=
  ((z : Cell p) → G.CellLeg Loc z) → F

/-- The graph tensor `f_G` enforcing equality between the two endpoint copies of every edge `e : E`. -/
def CellMultigraph.graphTensor {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    [Fintype E] [∀ e, DecidableEq (Ω e)] (F : Type*) [Semiring F] : G.CellTensor Loc F :=
  fun cfg =>
    if ∀ e : E, (cfg (G.u e)).leftVal ⟨e, rfl⟩ = (cfg (G.v e)).rightVal ⟨e, rfl⟩
    then 1 else 0

/-- Left (`z m = false`) leg bundle of merge `m : Fin p`. -/
def LeftSide {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (m : Fin p) :=
  (z : {z : Cell p // z m = false}) → G.CellLeg Loc z.1

/-- Right (`z m = true`) leg bundle of merge `m : Fin p`. -/
def RightSide {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (m : Fin p) :=
  (z : {z : Cell p // z m = true}) → G.CellLeg Loc z.1

noncomputable instance instFintypeLeftSide {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    [Fintype E] [∀ e, Fintype (Ω e)] [∀ z, Fintype (Loc z)] (m : Fin p) :
    Fintype (LeftSide G Loc m) := by
  classical
  unfold LeftSide
  infer_instance

noncomputable instance instFintypeRightSide {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    [Fintype E] [∀ e, Fintype (Ω e)] [∀ z, Fintype (Loc z)] (m : Fin p) :
    Fintype (RightSide G Loc m) := by
  classical
  unfold RightSide
  infer_instance

/-- Recombines left (`z m = false`) and right (`z m = true`) cell configurations across merge `m`. -/
def mergeCombine {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (m : Fin p)
    (L : LeftSide G Loc m) (R : RightSide G Loc m) : (z : Cell p) → G.CellLeg Loc z :=
  fun z =>
    match h : z m with
    | false => L ⟨z, h⟩
    | true => R ⟨z, h⟩

/-- Flattening matrix of a `2^p`-cell piece `π` across merge `m : Fin p`. -/
def CellMultigraph.mergeMatrix {p : ℕ} {E : Type*} {Ω : E → Type*} {F : Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*) (m : Fin p)
    (π : G.CellTensor Loc F) : Matrix (LeftSide G Loc m) (RightSide G Loc m) F :=
  Matrix.of fun L R => π (mergeCombine G Loc m L R)


/-- Edge multiplicities of a four-cell configuration cut out by two merges:
* `d`: main diagonal `00 ↔ 11` (crosses both `S_1` and `S_2`),
* `a`: anti-diagonal `01 ↔ 10` (crosses both `S_1` and `S_2`),
* `v1`, `v2`: vertical edges `00 ↔ 10` and `01 ↔ 11` (cross `S_1`, internal to `S_2`),
* `h1`, `h2`: horizontal edges `00 ↔ 01` and `10 ↔ 11` (internal to `S_1`, cross `S_2`). -/
structure FourCellConfig where
  d : ℕ
  a : ℕ
  v1 : ℕ
  v2 : ℕ
  h1 : ℕ
  h2 : ℕ
  deriving DecidableEq

/-- Number of edges of `C` crossing Merge 1 (`S_1 = {00, 01} | {10, 11}`). -/
def FourCellConfig.r1 (C : FourCellConfig) : ℕ := C.d + C.a + C.v1 + C.v2

/-- Number of edges of `C` crossing Merge 2 (`S_2 = {00, 10} | {01, 11}`). -/
def FourCellConfig.r2 (C : FourCellConfig) : ℕ := C.d + C.a + C.h1 + C.h2

/-- Rectangle content `μ = min(d, a)` of `C`: the maximum number of pairs of opposite crossing
diagonals forming `2 × 2` rectangles across the four cells. -/
def FourCellConfig.rectContent (C : FourCellConfig) : ℕ := min C.d C.a

/-- Excess diagonal multiplicity `|d - a| = max(d, a) - min(d, a)`. -/
def FourCellConfig.excessDiag (C : FourCellConfig) : ℕ := max C.d C.a - min C.d C.a

/-- The four cells of `Cell 2 = Fin 2 → Bool`. -/
def cell00 : Cell 2 := fun _ => false
def cell01 : Cell 2 := fun m => decide (m.1 = 1)
def cell10 : Cell 2 := fun m => decide (m.1 = 0)
def cell11 : Cell 2 := fun _ => true

/-- Disjoint union of the six edge bundles of a `FourCellConfig`. -/
inductive FourCellEdge (C : FourCellConfig)
  | diag (i : Fin C.d)
  | anti (i : Fin C.a)
  | vert1 (i : Fin C.v1)
  | vert2 (i : Fin C.v2)
  | horiz1 (i : Fin C.h1)
  | horiz2 (i : Fin C.h2)
  deriving DecidableEq

def fourCellEdgeEquiv (C : FourCellConfig) :
    FourCellEdge C ≃
      ((Fin C.d ⊕ Fin C.a) ⊕ (Fin C.v1 ⊕ Fin C.v2)) ⊕ (Fin C.h1 ⊕ Fin C.h2) where
  toFun e := match e with
    | .diag i => .inl (.inl (.inl i))
    | .anti i => .inl (.inl (.inr i))
    | .vert1 i => .inl (.inr (.inl i))
    | .vert2 i => .inl (.inr (.inr i))
    | .horiz1 i => .inr (.inl i)
    | .horiz2 i => .inr (.inr i)
  invFun s := match s with
    | .inl (.inl (.inl i)) => .diag i
    | .inl (.inl (.inr i)) => .anti i
    | .inl (.inr (.inl i)) => .vert1 i
    | .inl (.inr (.inr i)) => .vert2 i
    | .inr (.inl i) => .horiz1 i
    | .inr (.inr i) => .horiz2 i
  left_inv e := by cases e <;> rfl
  right_inv s := by
    rcases s with ((i | i) | (i | i)) | (i | i) <;> rfl

instance instFintypeFourCellEdge (C : FourCellConfig) : Fintype (FourCellEdge C) :=
  Fintype.ofEquiv _ (fourCellEdgeEquiv C).symm

/-- Realization of `C : FourCellConfig` with bond alphabet `A` as a `CellMultigraph 2`. -/
def FourCellConfig.toMultigraph (C : FourCellConfig) (A : Type*) :
    CellMultigraph 2 (FourCellEdge C) (fun _ => A) where
  u e := match e with
    | .diag _ => cell00
    | .anti _ => cell01
    | .vert1 _ => cell00
    | .vert2 _ => cell01
    | .horiz1 _ => cell00
    | .horiz2 _ => cell10
  v e := match e with
    | .diag _ => cell11
    | .anti _ => cell10
    | .vert1 _ => cell10
    | .vert2 _ => cell11
    | .horiz1 _ => cell01
    | .horiz2 _ => cell11

/-- Merge 1 (`S_1 = {00, 01} | {10, 11}`) index `0 : Fin 2`. -/
def merge1Idx : Fin 2 := ⟨0, by decide⟩

/-- Merge 2 (`S_2 = {00, 10} | {01, 11}`) index `1 : Fin 2`. -/
def merge2Idx : Fin 2 := ⟨1, by decide⟩

/-- Flattening matrix of a four-cell piece `π` across Merge 1 (`S_1`). -/
def FourCellConfig.merge1Matrix {A : Type*} (C : FourCellConfig) (Loc : Cell 2 → Type*) {F : Type*}
    (π : (C.toMultigraph A).CellTensor Loc F) :=
  (C.toMultigraph A).mergeMatrix Loc merge1Idx π

/-- Flattening matrix of a four-cell piece `π` across Merge 2 (`S_2`). -/
def FourCellConfig.merge2Matrix {A : Type*} (C : FourCellConfig) (Loc : Cell 2 → Type*) {F : Type*}
    (π : (C.toMultigraph A).CellTensor Loc F) :=
  (C.toMultigraph A).mergeMatrix Loc merge2Idx π


/-- `K_4` minus one diagonal: `d = 1, a = 0, v1 = v2 = h1 = h2 = 1` (`r_1 = 3, r_2 = 3`). -/
def k4MinusDiagonalConfig : FourCellConfig := ⟨1, 0, 1, 1, 1, 1⟩

/-- The four-cell 4-cycle: `d = 0, a = 0, v1 = v2 = h1 = h2 = 1` (`r_1 = 2, r_2 = 2`). -/
def fourCycleConfig : FourCellConfig := ⟨0, 0, 1, 1, 1, 1⟩

/-- Discrete trade spectrum across `0 ≤ k ≤ 2 * min(d, a)`. -/
def Claim.fourCell_discrete_trade_spectrum.{uA, uLoc, uF, uI} : Prop :=
  ∀ (C : FourCellConfig) {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) →
    ∀ {k : ℕ}, k ≤ 2 * C.rectContent →
    ∃ i ∈ I,
      (Fintype.card A) ^ (C.r1 - k) ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ (C.r2 - (2 * C.rectContent - k)) ≤ #I * (C.merge2Matrix Loc (π i)).rank

/-- Midpoint simultaneous rank bound (`k = min(d, a)`). -/
def Claim.fourCell_midpoint_simultaneous_bound.{uA, uLoc, uF, uI} : Prop :=
  ∀ (C : FourCellConfig) {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) →
    ∃ i ∈ I,
      (Fintype.card A) ^ (C.r1 - C.rectContent) ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ (C.r2 - C.rectContent) ≤ #I * (C.merge2Matrix Loc (π i)).rank

/-- Zero-trade theorem for rectangle-free four-cell configurations (`min(d, a) = 0`). -/
def Claim.fourCell_no_trade_of_rectContent_zero.{uA, uLoc, uF, uI} : Prop :=
  ∀ (C : FourCellConfig), C.rectContent = 0 →
    ∀ {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) →
    ∃ i ∈ I,
      (Fintype.card A) ^ C.r1 ≤ #I * (C.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ C.r2 ≤ #I * (C.merge2Matrix Loc (π i)).rank

/-- Resolution of the `K_4` minus one diagonal open case (`arXiv:2610.41622v1`). -/
def Claim.k4MinusDiagonal_no_trade.{uA, uLoc, uF, uI} : Prop :=
  ∀ {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (k4MinusDiagonalConfig.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg =
      α * (k4MinusDiagonalConfig.toMultigraph A).graphTensor Loc F cfg) →
    ∃ i ∈ I,
      (Fintype.card A) ^ 3 ≤ #I * (k4MinusDiagonalConfig.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ 3 ≤ #I * (k4MinusDiagonalConfig.merge2Matrix Loc (π i)).rank

/-- Resolution of the 4-cycle open case with over-full pieces (`arXiv:2610.41622v1`). -/
def Claim.fourCycle_no_trade_overfull.{uA, uLoc, uF, uI} : Prop :=
  ∀ {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (fourCycleConfig.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg =
      α * (fourCycleConfig.toMultigraph A).graphTensor Loc F cfg) →
    ∃ i ∈ I,
      (Fintype.card A) ^ 2 ≤ #I * (fourCycleConfig.merge1Matrix Loc (π i)).rank ∧
      (Fintype.card A) ^ 2 ≤ #I * (fourCycleConfig.merge2Matrix Loc (π i)).rank

/-- Midpoint `log_2`-rank simultaneous bound. -/
def Claim.fourCell_midpoint_log_rank_bound.{uA, uLoc, uF, uI} : Prop :=
  ∀ (C : FourCellConfig) {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) →
    ∃ i ∈ I,
      ((C.r1 - C.rectContent : ℕ) : ℝ) * Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        Real.logb 2 (C.merge1Matrix Loc (π i)).rank ∧
      ((C.r2 - C.rectContent : ℕ) : ℝ) * Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        Real.logb 2 (C.merge2Matrix Loc (π i)).rank

/-- Continuous one-for-one rectangle-content mixture theorem (`arXiv:2610.41622v1`). -/
def Claim.fourCell_continuous_mixture_trade_bound.{uA, uLoc, uF, uI} : Prop :=
  ∀ (C : FourCellConfig) {A : Type uA} [Fintype A] [Nonempty A] [DecidableEq A]
    {Loc : Cell 2 → Type uLoc} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type uF} [Field F] {ι : Type uI}
    (I : Finset ι) (π : ι → (C.toMultigraph A).CellTensor Loc F)
    {α : F}, α ≠ 0 →
    (∀ cfg, ∑ i ∈ I, π i cfg = α * (C.toMultigraph A).graphTensor Loc F cfg) →
    ∃ iL ∈ I, ∃ iR ∈ I, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      ((C.excessDiag + C.v1 + C.v2 : ℝ) + 2 * θ * C.rectContent) *
          Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        θ * Real.logb 2 (C.merge1Matrix Loc (π iL)).rank +
          (1 - θ) * Real.logb 2 (C.merge1Matrix Loc (π iR)).rank ∧
      ((C.excessDiag + C.h1 + C.h2 : ℝ) + 2 * (1 - θ) * C.rectContent) *
          Real.logb 2 (Fintype.card A) - Real.logb 2 #I ≤
        θ * Real.logb 2 (C.merge2Matrix Loc (π iL)).rank +
          (1 - θ) * Real.logb 2 (C.merge2Matrix Loc (π iR)).rank

end TruthMines.Combinatorics.FourCellRectangleContent

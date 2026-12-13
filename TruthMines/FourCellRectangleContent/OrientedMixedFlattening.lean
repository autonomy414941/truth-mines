module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Oriented Sub-Cell Mixed Flattening for Multigraph Merge Ranks

This module develops the **Oriented Sub-Cell Mixed Flattening** machinery used by
`RectangleContent.lean` to resolve the four-cell rectangle-content conjecture of Ruhollah Majdoddin
(`arXiv:2610.41622v1`, §4.4, §4.8, and §5 Problem 3) with arbitrary finite nonempty internal cell
spaces and **no restriction against over-full pieces**.

Unlike cell-grouped 4-party flattenings, Song-Chen-Sun-Hu inequalities, or quantum functionals
`F^θ`—which treat each cell `z ∈ {0, 1}^p` as an atomic party and therefore fail whenever pieces
are over-full across a merge cut—our mixed flattening splits the edge sub-legs *within* individual
cells according to a chosen active edge subset `S ⊆ E` and edge orientation `dir : E → Bool`,
sending each active edge's `head` copy to the matrix row and its `tail` copy to the matrix column.

Main results:
* `hasRankLe_iff_matrix_rank_le`: Equivalence between outer-product sum rank `HasRankLe` and
  standard Mathlib `Matrix.rank` over any field `F`.
* `HasRankLe.cross_index_penalty`: Cross-index leakage bound for sub-cell mixed flattenings.
* `exists_piece_uniform_polarized_rank_bound`: Polarized uniform bond-dimension `N` theorem proving
  that for every decomposition `∀ cfg, ∑ i ∈ I, π i cfg = α * f_G cfg` (`α ≠ 0`) over any field `F`
  (with finite nonempty internal cell spaces `Loc z` and arbitrary over-full pieces), any active
  edge set `S`, any orientation `dir`, and any per-merge polarity `pol : Fin p → Bool`, there
  exists a **single piece** `i ∈ I` simultaneously satisfying
  `N ^ (#(forwardEdgesPol m) - #(backwardEdgesPol m)) ≤ #I * (mergeMatrix m (π i)).rank`
  for all `m : Fin p`.
-/

@[expose] public section

namespace TruthMines.FourCellRectangleContent

open Finset Matrix

/-! ## Bipartite outer-product rank and equivalence with `Matrix.rank` -/

/-- A matrix `M : Matrix X Y F` has outer-product rank at most `r` if it is a sum of `r` rank-one
products `u k x * v k y`. -/
def HasRankLe {X Y F : Type*} [Semiring F] (M : Matrix X Y F) (r : ℕ) : Prop :=
  ∃ (u : Fin r → X → F) (v : Fin r → Y → F), ∀ x y, M x y = ∑ k : Fin r, u k x * v k y

theorem HasRankLe.zero {X Y F : Type*} [Semiring F] : HasRankLe (0 : Matrix X Y F) 0 :=
  ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun _ _ => by simp⟩

theorem HasRankLe.of_equiv {X Y α F : Type*} [Semiring F] [Fintype α] {M : Matrix X Y F} {r : ℕ}
    (e : α ≃ Fin r) (u : α → X → F) (v : α → Y → F)
    (hM : ∀ x y, M x y = ∑ a : α, u a x * v a y) : HasRankLe M r := by
  refine ⟨fun k => u (e.symm k), fun k => v (e.symm k), fun x y => ?_⟩
  rw [hM x y]
  exact (Equiv.sum_comp e.symm (fun a => u a x * v a y)).symm

theorem HasRankLe.add {X Y F : Type*} [Semiring F] {M₁ M₂ : Matrix X Y F} {r₁ r₂ : ℕ}
    (h₁ : HasRankLe M₁ r₁) (h₂ : HasRankLe M₂ r₂) : HasRankLe (M₁ + M₂) (r₁ + r₂) := by
  rcases h₁ with ⟨u₁, v₁, hM₁⟩
  rcases h₂ with ⟨u₂, v₂, hM₂⟩
  refine ⟨Fin.addCases u₁ u₂, Fin.addCases v₁ v₂, fun x y => ?_⟩
  simp [Matrix.add_apply, hM₁ x y, hM₂ x y, Fin.sum_univ_add]

theorem HasRankLe.mono {X Y F : Type*} [Semiring F] {M : Matrix X Y F} {r₁ r₂ : ℕ}
    (h : HasRankLe M r₁) (hle : r₁ ≤ r₂) : HasRankLe M r₂ := by
  have h0 : HasRankLe (0 : Matrix X Y F) (r₂ - r₁) :=
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => by simp⟩
  have hsum := h.add h0
  rw [add_zero, Nat.add_sub_of_le hle] at hsum
  exact hsum

theorem HasRankLe.transpose {X Y F : Type*} [CommSemiring F] {M : Matrix X Y F} {r : ℕ}
    (h : HasRankLe M r) : HasRankLe Mᵀ r := by
  rcases h with ⟨u, v, hM⟩
  refine ⟨v, u, fun y x => ?_⟩
  rw [Matrix.transpose_apply, hM x y]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem HasRankLe.sum {ι X Y F : Type*} [Semiring F] (s : Finset ι)
    (M : ι → Matrix X Y F) (r : ι → ℕ)
    (h : ∀ i ∈ s, HasRankLe (M i) (r i)) : HasRankLe (∑ i ∈ s, M i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasRankLe.zero (X := X) (Y := Y) (F := F))
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Over any field `F`, `HasRankLe M r` is equivalent to standard Mathlib `M.rank ≤ r`. -/
theorem hasRankLe_iff_matrix_rank_le {X Y F : Type*} [Field F] [Fintype X] [Fintype Y]
    (M : Matrix X Y F) (r : ℕ) : HasRankLe M r ↔ M.rank ≤ r := by
  classical
  constructor
  · rintro ⟨u, v, hM⟩
    let U : Matrix X (Fin r) F := Matrix.of fun x k => u k x
    let V : Matrix (Fin r) Y F := Matrix.of fun k y => v k y
    have hUV : M = U * V := by
      ext x y
      simp [U, V, Matrix.mul_apply, hM x y]
    rw [hUV]
    exact (Matrix.rank_mul_le_left U V).trans ((Matrix.rank_le_card_width U).trans (by simp))
  · intro hr
    let W : Submodule F (X → F) := LinearMap.range M.mulVecLin
    have hd : Module.finrank F W = M.rank := rfl
    let b := Module.finBasis F W
    have hcol : ∀ y : Y, (fun x => M x y) ∈ W := by
      intro y
      refine ⟨fun y' => if y' = y then 1 else 0, ?_⟩
      ext x
      change ∑ y', M x y' * (if y' = y then (1 : F) else 0) = M x y
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · simp
    let w : Y → W := fun y => ⟨fun x => M x y, hcol y⟩
    have hbase : HasRankLe M (Module.finrank F W) := by
      refine ⟨fun k x => (b k : X → F) x, fun k y => b.repr (w y) k, fun x y => ?_⟩
      have hrepr := b.sum_repr (w y)
      have hx := congrArg (fun (z : W) => (z : X → F) x) hrepr
      simp only [w, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at hx
      rw [← hx]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact hbase.mono (hd ▸ hr)

theorem card_le_of_hasRankLe_smul_one {X F : Type*} [Field F] [Fintype X] [DecidableEq X]
    {α : F} (hα : α ≠ 0) {r : ℕ} (h : HasRankLe (α • (1 : Matrix X X F)) r) :
    Fintype.card X ≤ r := by
  have hr : (α • (1 : Matrix X X F)).rank ≤ r := (hasRankLe_iff_matrix_rank_le _ r).1 h
  have h1 : Fintype.card X ≤ (α • (1 : Matrix X X F)).rank := by
    have hid : (α • (1 : Matrix X X F)) * (α⁻¹ • (1 : Matrix X X F)) = 1 := by
      ext x y
      by_cases hxy : x = y <;> simp [Matrix.mul_apply, Matrix.one_apply, hxy, mul_inv_cancel₀ hα]
    calc
      Fintype.card X = (1 : Matrix X X F).rank := Matrix.rank_one.symm
      _ = ((α • (1 : Matrix X X F)) * (α⁻¹ • (1 : Matrix X X F))).rank := by rw [hid]
      _ ≤ (α • (1 : Matrix X X F)).rank := Matrix.rank_mul_le_left _ _
  exact h1.trans hr

/-- Cross-index leakage bound: if `N row col = M (leftMap row (colLeak col)) (rightMap (rowLeak row) col)`
and `HasRankLe M r`, then `N` has rank at most `r * |LeakR| * |LeakC|`. -/
theorem HasRankLe.cross_index_penalty
    {X Y Row Col LeakR LeakC F : Type*} [Semiring F]
    [Fintype LeakR] [DecidableEq LeakR] [Fintype LeakC] [DecidableEq LeakC]
    {M : Matrix X Y F} {r : ℕ} (hM : HasRankLe M r)
    (rowLeak : Row → LeakR) (colLeak : Col → LeakC)
    (leftMap : Row → LeakC → X) (rightMap : LeakR → Col → Y) :
    HasRankLe (Matrix.of fun row col =>
      M (leftMap row (colLeak col)) (rightMap (rowLeak row) col))
      (r * Fintype.card LeakR * Fintype.card LeakC) := by
  rcases hM with ⟨u, v, hM⟩
  have hcard : Fintype.card (Fin r × LeakR × LeakC) =
      r * Fintype.card LeakR * Fintype.card LeakC := by
    simp [Fintype.card_prod, Nat.mul_assoc]
  let e : Fin r × LeakR × LeakC ≃ Fin (r * Fintype.card LeakR * Fintype.card LeakC) :=
    (Fintype.equivFin (Fin r × LeakR × LeakC)).trans (finCongr hcard)
  refine HasRankLe.of_equiv e
    (fun t row => if rowLeak row = t.2.1 then u t.1 (leftMap row t.2.2) else 0)
    (fun t col => if colLeak col = t.2.2 then v t.1 (rightMap t.2.1 col) else 0) ?_
  intro row col
  rw [Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ k : Fin r,
      (∑ lr : LeakR, ∑ lc : LeakC,
        (if rowLeak row = lr then u k (leftMap row lc) else 0) *
          (if colLeak col = lc then v k (rightMap lr col) else 0)) =
        u k (leftMap row (colLeak col)) * v k (rightMap (rowLeak row) col) := by
    intro k
    rw [Finset.sum_eq_single (rowLeak row)]
    · rw [Finset.sum_eq_single (colLeak col)]
      · simp
      · intro lc _ hlc; simp [Ne.symm hlc]
      · simp
    · intro lr _ hlr
      refine Finset.sum_eq_zero fun lc _ => ?_
      simp [Ne.symm hlr]
    · simp
  simp_rw [hinner]
  exact hM _ _

/-! ## `2^p`-cell hypercube multigraph tensors and oriented sub-cell mixed flattening -/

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

/-- Head cell of edge `e` under orientation `dir` (`false`: `u → v`, `true`: `v → u`). -/
def CellMultigraph.head {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (dir : E → Bool) (e : E) : Cell p :=
  if dir e = false then G.u e else G.v e

/-- Tail cell of edge `e` under orientation `dir` (`false`: `u → v`, `true`: `v → u`). -/
def CellMultigraph.tail {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (dir : E → Bool) (e : E) : Cell p :=
  if dir e = false then G.v e else G.u e

/-- Active edge assignment space `(e : S) → Ω e` for `S : Finset E`. -/
abbrev ActiveIdx {E : Type*} (Ω : E → Type*) (S : Finset E) :=
  (x : S) → Ω x.1

/-- Active edges crossing merge `m` forward (`false → true`). -/
def CellMultigraph.forwardEdges {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.head dir e) m = false ∧ (G.tail dir e) m = true

/-- Active edges crossing merge `m` backward (`true → false`). -/
def CellMultigraph.backwardEdges {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.head dir e) m = true ∧ (G.tail dir e) m = false

private def wrongRowEdges {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.head dir e) m = true

private def wrongColEdges {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.tail dir e) m = false

/-- Sub-cell mixed configuration sending each active edge's `head` copy to `row`, its `tail` copy
to `col`, and every inactive edge `e ∉ S` to `base e`. -/
def mixedCfg {p : ℕ} {E : Type*} [DecidableEq E] {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    (S : Finset E) (dir : E → Bool)
    (loc0 : (z : Cell p) → Loc z) (base : (e : E) → Ω e)
    (row col : ActiveIdx Ω S) : (z : Cell p) → G.CellLeg Loc z :=
  fun z =>
    { loc := loc0 z
      leftVal := fun ⟨e, _⟩ =>
        if h : e ∈ S then (if dir e = false then row ⟨e, h⟩ else col ⟨e, h⟩) else base e
      rightVal := fun ⟨e, _⟩ =>
        if h : e ∈ S then (if dir e = false then col ⟨e, h⟩ else row ⟨e, h⟩) else base e }

/-- Oriented sub-cell mixed flattening matrix of a piece `π`. -/
def mixedMatrix {p : ℕ} {E : Type*} [DecidableEq E] {Ω : E → Type*} {F : Type*}
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    (S : Finset E) (dir : E → Bool)
    (loc0 : (z : Cell p) → Loc z) (base : (e : E) → Ω e)
    (π : G.CellTensor Loc F) : Matrix (ActiveIdx Ω S) (ActiveIdx Ω S) F :=
  Matrix.of fun row col => π (mixedCfg G Loc S dir loc0 base row col)

private theorem mixedMatrix_smul_graphTensor
    {p : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*} [∀ e, DecidableEq (Ω e)]
    {F : Type*} [Semiring F]
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    (S : Finset E) (dir : E → Bool)
    (loc0 : (z : Cell p) → Loc z) (base : (e : E) → Ω e) (α : F) :
    mixedMatrix G Loc S dir loc0 base (fun cfg => α * G.graphTensor Loc F cfg) =
      α • (1 : Matrix (ActiveIdx Ω S) (ActiveIdx Ω S) F) := by
  ext row col
  simp only [mixedMatrix, Matrix.of_apply, CellMultigraph.graphTensor, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hcond :
      (∀ e : E, (mixedCfg G Loc S dir loc0 base row col (G.u e)).leftVal ⟨e, rfl⟩ =
        (mixedCfg G Loc S dir loc0 base row col (G.v e)).rightVal ⟨e, rfl⟩) ↔ row = col := by
    constructor
    · intro h
      funext ⟨e, he⟩
      have heq := h e
      cases hd : dir e
      · simpa [mixedCfg, he, hd] using heq
      · simpa [mixedCfg, he, hd] using heq.symm
    · rintro rfl e
      simp [mixedCfg]
  simp [hcond]

private theorem card_activeIdx {E : Type*} [DecidableEq E] (Ω : E → Type*) [∀ e, Fintype (Ω e)]
    (T : Finset E) : Fintype.card (ActiveIdx Ω T) = ∏ e ∈ T, Fintype.card (Ω e) := by
  rw [Fintype.card_pi]
  exact Finset.prod_attach T (fun e => Fintype.card (Ω e))

private theorem mixedMatrix_hasRankLe_of_mergeMatrix
    {p : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*}
    [∀ e, Fintype (Ω e)] [∀ e, DecidableEq (Ω e)]
    {F : Type*} [Semiring F]
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    (S : Finset E) (dir : E → Bool)
    (loc0 : (z : Cell p) → Loc z) (base : (e : E) → Ω e)
    (m : Fin p) (π : G.CellTensor Loc F) {r : ℕ}
    (hπ : HasRankLe (G.mergeMatrix Loc m π) r) :
    HasRankLe (mixedMatrix G Loc S dir loc0 base π)
      (r * (∏ e ∈ wrongRowEdges G S dir m, Fintype.card (Ω e)) *
        (∏ e ∈ wrongColEdges G S dir m, Fintype.card (Ω e))) := by
  let WR := wrongRowEdges G S dir m
  let WC := wrongColEdges G S dir m
  let LeakR := ActiveIdx Ω WR
  let LeakC := ActiveIdx Ω WC
  let rowLeak : ActiveIdx Ω S → LeakR :=
    fun row ⟨e, he⟩ => row ⟨e, (Finset.mem_filter.1 he).1⟩
  let colLeak : ActiveIdx Ω S → LeakC :=
    fun col ⟨e, he⟩ => col ⟨e, (Finset.mem_filter.1 he).1⟩
  let leftMap : ActiveIdx Ω S → LeakC → LeftSide G Loc m :=
    fun row lc ⟨z, hz⟩ =>
      { loc := loc0 z
        leftVal := fun ⟨e, hu⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then row ⟨e, h⟩
            else
              have htail : (G.tail dir e) m = false := by
                have hd' : dir e = true := Bool.eq_true_of_not_eq_false hd
                simp [CellMultigraph.tail, hd', hu, hz]
              lc ⟨e, Finset.mem_filter.2 ⟨h, htail⟩⟩
          else base e
        rightVal := fun ⟨e, hv⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then
              have htail : (G.tail dir e) m = false := by
                simp [CellMultigraph.tail, hd, hv, hz]
              lc ⟨e, Finset.mem_filter.2 ⟨h, htail⟩⟩
            else row ⟨e, h⟩
          else base e }
  let rightMap : LeakR → ActiveIdx Ω S → RightSide G Loc m :=
    fun lr col ⟨z, hz⟩ =>
      { loc := loc0 z
        leftVal := fun ⟨e, hu⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then
              have hhead : (G.head dir e) m = true := by
                simp [CellMultigraph.head, hd, hu, hz]
              lr ⟨e, Finset.mem_filter.2 ⟨h, hhead⟩⟩
            else col ⟨e, h⟩
          else base e
        rightVal := fun ⟨e, hv⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then col ⟨e, h⟩
            else
              have hhead : (G.head dir e) m = true := by
                have hd' : dir e = true := Bool.eq_true_of_not_eq_false hd
                simp [CellMultigraph.head, hd', hv, hz]
              lr ⟨e, Finset.mem_filter.2 ⟨h, hhead⟩⟩
          else base e }
  have hpen := hπ.cross_index_penalty rowLeak colLeak leftMap rightMap
  rw [card_activeIdx Ω WR, card_activeIdx Ω WC] at hpen
  have hmat :
      (Matrix.of fun row col =>
        G.mergeMatrix Loc m π (leftMap row (colLeak col)) (rightMap (rowLeak row) col)) =
      mixedMatrix G Loc S dir loc0 base π := by
    ext row col
    simp only [Matrix.of_apply, CellMultigraph.mergeMatrix, mixedMatrix]
    congr 1
    funext z
    simp only [mergeCombine]
    split
    · next hz =>
        simp only [leftMap, colLeak, mixedCfg]
        refine congrArg₂ (CellMultigraph.CellLeg.mk (loc0 z)) ?_ ?_
        · funext ⟨e, hu⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
        · funext ⟨e, hv⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
    · next hz =>
        simp only [rightMap, rowLeak, mixedCfg]
        refine congrArg₂ (CellMultigraph.CellLeg.mk (loc0 z)) ?_ ?_
        · funext ⟨e, hu⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
        · funext ⟨e, hv⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
  rw [hmat] at hpen
  exact hpen

private theorem forward_wrongRow_wrongCol_prod_eq
    {p : ℕ} {E : Type*} [DecidableEq E] {Ω : E → Type*} [∀ e, Fintype (Ω e)]
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) :
    (∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) *
      ((∏ e ∈ wrongRowEdges G S dir m, Fintype.card (Ω e)) *
        (∏ e ∈ wrongColEdges G S dir m, Fintype.card (Ω e))) =
    (∏ e ∈ S, Fintype.card (Ω e)) *
      (∏ e ∈ G.backwardEdges S dir m, Fintype.card (Ω e)) := by
  simp only [CellMultigraph.forwardEdges, CellMultigraph.backwardEdges, wrongRowEdges,
    wrongColEdges]
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases (G.head dir e) m <;> cases (G.tail dir e) m <;> simp

/-- Polarized forward edges across merge `m`: `head = pol ∧ tail = !pol`. -/
def CellMultigraph.forwardEdgesPol {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (pol : Bool) (m : Fin p) :
    Finset E :=
  S.filter fun e => (G.head dir e) m = pol ∧ (G.tail dir e) m = !pol

/-- Polarized backward edges across merge `m`: `head = !pol ∧ tail = pol`. -/
def CellMultigraph.backwardEdgesPol {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (pol : Bool) (m : Fin p) :
    Finset E :=
  S.filter fun e => (G.head dir e) m = !pol ∧ (G.tail dir e) m = pol

private def wrongRowEdgesTrue {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.head dir e) m = false

private def wrongColEdgesTrue {p : ℕ} {E : Type*} {Ω : E → Type*}
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) : Finset E :=
  S.filter fun e => (G.tail dir e) m = true

private theorem mixedMatrix_hasRankLe_of_mergeMatrix_true
    {p : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*}
    [∀ e, Fintype (Ω e)] [∀ e, DecidableEq (Ω e)]
    {F : Type*} [CommSemiring F]
    (G : CellMultigraph p E Ω) (Loc : Cell p → Type*)
    (S : Finset E) (dir : E → Bool)
    (loc0 : (z : Cell p) → Loc z) (base : (e : E) → Ω e)
    (m : Fin p) (π : G.CellTensor Loc F) {r : ℕ}
    (hπ : HasRankLe (G.mergeMatrix Loc m π) r) :
    HasRankLe (mixedMatrix G Loc S dir loc0 base π)
      (r * (∏ e ∈ wrongRowEdgesTrue G S dir m, Fintype.card (Ω e)) *
        (∏ e ∈ wrongColEdgesTrue G S dir m, Fintype.card (Ω e))) := by
  let WR := wrongRowEdgesTrue G S dir m
  let WC := wrongColEdgesTrue G S dir m
  let LeakR := ActiveIdx Ω WR
  let LeakC := ActiveIdx Ω WC
  let rowLeak : ActiveIdx Ω S → LeakR :=
    fun row ⟨e, he⟩ => row ⟨e, (Finset.mem_filter.1 he).1⟩
  let colLeak : ActiveIdx Ω S → LeakC :=
    fun col ⟨e, he⟩ => col ⟨e, (Finset.mem_filter.1 he).1⟩
  let leftMap : ActiveIdx Ω S → LeakC → RightSide G Loc m :=
    fun row lc ⟨z, hz⟩ =>
      { loc := loc0 z
        leftVal := fun ⟨e, hu⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then row ⟨e, h⟩
            else
              have htail : (G.tail dir e) m = true := by
                have hd' : dir e = true := Bool.eq_true_of_not_eq_false hd
                simp [CellMultigraph.tail, hd', hu, hz]
              lc ⟨e, Finset.mem_filter.2 ⟨h, htail⟩⟩
          else base e
        rightVal := fun ⟨e, hv⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then
              have htail : (G.tail dir e) m = true := by
                simp [CellMultigraph.tail, hd, hv, hz]
              lc ⟨e, Finset.mem_filter.2 ⟨h, htail⟩⟩
            else row ⟨e, h⟩
          else base e }
  let rightMap : LeakR → ActiveIdx Ω S → LeftSide G Loc m :=
    fun lr col ⟨z, hz⟩ =>
      { loc := loc0 z
        leftVal := fun ⟨e, hu⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then
              have hhead : (G.head dir e) m = false := by
                simp [CellMultigraph.head, hd, hu, hz]
              lr ⟨e, Finset.mem_filter.2 ⟨h, hhead⟩⟩
            else col ⟨e, h⟩
          else base e
        rightVal := fun ⟨e, hv⟩ =>
          if h : e ∈ S then
            if hd : dir e = false then col ⟨e, h⟩
            else
              have hhead : (G.head dir e) m = false := by
                have hd' : dir e = true := Bool.eq_true_of_not_eq_false hd
                simp [CellMultigraph.head, hd', hv, hz]
              lr ⟨e, Finset.mem_filter.2 ⟨h, hhead⟩⟩
          else base e }
  have hpen := hπ.transpose.cross_index_penalty rowLeak colLeak leftMap rightMap
  rw [card_activeIdx Ω WR, card_activeIdx Ω WC] at hpen
  have hmat :
      (Matrix.of fun row col =>
        (G.mergeMatrix Loc m π)ᵀ (leftMap row (colLeak col)) (rightMap (rowLeak row) col)) =
      mixedMatrix G Loc S dir loc0 base π := by
    ext row col
    simp only [Matrix.of_apply, Matrix.transpose_apply, CellMultigraph.mergeMatrix, mixedMatrix]
    congr 1
    funext z
    simp only [mergeCombine]
    split
    · next hz =>
        simp only [rightMap, rowLeak, mixedCfg]
        refine congrArg₂ (CellMultigraph.CellLeg.mk (loc0 z)) ?_ ?_
        · funext ⟨e, hu⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
        · funext ⟨e, hv⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
    · next hz =>
        simp only [leftMap, colLeak, mixedCfg]
        refine congrArg₂ (CellMultigraph.CellLeg.mk (loc0 z)) ?_ ?_
        · funext ⟨e, hu⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
        · funext ⟨e, hv⟩
          by_cases h : e ∈ S
          · by_cases hd : dir e = false <;> simp [h, hd]
          · simp [h]
  rw [hmat] at hpen
  exact hpen

private theorem forwardTrue_wrongRowTrue_wrongColTrue_prod_eq
    {p : ℕ} {E : Type*} [DecidableEq E] {Ω : E → Type*} [∀ e, Fintype (Ω e)]
    (G : CellMultigraph p E Ω) (S : Finset E) (dir : E → Bool) (m : Fin p) :
    (∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) *
      ((∏ e ∈ wrongRowEdgesTrue G S dir m, Fintype.card (Ω e)) *
        (∏ e ∈ wrongColEdgesTrue G S dir m, Fintype.card (Ω e))) =
    (∏ e ∈ S, Fintype.card (Ω e)) *
      (∏ e ∈ G.backwardEdgesPol S dir true m, Fintype.card (Ω e)) := by
  simp only [CellMultigraph.forwardEdgesPol, CellMultigraph.backwardEdgesPol, wrongRowEdgesTrue,
    wrongColEdgesTrue]
  rw [Finset.prod_filter, Finset.prod_filter, Finset.prod_filter, Finset.prod_filter,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  cases (G.head dir e) m <;> cases (G.tail dir e) m <;> simp

/-- Polarized uniform bond-dimension `N` theorem allowing each merge `m : Fin p` to choose its
preferred forward polarity `pol m : Bool`. -/
theorem exists_piece_uniform_polarized_rank_bound
    {p : ℕ} {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*}
    [∀ e, Fintype (Ω e)] [∀ e, DecidableEq (Ω e)]
    {Loc : Cell p → Type*} [∀ z, Fintype (Loc z)] [∀ z, Nonempty (Loc z)]
    {F : Type*} [Field F] {ι : Type*}
    (G : CellMultigraph p E Ω) {N : ℕ} (hN : 1 ≤ N)
    (hcard : ∀ e : E, Fintype.card (Ω e) = N)
    (I : Finset ι) (π : ι → G.CellTensor Loc F)
    {α : F} (hα : α ≠ 0)
    (hsum : ∀ cfg, ∑ i ∈ I, π i cfg = α * G.graphTensor Loc F cfg)
    (S : Finset E) (dir : E → Bool) (pol : Fin p → Bool) :
    ∃ i ∈ I, ∀ m : Fin p,
      N ^ (#(G.forwardEdgesPol S dir (pol m) m) - #(G.backwardEdgesPol S dir (pol m) m)) ≤
        #I * (G.mergeMatrix Loc m (π i)).rank := by
  classical
  have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hne : ∀ e, Nonempty (Ω e) := fun e =>
    Fintype.card_pos_iff.1 (by rw [hcard e]; exact hNpos)
  let loc0 : (z : Cell p) → Loc z := fun z => @Classical.arbitrary (Loc z) (by infer_instance)
  let base : (e : E) → Ω e := fun e => @Classical.arbitrary (Ω e) (hne e)
  let M : ι → Matrix (ActiveIdx Ω S) (ActiveIdx Ω S) F :=
    fun i => mixedMatrix G Loc S dir loc0 base (π i)
  have hMsum : ∑ i ∈ I, M i = α • (1 : Matrix (ActiveIdx Ω S) (ActiveIdx Ω S) F) := by
    rw [← mixedMatrix_smul_graphTensor G Loc S dir loc0 base α]
    ext row col
    rw [Matrix.sum_apply]
    simp only [M, mixedMatrix, Matrix.of_apply]
    exact hsum (mixedCfg G Loc S dir loc0 base row col)
  have hTotal : HasRankLe (α • (1 : Matrix (ActiveIdx Ω S) (ActiveIdx Ω S) F))
      (∑ i ∈ I, (M i).rank) := by
    rw [← hMsum]
    exact HasRankLe.sum I M (fun i => (M i).rank)
      (fun i _ => (hasRankLe_iff_matrix_rank_le (M i) (M i).rank).2 le_rfl)
  have hCardLe : ∏ e ∈ S, Fintype.card (Ω e) ≤ ∑ i ∈ I, (M i).rank := by
    rw [← card_activeIdx Ω S]
    exact card_le_of_hasRankLe_smul_one hα hTotal
  have hPosS : 0 < ∏ e ∈ S, Fintype.card (Ω e) :=
    Finset.prod_pos fun e _ => by rw [hcard e]; exact hNpos
  have hIne : I.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.1 hEmpty, Finset.sum_empty] at hCardLe
    exact Nat.not_lt.2 hCardLe hPosS
  obtain ⟨i, hi, hMax⟩ : ∃ i ∈ I, ∏ e ∈ S, Fintype.card (Ω e) ≤ #I * (M i).rank := by
    obtain ⟨i, hi, hmax_all⟩ := Finset.exists_max_image I (fun j => (M j).rank) hIne
    refine ⟨i, hi, hCardLe.trans ?_⟩
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul I (fun j => (M j).rank) (M i).rank hmax_all
  refine ⟨i, hi, fun m => ?_⟩
  have hMergeRank : HasRankLe (G.mergeMatrix Loc m (π i)) (G.mergeMatrix Loc m (π i)).rank :=
    (hasRankLe_iff_matrix_rank_le _ _).2 le_rfl
  have hm : ∏ e ∈ G.forwardEdgesPol S dir (pol m) m, Fintype.card (Ω e) ≤
      #I * (∏ e ∈ G.backwardEdgesPol S dir (pol m) m, Fintype.card (Ω e)) *
        (G.mergeMatrix Loc m (π i)).rank := by
    cases hp : pol m
    · have hf : G.forwardEdgesPol S dir false m = G.forwardEdges S dir m := rfl
      have hb : G.backwardEdgesPol S dir false m = G.backwardEdges S dir m := rfl
      rw [hf, hb]
      have hMixedLe : (M i).rank ≤
          (G.mergeMatrix Loc m (π i)).rank *
            (∏ e ∈ wrongRowEdges G S dir m, Fintype.card (Ω e)) *
            (∏ e ∈ wrongColEdges G S dir m, Fintype.card (Ω e)) :=
        (hasRankLe_iff_matrix_rank_le (M i) _).1
          (mixedMatrix_hasRankLe_of_mergeMatrix G Loc S dir loc0 base m (π i) hMergeRank)
      have hMul :
          (∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) * (∏ e ∈ S, Fintype.card (Ω e)) ≤
            (#I * (∏ e ∈ G.backwardEdges S dir m, Fintype.card (Ω e)) *
              (G.mergeMatrix Loc m (π i)).rank) * (∏ e ∈ S, Fintype.card (Ω e)) := by
        calc
          (∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) * (∏ e ∈ S, Fintype.card (Ω e)) ≤
              (∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) * (#I * (M i).rank) :=
            Nat.mul_le_mul_left _ hMax
          _ ≤ (∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) *
              (#I * ((G.mergeMatrix Loc m (π i)).rank *
                (∏ e ∈ wrongRowEdges G S dir m, Fintype.card (Ω e)) *
                (∏ e ∈ wrongColEdges G S dir m, Fintype.card (Ω e)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMixedLe)
          _ = #I * (G.mergeMatrix Loc m (π i)).rank *
              ((∏ e ∈ G.forwardEdges S dir m, Fintype.card (Ω e)) *
                ((∏ e ∈ wrongRowEdges G S dir m, Fintype.card (Ω e)) *
                  (∏ e ∈ wrongColEdges G S dir m, Fintype.card (Ω e)))) := by ring
          _ = #I * (G.mergeMatrix Loc m (π i)).rank *
              ((∏ e ∈ S, Fintype.card (Ω e)) *
                (∏ e ∈ G.backwardEdges S dir m, Fintype.card (Ω e))) := by
            rw [forward_wrongRow_wrongCol_prod_eq G S dir m]
          _ = (#I * (∏ e ∈ G.backwardEdges S dir m, Fintype.card (Ω e)) *
              (G.mergeMatrix Loc m (π i)).rank) * (∏ e ∈ S, Fintype.card (Ω e)) := by ring
      exact Nat.le_of_mul_le_mul_right hMul hPosS
    · have hMixedLe : (M i).rank ≤
          (G.mergeMatrix Loc m (π i)).rank *
            (∏ e ∈ wrongRowEdgesTrue G S dir m, Fintype.card (Ω e)) *
            (∏ e ∈ wrongColEdgesTrue G S dir m, Fintype.card (Ω e)) :=
        (hasRankLe_iff_matrix_rank_le (M i) _).1
          (mixedMatrix_hasRankLe_of_mergeMatrix_true G Loc S dir loc0 base m (π i) hMergeRank)
      have hMul :
          (∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) *
              (∏ e ∈ S, Fintype.card (Ω e)) ≤
            (#I * (∏ e ∈ G.backwardEdgesPol S dir true m, Fintype.card (Ω e)) *
              (G.mergeMatrix Loc m (π i)).rank) * (∏ e ∈ S, Fintype.card (Ω e)) := by
        calc
          (∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) *
              (∏ e ∈ S, Fintype.card (Ω e)) ≤
              (∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) * (#I * (M i).rank) :=
            Nat.mul_le_mul_left _ hMax
          _ ≤ (∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) *
              (#I * ((G.mergeMatrix Loc m (π i)).rank *
                (∏ e ∈ wrongRowEdgesTrue G S dir m, Fintype.card (Ω e)) *
                (∏ e ∈ wrongColEdgesTrue G S dir m, Fintype.card (Ω e)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hMixedLe)
          _ = #I * (G.mergeMatrix Loc m (π i)).rank *
              ((∏ e ∈ G.forwardEdgesPol S dir true m, Fintype.card (Ω e)) *
                ((∏ e ∈ wrongRowEdgesTrue G S dir m, Fintype.card (Ω e)) *
                  (∏ e ∈ wrongColEdgesTrue G S dir m, Fintype.card (Ω e)))) := by ring
          _ = #I * (G.mergeMatrix Loc m (π i)).rank *
              ((∏ e ∈ S, Fintype.card (Ω e)) *
                (∏ e ∈ G.backwardEdgesPol S dir true m, Fintype.card (Ω e))) := by
            rw [forwardTrue_wrongRowTrue_wrongColTrue_prod_eq G S dir m]
          _ = (#I * (∏ e ∈ G.backwardEdgesPol S dir true m, Fintype.card (Ω e)) *
              (G.mergeMatrix Loc m (π i)).rank) * (∏ e ∈ S, Fintype.card (Ω e)) := by ring
      exact Nat.le_of_mul_le_mul_right hMul hPosS
  simp only [hcard, Finset.prod_const] at hm
  by_cases hle :
      #(G.backwardEdgesPol S dir (pol m) m) ≤ #(G.forwardEdgesPol S dir (pol m) m)
  · have hsplit :
        N ^ #(G.forwardEdgesPol S dir (pol m) m) =
          N ^ (#(G.forwardEdgesPol S dir (pol m) m) - #(G.backwardEdgesPol S dir (pol m) m)) *
            N ^ #(G.backwardEdgesPol S dir (pol m) m) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit] at hm
    have hposB : 0 < N ^ #(G.backwardEdgesPol S dir (pol m) m) := Nat.pow_pos hNpos
    have hm' :
        N ^ (#(G.forwardEdgesPol S dir (pol m) m) - #(G.backwardEdgesPol S dir (pol m) m)) *
          N ^ #(G.backwardEdgesPol S dir (pol m) m) ≤
        (#I * (G.mergeMatrix Loc m (π i)).rank) * N ^ #(G.backwardEdgesPol S dir (pol m) m) := by
      calc
        N ^ (#(G.forwardEdgesPol S dir (pol m) m) - #(G.backwardEdgesPol S dir (pol m) m)) *
            N ^ #(G.backwardEdgesPol S dir (pol m) m) ≤
          #I * N ^ #(G.backwardEdgesPol S dir (pol m) m) * (G.mergeMatrix Loc m (π i)).rank := hm
        _ = (#I * (G.mergeMatrix Loc m (π i)).rank) *
            N ^ #(G.backwardEdgesPol S dir (pol m) m) := by ring
    exact Nat.le_of_mul_le_mul_right hm' hposB
  · have hzero :
        #(G.forwardEdgesPol S dir (pol m) m) - #(G.backwardEdgesPol S dir (pol m) m) = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
    rw [hzero, pow_zero]
    have hIpos : 1 ≤ #I := Finset.one_le_card.2 ⟨i, hi⟩
    have hRpos : 1 ≤ (G.mergeMatrix Loc m (π i)).rank := by
      by_contra hR0
      have h0 : (G.mergeMatrix Loc m (π i)).rank = 0 := by omega
      rw [h0, mul_zero] at hm
      exact Nat.not_lt.2 hm (Nat.pow_pos hNpos)
    exact Nat.mul_le_mul hIpos hRpos

end TruthMines.FourCellRectangleContent

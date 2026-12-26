/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FrobeniusJordanCrossingWires.Statement
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Grid Rectangle Decoupling and Transpose Duality for Mod-`2` Communication Cliques

Given `N = g ^ 2` sites identified with `Fin g × Fin g`, this module:
1. partitions `CliqueEdge N` into aligned edges (`r₁ = r₂` or `c₁ = c₂`) and the two crossing
   diagonals (`diagMain`, `diagAnti`) of each grid rectangle `rect : CliqueEdge g × CliqueEdge g`;
2. decouples all crossing diagonals into half-rectangle corner pairs `HalfRect g = (CliqueEdge g ×
   CliqueEdge g) × Bool` weighted by `crossingWire w = A + C`, expanding `K.value` over all
   `χ : RectChoice g` as `K.value = ∑ χ, rectBranchValue hN A C K χ`; and
3. establishes exact grid-transpose duality `(r, c) ↔ (c, r)` turning `C`-heavy choices `χ` into
   `A'`-heavy choices `transposeChoice χ` with `A' x y u v = C x u y v` (which admits a row cut
   whenever `C` admits a column cut).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.FrobeniusJordanCrossingWires

open scoped BigOperators

/-! ## Basic `CliqueEdge` Identities and Cardinality -/

lemma mkCliqueEdge_of_lt {N : ℕ} {u v : Fin N} (h : u < v) :
    mkCliqueEdge u v (ne_of_lt h) = ⟨(u, v), h⟩ := by
  unfold mkCliqueEdge
  simp only [h, ↓reduceDIte]

lemma mkCliqueEdge_of_gt {N : ℕ} {u v : Fin N} (h : v < u) :
    mkCliqueEdge u v (ne_of_gt h) = ⟨(v, u), h⟩ := by
  unfold mkCliqueEdge
  have hnlt : ¬ (u < v) := not_lt.mpr (le_of_lt h)
  simp only [hnlt, ↓reduceDIte]

lemma mkCliqueEdge_symm {N : ℕ} (u v : Fin N) (h : u ≠ v) :
    mkCliqueEdge u v h = mkCliqueEdge v u h.symm := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [mkCliqueEdge_of_lt hlt, mkCliqueEdge_of_gt hlt]
  · rw [mkCliqueEdge_of_gt hgt, mkCliqueEdge_of_lt hgt]

lemma mkCliqueEdge_self {N : ℕ} (e : CliqueEdge N) :
    mkCliqueEdge e.1.1 e.1.2 (ne_of_lt e.2) = e := by
  rw [mkCliqueEdge_of_lt e.2]

lemma mkCliqueEdge_endpoints {N : ℕ} {u v : Fin N} (h : u ≠ v) :
    ((mkCliqueEdge u v h).1.1 = u ∧ (mkCliqueEdge u v h).1.2 = v) ∨
      ((mkCliqueEdge u v h).1.1 = v ∧ (mkCliqueEdge u v h).1.2 = u) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [mkCliqueEdge_of_lt hlt]; exact Or.inl ⟨rfl, rfl⟩
  · rw [mkCliqueEdge_of_gt hgt]; exact Or.inr ⟨rfl, rfl⟩

lemma mkCliqueEdge_eq_iff {N : ℕ} {u₁ v₁ u₂ v₂ : Fin N} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    mkCliqueEdge u₁ v₁ h₁ = mkCliqueEdge u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro hEq
    have hfst : (mkCliqueEdge u₁ v₁ h₁).1.1 = (mkCliqueEdge u₂ v₂ h₂).1.1 :=
      congrArg (fun e => e.1.1) hEq
    have hsnd : (mkCliqueEdge u₁ v₁ h₁).1.2 = (mkCliqueEdge u₂ v₂ h₂).1.2 :=
      congrArg (fun e => e.1.2) hEq
    rcases mkCliqueEdge_endpoints h₁ with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
      rcases mkCliqueEdge_endpoints h₂ with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact Or.inl ⟨ha1.symm.trans (hfst.trans ha2), hb1.symm.trans (hsnd.trans hb2)⟩
    · exact Or.inr ⟨ha1.symm.trans (hfst.trans ha2), hb1.symm.trans (hsnd.trans hb2)⟩
    · exact Or.inr ⟨hb1.symm.trans (hsnd.trans hb2), ha1.symm.trans (hfst.trans ha2)⟩
    · exact Or.inl ⟨hb1.symm.trans (hsnd.trans hb2), ha1.symm.trans (hfst.trans ha2)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact mkCliqueEdge_symm u₁ v₁ h₁

/-- `2 * |CliqueEdge g| = g * (g - 1)` for every `g : ℕ`. -/
lemma two_mul_card_cliqueEdge (g : ℕ) :
    2 * Fintype.card (CliqueEdge g) = g * (g - 1) := by
  let Off := {p : Fin g × Fin g // p.1 ≠ p.2}
  let e : CliqueEdge g × Bool ≃ Off :=
    { toFun := fun ⟨edge, dir⟩ =>
        if dir = false then ⟨(edge.1.1, edge.1.2), ne_of_lt edge.2⟩
        else ⟨(edge.1.2, edge.1.1), (ne_of_lt edge.2).symm⟩
      invFun := fun ⟨p, hne⟩ => (mkCliqueEdge p.1 p.2 hne, decide (p.2 < p.1))
      left_inv := fun ⟨edge, dir⟩ => by
        cases dir
        · dsimp
          have hn : ¬ (edge.1.2 < edge.1.1) := not_lt.mpr (le_of_lt edge.2)
          rw [mkCliqueEdge_self, decide_eq_false hn]
        · dsimp
          rw [mkCliqueEdge_symm, mkCliqueEdge_self, decide_eq_true edge.2]
      right_inv := fun ⟨⟨u, v⟩, hne⟩ => by
        dsimp
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hn : ¬ (v < u) := not_lt.mpr (le_of_lt hlt)
          simp [hn, mkCliqueEdge_of_lt hlt]
        · simp [hgt, mkCliqueEdge_of_gt hgt] }
  have hcard_e : Fintype.card (CliqueEdge g × Bool) = Fintype.card Off := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at hcard_e
  rw [hcard_e]
  have hpart : (Finset.univ : Finset (Fin g × Fin g)).card =
      ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 ≠ p.2)).card +
        ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; by_cases h : p.1 = p.2 <;> simp [h]
    · rw [Finset.disjoint_filter]; intro _ _ hne heq; exact hne heq
  have hdiag :
      ((Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2)).card = g := by
    have hEq : (Finset.univ : Finset (Fin g × Fin g)).filter (fun p => p.1 = p.2) =
        (Finset.univ : Finset (Fin g)).image (fun r => (r, r)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨r, hr⟩ => by rw [← hr]⟩
    rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_subtype]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hpart
  rcases Nat.eq_zero_or_pos g with rfl | hgpos
  · simp at hpart ⊢
  · zify [hgpos] at hpart ⊢
    nlinarith

/-! ## Permutation Action on `CliqueEdge` and `PartyClique` -/

def permCliqueEdge {N : ℕ} (σ : Equiv.Perm (Fin N)) : CliqueEdge N ≃ CliqueEdge N where
  toFun e := mkCliqueEdge (σ e.1.1) (σ e.1.2) (σ.injective.ne (ne_of_lt e.2))
  invFun e := mkCliqueEdge (σ.symm e.1.1) (σ.symm e.1.2) (σ.symm.injective.ne (ne_of_lt e.2))
  left_inv e := by
    dsimp
    rcases mkCliqueEdge_endpoints (σ.injective.ne (ne_of_lt e.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp_rw [h1, h2, Equiv.symm_apply_apply]
      exact mkCliqueEdge_self e
    · simp_rw [h1, h2, Equiv.symm_apply_apply]
      rw [mkCliqueEdge_symm]
      exact mkCliqueEdge_self e
  right_inv e := by
    dsimp
    rcases mkCliqueEdge_endpoints (σ.symm.injective.ne (ne_of_lt e.2)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp_rw [h1, h2, Equiv.apply_symm_apply]
      exact mkCliqueEdge_self e
    · simp_rw [h1, h2, Equiv.apply_symm_apply]
      rw [mkCliqueEdge_symm]
      exact mkCliqueEdge_self e

lemma permCliqueEdge_mk {N : ℕ} (σ : Equiv.Perm (Fin N)) (u v : Fin N) (h : u ≠ v) :
    permCliqueEdge σ (mkCliqueEdge u v h) =
      mkCliqueEdge (σ u) (σ v) (σ.injective.ne h) := by
  dsimp [permCliqueEdge]
  rcases mkCliqueEdge_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp_rw [h1, h2]
  · simp_rw [h1, h2]
    exact mkCliqueEdge_symm (σ v) (σ u) _

/-- Relabel site indices of `K : PartyClique N w` along `σ : Equiv.Perm (Fin N)` so new site `i'`
simulates old site `σ.symm i'`. -/
def permPartyClique {N w : ℕ} (σ : Equiv.Perm (Fin N)) (K : PartyClique N w) :
    PartyClique N w where
  siteFn i' view' :=
    K.siteFn (σ.symm i') (fun ⟨j, hne⟩ =>
      view' ⟨σ j, fun hEq => hne (by simpa using congrArg σ.symm hEq)⟩)

/-! ## `g × g` Grid Coordinates and Involution Transpose `gridSwapPerm` -/

def gridEquiv {N g : ℕ} (hN : N = g ^ 2) : Fin N ≃ Fin g × Fin g :=
  (finCongr (by rw [hN, sq])).trans finProdFinEquiv.symm

def rowOf {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) : Fin g :=
  (gridEquiv hN o).1

def colOf {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) : Fin g :=
  (gridEquiv hN o).2

def ofGrid {N g : ℕ} (hN : N = g ^ 2) (r c : Fin g) : Fin N :=
  (gridEquiv hN).symm (r, c)

@[simp] lemma rowOf_ofGrid {N g : ℕ} (hN : N = g ^ 2) (r c : Fin g) :
    rowOf hN (ofGrid hN r c) = r := by
  dsimp [rowOf, ofGrid]
  rw [Equiv.apply_symm_apply]

@[simp] lemma colOf_ofGrid {N g : ℕ} (hN : N = g ^ 2) (r c : Fin g) :
    colOf hN (ofGrid hN r c) = c := by
  dsimp [colOf, ofGrid]
  rw [Equiv.apply_symm_apply]

@[simp] lemma ofGrid_rowOf_colOf {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) :
    ofGrid hN (rowOf hN o) (colOf hN o) = o := by
  dsimp [ofGrid, rowOf, colOf]
  exact (gridEquiv hN).symm_apply_apply o

lemma grid_ext {N g : ℕ} (hN : N = g ^ 2) {o₁ o₂ : Fin N}
    (hr : rowOf hN o₁ = rowOf hN o₂) (hc : colOf hN o₁ = colOf hN o₂) : o₁ = o₂ := by
  rw [← ofGrid_rowOf_colOf hN o₁, ← ofGrid_rowOf_colOf hN o₂, hr, hc]

/-- Involution `(r, c) ↦ (c, r)` on `Fin N` (self-inverse definitionally: `symm = id`). -/
def gridSwapPerm {N g : ℕ} (hN : N = g ^ 2) : Equiv.Perm (Fin N) where
  toFun o := ofGrid hN (colOf hN o) (rowOf hN o)
  invFun o := ofGrid hN (colOf hN o) (rowOf hN o)
  left_inv o := by dsimp; rw [colOf_ofGrid, rowOf_ofGrid, ofGrid_rowOf_colOf]
  right_inv o := by dsimp; rw [colOf_ofGrid, rowOf_ofGrid, ofGrid_rowOf_colOf]

@[simp] lemma rowOf_gridSwapPerm {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) :
    rowOf hN (gridSwapPerm hN o) = colOf hN o :=
  rowOf_ofGrid hN (colOf hN o) (rowOf hN o)

@[simp] lemma colOf_gridSwapPerm {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) :
    colOf hN (gridSwapPerm hN o) = rowOf hN o :=
  colOf_ofGrid hN (colOf hN o) (rowOf hN o)

@[simp] lemma gridSwapPerm_involutive {N g : ℕ} (hN : N = g ^ 2) (o : Fin N) :
    gridSwapPerm hN (gridSwapPerm hN o) = o :=
  (gridSwapPerm hN).left_inv o

@[simp] lemma gridSwapPerm_symm {N g : ℕ} (hN : N = g ^ 2) :
    (gridSwapPerm hN).symm = gridSwapPerm hN := rfl

/-! ## Aligned vs. Crossing Grid Edges and Half-Rectangle Decoupling -/

abbrev IsAlignedPair {N g : ℕ} (hN : N = g ^ 2) (u v : Fin N) : Prop :=
  rowOf hN u = rowOf hN v ∨ colOf hN u = colOf hN v

lemma isAlignedPair_comm {N g : ℕ} (hN : N = g ^ 2) {u v : Fin N} :
    IsAlignedPair hN u v ↔ IsAlignedPair hN v u :=
  ⟨fun h => h.elim (fun hr => Or.inl hr.symm) (fun hc => Or.inr hc.symm),
   fun h => h.elim (fun hr => Or.inl hr.symm) (fun hc => Or.inr hc.symm)⟩

abbrev IsAlignedEdge {N g : ℕ} (hN : N = g ^ 2) (e : CliqueEdge N) : Prop :=
  IsAlignedPair hN e.1.1 e.1.2

lemma isAlignedEdge_mk {N g : ℕ} (hN : N = g ^ 2) {u v : Fin N} (h : u ≠ v) :
    IsAlignedEdge hN (mkCliqueEdge u v h) ↔ IsAlignedPair hN u v := by
  unfold IsAlignedEdge
  rcases mkCliqueEdge_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact isAlignedPair_comm hN

abbrev AlignedEdge {N g : ℕ} (hN : N = g ^ 2) : Type :=
  {e : CliqueEdge N // IsAlignedEdge hN e}

abbrev AlignedLabeling {N g : ℕ} (hN : N = g ^ 2) (w : ℕ) : Type :=
  AlignedEdge hN → (Fin w → ZMod 2)

/-- Half-rectangle `(rect, isBottom)`: `(rect, false)` holds top-row corners `(tl, tr)` in row
`rect.1.1.1`, and `(rect, true)` holds bottom-row corners `(bl, br)` in row `rect.1.1.2`. -/
abbrev HalfRect (g : ℕ) : Type :=
  (CliqueEdge g × CliqueEdge g) × Bool

def halfRectRow {g : ℕ} (hr : HalfRect g) : Fin g :=
  if hr.2 = false then hr.1.1.1.1 else hr.1.1.1.2

abbrev HalfRectLabeling (g w : ℕ) : Type :=
  HalfRect g → (Fin w → ZMod 2) × (Fin w → ZMod 2)

/-- Main diagonal `{(r₁, c₁), (r₂, c₂)}` (`r₁ < r₂, c₁ < c₂`) of `rect : CliqueEdge g × CliqueEdge g`. -/
def diagMain {N g : ℕ} (hN : N = g ^ 2) (rect : CliqueEdge g × CliqueEdge g) : CliqueEdge N :=
  mkCliqueEdge (ofGrid hN rect.1.1.1 rect.2.1.1) (ofGrid hN rect.1.1.2 rect.2.1.2)
    (fun hEq => ne_of_lt rect.1.2 (by simpa using congrArg (rowOf hN) hEq))

/-- Anti-diagonal `{(r₁, c₂), (r₂, c₁)}` (`r₁ < r₂, c₁ < c₂`) of `rect : CliqueEdge g × CliqueEdge g`. -/
def diagAnti {N g : ℕ} (hN : N = g ^ 2) (rect : CliqueEdge g × CliqueEdge g) : CliqueEdge N :=
  mkCliqueEdge (ofGrid hN rect.1.1.1 rect.2.1.2) (ofGrid hN rect.1.1.2 rect.2.1.1)
    (fun hEq => ne_of_lt rect.1.2 (by simpa using congrArg (rowOf hN) hEq))

lemma not_isAlignedEdge_diagMain {N g : ℕ} (hN : N = g ^ 2)
    (rect : CliqueEdge g × CliqueEdge g) : ¬ IsAlignedEdge hN (diagMain hN rect) := by
  unfold diagMain
  rw [isAlignedEdge_mk]
  rintro (hr | hc)
  · simp only [rowOf_ofGrid] at hr
    exact ne_of_lt rect.1.2 hr
  · simp only [colOf_ofGrid] at hc
    exact ne_of_lt rect.2.2 hc

lemma not_isAlignedEdge_diagAnti {N g : ℕ} (hN : N = g ^ 2)
    (rect : CliqueEdge g × CliqueEdge g) : ¬ IsAlignedEdge hN (diagAnti hN rect) := by
  unfold diagAnti
  rw [isAlignedEdge_mk]
  rintro (hr | hc)
  · simp only [rowOf_ofGrid] at hr
    exact ne_of_lt rect.1.2 hr
  · simp only [colOf_ofGrid] at hc
    exact (ne_of_lt rect.2.2).symm hc

/-- Decoupled incident view seen by site `o : Fin N` from `L_al` (on aligned incident edges) and `Q`
(on crossing incident edges, reading only half-rectangles in row `rowOf hN o`). -/
def decoupledIncident {N g w : ℕ} (hN : N = g ^ 2)
    (L_al : AlignedLabeling hN w) (Q : HalfRectLabeling g w)
    (o : Fin N) (j : {j : Fin N // j ≠ o}) : Fin w → ZMod 2 :=
  if hal : IsAlignedPair hN o j.1 then
    L_al ⟨mkCliqueEdge o j.1 j.2.symm, (isAlignedEdge_mk hN j.2.symm).mpr hal⟩
  else
    let rect : CliqueEdge g × CliqueEdge g :=
      (mkCliqueEdge (rowOf hN o) (rowOf hN j.1) (fun hr => hal (Or.inl hr)),
       mkCliqueEdge (colOf hN o) (colOf hN j.1) (fun hc => hal (Or.inr hc)))
    let pair := Q (rect, decide (rowOf hN j.1 < rowOf hN o))
    if colOf hN o < colOf hN j.1 then pair.1 else pair.2

/-- Single-`χ` decoupled branch contribution to `K.value`. -/
def rectBranchValue {N g w : ℕ} (hN : N = g ^ 2)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (K : PartyClique N w) (χ : RectChoice g) : ZMod 2 :=
  ∑ L_al : AlignedLabeling hN w,
    ∑ Q : HalfRectLabeling g w,
      (∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)) *
        (∏ rect : CliqueEdge g × CliqueEdge g,
          if χ rect = false then
            A (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2
          else
            C (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2)

/-! ## Exact Partition Identity `K.value = ∑ χ, rectBranchValue hN A C K χ` -/

attribute [local instance] Classical.propDecidable

private def consistentCornersFinset (g w : ℕ) : Finset (HalfRectLabeling g w) :=
  Finset.univ.filter (fun Q =>
    ∀ rect : CliqueEdge g × CliqueEdge g,
      (Q (rect, false)).1 = (Q (rect, true)).2 ∧
        (Q (rect, false)).2 = (Q (rect, true)).1)

private abbrev ConsistentCorners (g w : ℕ) : Type :=
  {Q : HalfRectLabeling g w // Q ∈ consistentCornersFinset g w}

private def edgeToDecoupled {N g w : ℕ} (hN : N = g ^ 2) (L : EdgeLabeling N w) :
    AlignedLabeling hN w × ConsistentCorners g w :=
  (fun e => L e.1,
   ⟨fun ⟨rect, isBot⟩ =>
      if isBot = false then (L (diagMain hN rect), L (diagAnti hN rect))
      else (L (diagAnti hN rect), L (diagMain hN rect)),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _rect => ⟨rfl, rfl⟩⟩⟩)

private def decoupledToEdge {N g w : ℕ} (hN : N = g ^ 2)
    (p : AlignedLabeling hN w × ConsistentCorners g w) : EdgeLabeling N w :=
  fun e =>
    if hal : IsAlignedEdge hN e then
      p.1 ⟨e, hal⟩
    else
      let r_a := rowOf hN e.1.1
      let r_b := rowOf hN e.1.2
      let c_a := colOf hN e.1.1
      let c_b := colOf hN e.1.2
      let rect : CliqueEdge g × CliqueEdge g :=
        (mkCliqueEdge r_a r_b (fun hr => hal (Or.inl hr)),
         mkCliqueEdge c_a c_b (fun hc => hal (Or.inr hc)))
      if (r_a < r_b ↔ c_a < c_b) then
        (p.2.1 (rect, false)).1
      else
        (p.2.1 (rect, false)).2

private lemma crossing_edge_classify {N g : ℕ} (hN : N = g ^ 2)
    {u v : Fin N} (hne : u ≠ v) (hnal : ¬ IsAlignedPair hN u v) :
    let r_u := rowOf hN u
    let r_v := rowOf hN v
    let c_u := colOf hN u
    let c_v := colOf hN v
    let rect : CliqueEdge g × CliqueEdge g :=
      (mkCliqueEdge r_u r_v (fun hr => hnal (Or.inl hr)),
       mkCliqueEdge c_u c_v (fun hc => hnal (Or.inr hc)))
    if (r_u < r_v ↔ c_u < c_v) then
      mkCliqueEdge u v hne = diagMain hN rect
    else
      mkCliqueEdge u v hne = diagAnti hN rect := by
  have hr_ne : rowOf hN u ≠ rowOf hN v := fun hr => hnal (Or.inl hr)
  have hc_ne : colOf hN u ≠ colOf hN v := fun hc => hnal (Or.inr hc)
  dsimp only
  rcases lt_or_gt_of_ne hr_ne with hru | hrv <;> rcases lt_or_gt_of_ne hc_ne with hcu | hcv
  · have hiff : (rowOf hN u < rowOf hN v ↔ colOf hN u < colOf hN v) := ⟨fun _ => hcu, fun _ => hru⟩
    simp only [hiff, ↓reduceIte]
    unfold diagMain
    rw [mkCliqueEdge_eq_iff, mkCliqueEdge_of_lt hru, mkCliqueEdge_of_lt hcu]
    exact Or.inl ⟨(ofGrid_rowOf_colOf hN u).symm, (ofGrid_rowOf_colOf hN v).symm⟩
  · have hngu : ¬ (colOf hN u < colOf hN v) := not_lt.mpr (le_of_lt hcv)
    have hiff : ¬ (rowOf hN u < rowOf hN v ↔ colOf hN u < colOf hN v) :=
      fun h => hngu (h.mp hru)
    simp only [hiff, ↓reduceIte]
    unfold diagAnti
    rw [mkCliqueEdge_eq_iff, mkCliqueEdge_of_lt hru, mkCliqueEdge_of_gt hcv]
    exact Or.inl ⟨(ofGrid_rowOf_colOf hN u).symm, (ofGrid_rowOf_colOf hN v).symm⟩
  · have hnru : ¬ (rowOf hN u < rowOf hN v) := not_lt.mpr (le_of_lt hrv)
    have hiff : ¬ (rowOf hN u < rowOf hN v ↔ colOf hN u < colOf hN v) :=
      fun h => hnru (h.mpr hcu)
    simp only [hiff, ↓reduceIte]
    unfold diagAnti
    rw [mkCliqueEdge_eq_iff, mkCliqueEdge_of_gt hrv, mkCliqueEdge_of_lt hcu]
    exact Or.inr ⟨(ofGrid_rowOf_colOf hN u).symm, (ofGrid_rowOf_colOf hN v).symm⟩
  · have hnru : ¬ (rowOf hN u < rowOf hN v) := not_lt.mpr (le_of_lt hrv)
    have hnku : ¬ (colOf hN u < colOf hN v) := not_lt.mpr (le_of_lt hcv)
    have hiff : (rowOf hN u < rowOf hN v ↔ colOf hN u < colOf hN v) :=
      ⟨fun h => False.elim (hnru h), fun h => False.elim (hnku h)⟩
    simp only [hiff, ↓reduceIte]
    unfold diagMain
    rw [mkCliqueEdge_eq_iff, mkCliqueEdge_of_gt hrv, mkCliqueEdge_of_gt hcv]
    exact Or.inr ⟨(ofGrid_rowOf_colOf hN u).symm, (ofGrid_rowOf_colOf hN v).symm⟩

private def edgeDecoupledEquiv {N g w : ℕ} (hN : N = g ^ 2) :
    EdgeLabeling N w ≃ AlignedLabeling hN w × ConsistentCorners g w where
  toFun := edgeToDecoupled hN
  invFun := decoupledToEdge hN
  left_inv L := by
    funext e
    unfold decoupledToEdge edgeToDecoupled
    by_cases hal : IsAlignedEdge hN e
    · simp only [hal, ↓reduceDIte]
    · simp only [hal, ↓reduceDIte]
      have hcl := crossing_edge_classify hN (ne_of_lt e.2) hal
      dsimp only at hcl ⊢
      rw [mkCliqueEdge_self] at hcl
      by_cases hiff : (rowOf hN e.1.1 < rowOf hN e.1.2 ↔ colOf hN e.1.1 < colOf hN e.1.2)
      · simp only [hiff, ↓reduceIte] at hcl ⊢
        rw [← hcl]
      · simp only [hiff, ↓reduceIte] at hcl ⊢
        rw [← hcl]
  right_inv := fun ⟨L_al, Q, hQ⟩ => by
    apply Prod.ext
    · funext ⟨e, hal⟩
      unfold edgeToDecoupled decoupledToEdge
      dsimp only
      simp only [hal, ↓reduceDIte]
    · apply Subtype.ext
      have hMain : ∀ rect : CliqueEdge g × CliqueEdge g,
          decoupledToEdge hN (L_al, ⟨Q, hQ⟩) (diagMain hN rect) = (Q (rect, false)).1 := by
        intro rect
        have hnal := not_isAlignedEdge_diagMain hN rect
        unfold decoupledToEdge
        simp only [hnal, ↓reduceDIte]
        rcases mkCliqueEdge_endpoints
          (fun hEq => ne_of_lt rect.1.2 (by simpa using congrArg (rowOf hN) hEq) :
            ofGrid hN rect.1.1.1 rect.2.1.1 ≠ ofGrid hN rect.1.1.2 rect.2.1.2) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change (if (rowOf hN (diagMain hN rect).1.1 < rowOf hN (diagMain hN rect).1.2 ↔
              colOf hN (diagMain hN rect).1.1 < colOf hN (diagMain hN rect).1.2) then _ else _) = _
          have hr1 : rowOf hN (diagMain hN rect).1.1 = rect.1.1.1 := by
            unfold diagMain; rw [h1, rowOf_ofGrid]
          have hr2 : rowOf hN (diagMain hN rect).1.2 = rect.1.1.2 := by
            unfold diagMain; rw [h2, rowOf_ofGrid]
          have hc1 : colOf hN (diagMain hN rect).1.1 = rect.2.1.1 := by
            unfold diagMain; rw [h1, colOf_ofGrid]
          have hc2 : colOf hN (diagMain hN rect).1.2 = rect.2.1.2 := by
            unfold diagMain; rw [h2, colOf_ofGrid]
          have hiff : (rowOf hN (diagMain hN rect).1.1 < rowOf hN (diagMain hN rect).1.2 ↔
              colOf hN (diagMain hN rect).1.1 < colOf hN (diagMain hN rect).1.2) := by
            rw [hr1, hr2, hc1, hc2]; exact ⟨fun _ => rect.2.2, fun _ => rect.1.2⟩
          simp only [hiff, ↓reduceIte]
          have hp : (mkCliqueEdge (rowOf hN (diagMain hN rect).1.1) (rowOf hN (diagMain hN rect).1.2)
              (by rw [hr1, hr2]; exact ne_of_lt rect.1.2),
            mkCliqueEdge (colOf hN (diagMain hN rect).1.1) (colOf hN (diagMain hN rect).1.2)
              (by rw [hc1, hc2]; exact ne_of_lt rect.2.2)) = rect := by
            apply Prod.ext
            · simp_rw [hr1, hr2]; exact mkCliqueEdge_self rect.1
            · simp_rw [hc1, hc2]; exact mkCliqueEdge_self rect.2
          rw [hp]
        · have hr1 : rowOf hN (diagMain hN rect).1.1 = rect.1.1.2 := by
            unfold diagMain; rw [h1, rowOf_ofGrid]
          have hr2 : rowOf hN (diagMain hN rect).1.2 = rect.1.1.1 := by
            unfold diagMain; rw [h2, rowOf_ofGrid]
          have hc1 : colOf hN (diagMain hN rect).1.1 = rect.2.1.2 := by
            unfold diagMain; rw [h1, colOf_ofGrid]
          have hc2 : colOf hN (diagMain hN rect).1.2 = rect.2.1.1 := by
            unfold diagMain; rw [h2, colOf_ofGrid]
          have hnr : ¬ (rect.1.1.2 < rect.1.1.1) := not_lt.mpr (le_of_lt rect.1.2)
          have hnc : ¬ (rect.2.1.2 < rect.2.1.1) := not_lt.mpr (le_of_lt rect.2.2)
          have hiff : (rowOf hN (diagMain hN rect).1.1 < rowOf hN (diagMain hN rect).1.2 ↔
              colOf hN (diagMain hN rect).1.1 < colOf hN (diagMain hN rect).1.2) := by
            rw [hr1, hr2, hc1, hc2]
            exact ⟨fun h => False.elim (hnr h), fun h => False.elim (hnc h)⟩
          simp only [hiff, ↓reduceIte]
          have hp : (mkCliqueEdge (rowOf hN (diagMain hN rect).1.1) (rowOf hN (diagMain hN rect).1.2)
              (by rw [hr1, hr2]; exact (ne_of_lt rect.1.2).symm),
            mkCliqueEdge (colOf hN (diagMain hN rect).1.1) (colOf hN (diagMain hN rect).1.2)
              (by rw [hc1, hc2]; exact (ne_of_lt rect.2.2).symm)) = rect := by
            apply Prod.ext
            · simp_rw [hr1, hr2]; rw [mkCliqueEdge_symm]; exact mkCliqueEdge_self rect.1
            · simp_rw [hc1, hc2]; rw [mkCliqueEdge_symm]; exact mkCliqueEdge_self rect.2
          rw [hp]
      have hAnti : ∀ rect : CliqueEdge g × CliqueEdge g,
          decoupledToEdge hN (L_al, ⟨Q, hQ⟩) (diagAnti hN rect) = (Q (rect, false)).2 := by
        intro rect
        have hnal := not_isAlignedEdge_diagAnti hN rect
        unfold decoupledToEdge
        simp only [hnal, ↓reduceDIte]
        rcases mkCliqueEdge_endpoints
          (fun hEq => ne_of_lt rect.1.2 (by simpa using congrArg (rowOf hN) hEq) :
            ofGrid hN rect.1.1.1 rect.2.1.2 ≠ ofGrid hN rect.1.1.2 rect.2.1.1) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hr1 : rowOf hN (diagAnti hN rect).1.1 = rect.1.1.1 := by
            unfold diagAnti; rw [h1, rowOf_ofGrid]
          have hr2 : rowOf hN (diagAnti hN rect).1.2 = rect.1.1.2 := by
            unfold diagAnti; rw [h2, rowOf_ofGrid]
          have hc1 : colOf hN (diagAnti hN rect).1.1 = rect.2.1.2 := by
            unfold diagAnti; rw [h1, colOf_ofGrid]
          have hc2 : colOf hN (diagAnti hN rect).1.2 = rect.2.1.1 := by
            unfold diagAnti; rw [h2, colOf_ofGrid]
          have hnc : ¬ (rect.2.1.2 < rect.2.1.1) := not_lt.mpr (le_of_lt rect.2.2)
          have hiff : ¬ (rowOf hN (diagAnti hN rect).1.1 < rowOf hN (diagAnti hN rect).1.2 ↔
              colOf hN (diagAnti hN rect).1.1 < colOf hN (diagAnti hN rect).1.2) := by
            rw [hr1, hr2, hc1, hc2]; exact fun h => hnc (h.mp rect.1.2)
          simp only [hiff, ↓reduceIte]
          have hp : (mkCliqueEdge (rowOf hN (diagAnti hN rect).1.1) (rowOf hN (diagAnti hN rect).1.2)
              (by rw [hr1, hr2]; exact ne_of_lt rect.1.2),
            mkCliqueEdge (colOf hN (diagAnti hN rect).1.1) (colOf hN (diagAnti hN rect).1.2)
              (by rw [hc1, hc2]; exact (ne_of_lt rect.2.2).symm)) = rect := by
            apply Prod.ext
            · simp_rw [hr1, hr2]; exact mkCliqueEdge_self rect.1
            · simp_rw [hc1, hc2]; rw [mkCliqueEdge_symm]; exact mkCliqueEdge_self rect.2
          rw [hp]
        · have hr1 : rowOf hN (diagAnti hN rect).1.1 = rect.1.1.2 := by
            unfold diagAnti; rw [h1, rowOf_ofGrid]
          have hr2 : rowOf hN (diagAnti hN rect).1.2 = rect.1.1.1 := by
            unfold diagAnti; rw [h2, rowOf_ofGrid]
          have hc1 : colOf hN (diagAnti hN rect).1.1 = rect.2.1.1 := by
            unfold diagAnti; rw [h1, colOf_ofGrid]
          have hc2 : colOf hN (diagAnti hN rect).1.2 = rect.2.1.2 := by
            unfold diagAnti; rw [h2, colOf_ofGrid]
          have hnr : ¬ (rect.1.1.2 < rect.1.1.1) := not_lt.mpr (le_of_lt rect.1.2)
          have hiff : ¬ (rowOf hN (diagAnti hN rect).1.1 < rowOf hN (diagAnti hN rect).1.2 ↔
              colOf hN (diagAnti hN rect).1.1 < colOf hN (diagAnti hN rect).1.2) := by
            rw [hr1, hr2, hc1, hc2]; exact fun h => hnr (h.mpr rect.2.2)
          simp only [hiff, ↓reduceIte]
          have hp : (mkCliqueEdge (rowOf hN (diagAnti hN rect).1.1) (rowOf hN (diagAnti hN rect).1.2)
              (by rw [hr1, hr2]; exact (ne_of_lt rect.1.2).symm),
            mkCliqueEdge (colOf hN (diagAnti hN rect).1.1) (colOf hN (diagAnti hN rect).1.2)
              (by rw [hc1, hc2]; exact ne_of_lt rect.2.2)) = rect := by
            apply Prod.ext
            · simp_rw [hr1, hr2]; rw [mkCliqueEdge_symm]; exact mkCliqueEdge_self rect.1
            · simp_rw [hc1, hc2]; exact mkCliqueEdge_self rect.2
          rw [hp]
      funext ⟨rect, isBot⟩
      unfold edgeToDecoupled
      dsimp only
      cases isBot
      · simp only [↓reduceIte, hMain rect, hAnti rect]
      · have hQr := (Finset.mem_filter.mp hQ).2 rect
        simp only [reduceCtorEq, ↓reduceIte, hAnti rect, hMain rect, hQr.1, hQr.2]

private lemma decoupledIncident_edgeToDecoupled {N g w : ℕ} (hN : N = g ^ 2)
    (L : EdgeLabeling N w) (o : Fin N) :
    decoupledIncident hN (edgeToDecoupled hN L).1 (edgeToDecoupled hN L).2.1 o =
      EdgeLabeling.incident L o := by
  funext ⟨j, hne⟩
  unfold decoupledIncident EdgeLabeling.incident edgeToDecoupled
  dsimp only
  by_cases hal : IsAlignedPair hN o j
  · simp only [hal, ↓reduceDIte]
  · simp only [hal, ↓reduceDIte]
    have hr_ne : rowOf hN o ≠ rowOf hN j := fun hr => hal (Or.inl hr)
    have hc_ne : colOf hN o ≠ colOf hN j := fun hc => hal (Or.inr hc)
    have hcl := crossing_edge_classify hN hne.symm hal
    dsimp only at hcl
    rcases lt_or_gt_of_ne hr_ne with hro | hrj <;> rcases lt_or_gt_of_ne hc_ne with hco | hcj
    · have hn : ¬ (rowOf hN j < rowOf hN o) := not_lt.mpr (le_of_lt hro)
      have hiff : (rowOf hN o < rowOf hN j ↔ colOf hN o < colOf hN j) :=
        ⟨fun _ => hco, fun _ => hro⟩
      simp only [hiff, ↓reduceIte] at hcl
      simp only [decide_eq_false hn, ↓reduceIte, hco, hcl]
    · have hn : ¬ (rowOf hN j < rowOf hN o) := not_lt.mpr (le_of_lt hro)
      have hnc : ¬ (colOf hN o < colOf hN j) := not_lt.mpr (le_of_lt hcj)
      have hiff : ¬ (rowOf hN o < rowOf hN j ↔ colOf hN o < colOf hN j) :=
        fun h => hnc (h.mp hro)
      simp only [hiff, ↓reduceIte] at hcl
      simp only [decide_eq_false hn, ↓reduceIte, hnc, hcl]
    · have hnr : ¬ (rowOf hN o < rowOf hN j) := not_lt.mpr (le_of_lt hrj)
      have hiff : ¬ (rowOf hN o < rowOf hN j ↔ colOf hN o < colOf hN j) :=
        fun h => hnr (h.mpr hco)
      simp only [hiff, ↓reduceIte] at hcl
      simp only [decide_eq_true hrj, reduceCtorEq, ↓reduceIte, hco, hcl]
    · have hnr : ¬ (rowOf hN o < rowOf hN j) := not_lt.mpr (le_of_lt hrj)
      have hnc : ¬ (colOf hN o < colOf hN j) := not_lt.mpr (le_of_lt hcj)
      have hiff : (rowOf hN o < rowOf hN j ↔ colOf hN o < colOf hN j) :=
        ⟨fun h => False.elim (hnr h), fun h => False.elim (hnc h)⟩
      simp only [hiff, ↓reduceIte] at hcl
      simp only [decide_eq_true hrj, reduceCtorEq, ↓reduceIte, hnc, hcl]

/-- If `crossingWire w = A + C`, then `K.value = ∑ χ : RectChoice g, rectBranchValue hN A C K χ`. -/
lemma value_eq_sum_rectBranchValue {N g w : ℕ} (hN : N = g ^ 2)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (hsplit : ∀ x y u v, crossingWire w x y u v = A x y u v + C x y u v)
    (K : PartyClique N w) :
    K.value = ∑ χ : RectChoice g, rectBranchValue hN A C K χ := by
  have hsum_χ :
      (∑ χ : RectChoice g, rectBranchValue hN A C K χ) =
        ∑ L_al : AlignedLabeling hN w,
          ∑ Q : HalfRectLabeling g w,
            (∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)) *
              (∏ rect : CliqueEdge g × CliqueEdge g,
                crossingWire w (Q (rect, false)).1 (Q (rect, false)).2
                  (Q (rect, true)).1 (Q (rect, true)).2) := by
    unfold rectBranchValue
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L_al _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hbool := (Fintype.prod_sum (fun (rect : CliqueEdge g × CliqueEdge g) (b : Bool) =>
      if b = false then
        A (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2
      else
        C (Q (rect, false)).1 (Q (rect, false)).2 (Q (rect, true)).1 (Q (rect, true)).2)).symm
    rw [hbool]
    refine Finset.prod_congr rfl fun rect _ => ?_
    rw [Fintype.sum_bool]
    simp only [reduceCtorEq, ↓reduceIte]
    rw [add_comm, ← hsplit]
  rw [hsum_χ]
  have hprod_cw : ∀ Q : HalfRectLabeling g w,
      (∏ rect : CliqueEdge g × CliqueEdge g,
        crossingWire w (Q (rect, false)).1 (Q (rect, false)).2
          (Q (rect, true)).1 (Q (rect, true)).2) =
      if (∀ rect : CliqueEdge g × CliqueEdge g,
          (Q (rect, false)).1 = (Q (rect, true)).2 ∧
            (Q (rect, false)).2 = (Q (rect, true)).1) then 1 else 0 := by
    intro Q
    split_ifs with hall
    · refine Finset.prod_eq_one fun rect _ => ?_
      unfold crossingWire
      split_ifs with hr
      · rfl
      · exact False.elim (hr (hall rect))
    · push Not at hall
      rcases hall with ⟨rect₀, hnot⟩
      refine Finset.prod_eq_zero (Finset.mem_univ rect₀) ?_
      unfold crossingWire
      split_ifs with hr
      · exact False.elim (hnot hr.1 hr.2)
      · rfl
  have hcollapse : ∀ L_al : AlignedLabeling hN w,
      (∑ Q : HalfRectLabeling g w,
        (∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o)) *
          (∏ rect : CliqueEdge g × CliqueEdge g,
            crossingWire w (Q (rect, false)).1 (Q (rect, false)).2
              (Q (rect, true)).1 (Q (rect, true)).2)) =
      ∑ Q : ConsistentCorners g w,
        ∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q.1 o) := by
    intro L_al
    simp_rw [hprod_cw, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    exact (Finset.sum_coe_sort (consistentCornersFinset g w)
      (fun Q => ∏ o : Fin N, K.siteFn o (decoupledIncident hN L_al Q o))).symm
  simp_rw [hcollapse, ← Fintype.sum_prod_type']
  unfold PartyClique.value
  rw [← Equiv.sum_comp (edgeDecoupledEquiv hN)]
  refine Finset.sum_congr rfl fun L _ => ?_
  refine Finset.prod_congr rfl fun o _ => ?_
  change K.siteFn o (EdgeLabeling.incident L o) =
    K.siteFn o (decoupledIncident hN (edgeToDecoupled hN L).1 (edgeToDecoupled hN L).2.1 o)
  rw [decoupledIncident_edgeToDecoupled]

/-! ## Grid-Transpose Symmetry (`C`-Heavy Choice Reduction) -/

/-- Swap `tr` and `bl` in a `4`-corner function (`(x, y, u, v) ↦ (x, u, y, v)`), turning column cuts
into row cuts and vice versa. -/
def swapMiddleCorners {w : ℕ}
    (T : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2) :
    (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2 :=
  fun x y u v => T x u y v

lemma hasRowCut_swapMiddleCorners {w L : ℕ}
    {C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2}
    (hC : HasColCut L C) : HasRowCut L (swapMiddleCorners C) := by
  rcases hC with ⟨FC₁, FC₂, hFC⟩
  exact ⟨FC₁, FC₂, fun x y u v => hFC x u y v⟩

/-- Transpose-complement `χ' (e_c, e_r) = !(χ (e_r, e_c))` on `RectChoice g`. -/
def transposeChoice {g : ℕ} (χ : RectChoice g) : RectChoice g :=
  fun rect => !(χ (rect.2, rect.1))

/-- Either `χ` or `transposeChoice χ` assigns `false` to at least half of all grid rectangles. -/
lemma false_count_or_transposeChoice (g : ℕ) (χ : RectChoice g) :
    Fintype.card (CliqueEdge g × CliqueEdge g) ≤
        2 * ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
          (fun rect => χ rect = false)).card ∨
      Fintype.card (CliqueEdge g × CliqueEdge g) ≤
        2 * ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
          (fun rect => transposeChoice χ rect = false)).card := by
  let F₀ := (Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
    (fun rect => χ rect = false)
  let F₁ := (Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
    (fun rect => χ rect = true)
  have hsum : F₀.card + F₁.card = Fintype.card (CliqueEdge g × CliqueEdge g) := by
    rw [← Finset.card_union_of_disjoint]
    · have hu : F₀ ∪ F₁ = Finset.univ := by
        ext rect
        simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases χ rect <;> simp
      rw [hu, Finset.card_univ]
    · rw [Finset.disjoint_filter]
      intro _ _ h0 h1; rw [h0] at h1; exact Bool.noConfusion h1
  have htrans_card :
      ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
        (fun rect => transposeChoice χ rect = false)).card = F₁.card := by
    let swapE : CliqueEdge g × CliqueEdge g ≃ CliqueEdge g × CliqueEdge g :=
      Equiv.prodComm (CliqueEdge g) (CliqueEdge g)
    have hEq :
        ((Finset.univ : Finset (CliqueEdge g × CliqueEdge g)).filter
          (fun rect => transposeChoice χ rect = false)) =
        F₁.map swapE.toEmbedding := by
      ext ⟨e₁, e₂⟩
      simp [F₁, transposeChoice, swapE]
    rw [hEq, Finset.card_map]
  change Fintype.card (CliqueEdge g × CliqueEdge g) ≤ 2 * F₀.card ∨ _
  rw [htrans_card]
  omega

private lemma isAlignedEdge_gridSwapPerm {N g : ℕ} (hN : N = g ^ 2)
    (e : CliqueEdge N) (he : IsAlignedEdge hN e) :
    IsAlignedEdge hN (permCliqueEdge (gridSwapPerm hN) e) := by
  change IsAlignedEdge hN
    (mkCliqueEdge (gridSwapPerm hN e.1.1) (gridSwapPerm hN e.1.2)
      ((gridSwapPerm hN).injective.ne (ne_of_lt e.2)))
  rw [isAlignedEdge_mk]
  unfold IsAlignedPair
  rw [rowOf_gridSwapPerm, rowOf_gridSwapPerm, colOf_gridSwapPerm, colOf_gridSwapPerm]
  exact he.symm

private def transposeAlignedEquiv {N g w : ℕ} (hN : N = g ^ 2) :
    AlignedLabeling hN w ≃ AlignedLabeling hN w where
  toFun L_al e := L_al ⟨permCliqueEdge (gridSwapPerm hN) e.1, isAlignedEdge_gridSwapPerm hN e.1 e.2⟩
  invFun L_al e := L_al ⟨permCliqueEdge (gridSwapPerm hN) e.1, isAlignedEdge_gridSwapPerm hN e.1 e.2⟩
  left_inv L_al := by
    funext ⟨e, he⟩
    dsimp only
    congr 1
    apply Subtype.ext
    exact (permCliqueEdge (gridSwapPerm hN)).left_inv e
  right_inv L_al := by
    funext ⟨e, he⟩
    dsimp only
    congr 1
    apply Subtype.ext
    exact (permCliqueEdge (gridSwapPerm hN)).left_inv e

private def transposeHalfRectEquiv (g w : ℕ) :
    HalfRectLabeling g w ≃ HalfRectLabeling g w where
  toFun Q hr :=
    if hr.2 = false then
      ((Q ((hr.1.2, hr.1.1), false)).1, (Q ((hr.1.2, hr.1.1), true)).1)
    else
      ((Q ((hr.1.2, hr.1.1), false)).2, (Q ((hr.1.2, hr.1.1), true)).2)
  invFun Q hr :=
    if hr.2 = false then
      ((Q ((hr.1.2, hr.1.1), false)).1, (Q ((hr.1.2, hr.1.1), true)).1)
    else
      ((Q ((hr.1.2, hr.1.1), false)).2, (Q ((hr.1.2, hr.1.1), true)).2)
  left_inv Q := by
    funext ⟨⟨e₁, e₂⟩, b⟩
    cases b <;> simp
  right_inv Q := by
    funext ⟨⟨e₁, e₂⟩, b⟩
    cases b <;> simp

/-- Exact grid-transpose duality on `rectBranchValue`: conjugating `K` by `gridSwapPerm hN` swaps
`A` and `C` via `swapMiddleCorners` and transforms `χ` into `transposeChoice χ`. -/
lemma rectBranchValue_transpose {N g w : ℕ} (hN : N = g ^ 2)
    (A C : (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → (Fin w → ZMod 2) → ZMod 2)
    (K : PartyClique N w) (χ : RectChoice g) :
    rectBranchValue hN A C K χ =
      rectBranchValue hN (swapMiddleCorners C) (swapMiddleCorners A)
        (permPartyClique (gridSwapPerm hN) K) (transposeChoice χ) := by
  unfold rectBranchValue
  conv_rhs => rw [← Equiv.sum_comp (transposeAlignedEquiv hN)]
  refine Finset.sum_congr rfl fun L_al _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (transposeHalfRectEquiv g w)]
  refine Finset.sum_congr rfl fun Q _ => ?_
  congr 1
  · conv_lhs => rw [← Equiv.prod_comp (gridSwapPerm hN).symm]
    refine Finset.prod_congr rfl fun o _ => ?_
    unfold permPartyClique
    dsimp only
    congr 1
    funext ⟨j, hne⟩
    let o' := (gridSwapPerm hN).symm o
    have ho : o = gridSwapPerm hN o' := ((gridSwapPerm hN).apply_symm_apply o).symm
    have hr_o : rowOf hN o = colOf hN o' := by rw [ho, rowOf_gridSwapPerm]
    have hc_o : colOf hN o = rowOf hN o' := by rw [ho, colOf_gridSwapPerm]
    have hal_iff :
        IsAlignedPair hN o (gridSwapPerm hN j) ↔ IsAlignedPair hN o' j := by
      unfold IsAlignedPair
      rw [hr_o, hc_o, rowOf_gridSwapPerm, colOf_gridSwapPerm]
      exact Or.comm
    change decoupledIncident hN L_al Q o' ⟨j, hne⟩ =
      decoupledIncident hN (transposeAlignedEquiv hN L_al) (transposeHalfRectEquiv g w Q) o
        ⟨gridSwapPerm hN j, _⟩
    unfold decoupledIncident
    by_cases hal : IsAlignedPair hN o' j
    · have hal' : IsAlignedPair hN o (gridSwapPerm hN j) := hal_iff.mpr hal
      rw [dite_eq_left_of_eq_true (eq_true hal), dite_eq_left_of_eq_true (eq_true hal')]
      unfold transposeAlignedEquiv
      dsimp only
      congr 1
      apply Subtype.ext
      dsimp only
      rw [permCliqueEdge_mk, mkCliqueEdge_eq_iff]
      refine Or.inl ⟨?_, (gridSwapPerm_involutive hN j).symm⟩
      rfl
    · have hal' : ¬ IsAlignedPair hN o (gridSwapPerm hN j) := fun h => hal (hal_iff.mp h)
      rw [dite_eq_right_of_eq_false (eq_false hal), dite_eq_right_of_eq_false (eq_false hal')]
      dsimp only
      have hr_ne : rowOf hN o' ≠ rowOf hN j := fun hr => hal (Or.inl hr)
      have hc_ne : colOf hN o' ≠ colOf hN j := fun hc => hal (Or.inr hc)
      have hrect :
          (mkCliqueEdge (rowOf hN o) (rowOf hN (gridSwapPerm hN j))
              (fun hr => hal' (Or.inl hr)),
           mkCliqueEdge (colOf hN o) (colOf hN (gridSwapPerm hN j))
              (fun hc => hal' (Or.inr hc))) =
          (mkCliqueEdge (colOf hN o') (colOf hN j) hc_ne,
           mkCliqueEdge (rowOf hN o') (rowOf hN j) hr_ne) := by
        apply Prod.ext <;>
          (rw [mkCliqueEdge_eq_iff]; exact Or.inl ⟨by simp [hr_o, hc_o], by simp⟩)
      rw [hrect]
      simp_rw [rowOf_gridSwapPerm, colOf_gridSwapPerm, hr_o, hc_o]
      unfold transposeHalfRectEquiv
      rcases lt_or_gt_of_ne hr_ne with hro | hrj <;> rcases lt_or_gt_of_ne hc_ne with hco | hcj
      · have hnr : ¬ (rowOf hN j < rowOf hN o') := not_lt.mpr (le_of_lt hro)
        have hnc : ¬ (colOf hN j < colOf hN o') := not_lt.mpr (le_of_lt hco)
        simp [hro, hco, hnr, hnc]
      · have hnr : ¬ (rowOf hN j < rowOf hN o') := not_lt.mpr (le_of_lt hro)
        have hnc : ¬ (colOf hN o' < colOf hN j) := not_lt.mpr (le_of_lt hcj)
        simp [hro, hcj, hnr, hnc]
      · have hnr : ¬ (rowOf hN o' < rowOf hN j) := not_lt.mpr (le_of_lt hrj)
        have hnc : ¬ (colOf hN j < colOf hN o') := not_lt.mpr (le_of_lt hco)
        simp [hrj, hco, hnr, hnc]
      · have hnr : ¬ (rowOf hN o' < rowOf hN j) := not_lt.mpr (le_of_lt hrj)
        have hnc : ¬ (colOf hN o' < colOf hN j) := not_lt.mpr (le_of_lt hcj)
        simp [hrj, hcj, hnr, hnc]
  · conv_rhs => rw [← Equiv.prod_comp (Equiv.prodComm (CliqueEdge g) (CliqueEdge g))]
    refine Finset.prod_congr rfl fun ⟨e_r, e_c⟩ _ => ?_
    cases hχ : χ (e_r, e_c) <;>
      simp [transposeChoice, transposeHalfRectEquiv, swapMiddleCorners, hχ]

end TruthMines.Results.FrobeniusJordanCrossingWires

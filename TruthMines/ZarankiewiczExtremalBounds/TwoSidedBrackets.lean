import Mathlib.Algebra.BigOperators.Fin
import TruthMines.ZarankiewiczExtremalBounds.LowerBandUpperRecords
import TruthMines.ZarankiewiczExtremalBounds.UpperBandUpperRecords

set_option autoImplicit false

/-!
# Pure-Kernel Lower-Bound Witnesses and Certified Two-Sided Zarankiewicz Brackets

Provides a pure-Boolean structural verifier for explicit rectangle-free binary matrices
(avoiding `Finset` product enumeration and `native_decide`) and certifies explicit witnesses
of weights `195, 204, 213, 221, 228, 238` for `n = 33, 34, 35, 36, 37, 38`, pairing them with
our new upper bounds to establish all six sharpened two-sided brackets:
`195 ≤ z(33; 2) ≤ 199`, `204 ≤ z(34; 2) ≤ 208`, `213 ≤ z(35; 2) ≤ 216`,
`221 ≤ z(36; 2) ≤ 225`, `228 ≤ z(37; 2) ≤ 235`, and `238 ≤ z(38; 2) ≤ 246`.
-/

namespace TruthMines.ZarankiewiczExtremalBounds

open Finset

def listGetBool : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, k + 1 => listGetBool bs k

def listGetBoolRow : List (List Bool) → ℕ → List Bool
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => listGetBoolRow rs k

/-- Constructs an `n × n` binary matrix from a `List (List Bool)` grid. -/
def matrixOfBoolGrid (n : ℕ) (grid : List (List Bool)) : BinaryMatrix n :=
  fun r c => listGetBool (listGetBoolRow grid r.1) c.1

def noSharedTrueFrom : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | true :: _, true :: _ => false
  | _ :: as, _ :: bs => noSharedTrueFrom as bs

def atMostOneSharedTrue : List Bool → List Bool → Bool
  | [], _ => true
  | _, [] => true
  | true :: as, true :: bs => noSharedTrueFrom as bs
  | _ :: as, _ :: bs => atMostOneSharedTrue as bs

def gridRectangleFree : List (List Bool) → Bool
  | [] => true
  | r :: rs => rs.all (atMostOneSharedTrue r) && gridRectangleFree rs

def rowTrueCount : List Bool → ℕ
  | [] => 0
  | true :: bs => 1 + rowTrueCount bs
  | false :: bs => rowTrueCount bs

def gridTrueCount : List (List Bool) → ℕ
  | [] => 0
  | r :: rs => rowTrueCount r + gridTrueCount rs

def checkLowerWitnessGrid (n target : ℕ) (grid : List (List Bool)) : Bool :=
  decide (grid.length = n) &&
  grid.all (fun r => decide (r.length = n)) &&
  gridRectangleFree grid &&
  decide (target ≤ gridTrueCount grid)

theorem noSharedTrueFrom_sound :
    ∀ (as bs : List Bool), noSharedTrueFrom as bs = true →
      ∀ (k : ℕ), ¬(listGetBool as k = true ∧ listGetBool bs k = true)
  | [], _, _, k => by simp [listGetBool]
  | _ :: _, [], _, k => by simp [listGetBool]
  | a :: as, b :: bs, h, 0 => by
      cases a <;> cases b <;> simp [noSharedTrueFrom, listGetBool] at h ⊢
  | a :: as, b :: bs, h, k + 1 => by
      cases a <;> cases b <;> simp [noSharedTrueFrom] at h
      all_goals exact noSharedTrueFrom_sound as bs h k

theorem atMostOneSharedTrue_sound :
    ∀ (as bs : List Bool), atMostOneSharedTrue as bs = true →
      ∀ {cA cB : ℕ}, cA < cB →
        ¬(listGetBool as cA = true ∧ listGetBool as cB = true ∧
          listGetBool bs cA = true ∧ listGetBool bs cB = true)
  | [], _, _, cA, _, _ => by simp [listGetBool]
  | _ :: _, [], _, cA, _, _ => by simp [listGetBool]
  | a :: as, b :: bs, h, 0, cB + 1, _ => by
      rintro ⟨ha0, hA, hb0, hB⟩
      simp only [listGetBool] at ha0 hb0 hA hB
      subst ha0; subst hb0
      simp only [atMostOneSharedTrue] at h
      exact noSharedTrueFrom_sound as bs h cB ⟨hA, hB⟩
  | a :: as, b :: bs, h, cA + 1, cB + 1, hlt => by
      have hlt' : cA < cB := Nat.lt_of_succ_lt_succ hlt
      cases a <;> cases b <;> simp [atMostOneSharedTrue] at h
      · exact atMostOneSharedTrue_sound as bs h hlt'
      · exact atMostOneSharedTrue_sound as bs h hlt'
      · exact atMostOneSharedTrue_sound as bs h hlt'
      · rintro ⟨h1, _, h3, _⟩
        exact noSharedTrueFrom_sound as bs h cA ⟨h1, h3⟩

theorem listGetBoolRow_mem :
    ∀ (rs : List (List Bool)) {idx : ℕ}, idx < rs.length → listGetBoolRow rs idx ∈ rs
  | [], _, h => by simp at h
  | r :: _, 0, _ => by simp [listGetBoolRow]
  | _ :: rs, k + 1, h => List.mem_cons_of_mem _ (listGetBoolRow_mem rs (Nat.lt_of_succ_lt_succ h))

theorem listGetBoolRow_eq_nil_of_le :
    ∀ (rs : List (List Bool)) {idx : ℕ}, rs.length ≤ idx → listGetBoolRow rs idx = []
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: rs, _ + 1, h => listGetBoolRow_eq_nil_of_le rs (Nat.le_of_succ_le_succ h)

theorem gridRectangleFree_pair :
    ∀ (grid : List (List Bool)), gridRectangleFree grid = true →
      ∀ {rA rB : ℕ}, rA < rB →
        atMostOneSharedTrue (listGetBoolRow grid rA) (listGetBoolRow grid rB) = true
  | [], _, _, _, _ => by simp [listGetBoolRow, atMostOneSharedTrue]
  | r :: rs, h, 0, rB + 1, _ => by
      simp only [gridRectangleFree, Bool.and_eq_true] at h
      by_cases hlen : rB < rs.length
      · exact List.all_eq_true.mp h.1 _ (listGetBoolRow_mem rs hlen)
      · have hnil : listGetBoolRow rs rB = [] :=
          listGetBoolRow_eq_nil_of_le rs (Nat.not_lt.mp hlen)
        simp only [listGetBoolRow, hnil]
        cases r <;> rfl
  | _ :: rs, h, rA + 1, rB + 1, hlt => by
      simp only [gridRectangleFree, Bool.and_eq_true] at h
      exact gridRectangleFree_pair rs h.2 (Nat.lt_of_succ_lt_succ hlt)

theorem rectangleFree_matrixOfBoolGrid {n : ℕ} {grid : List (List Bool)}
    (hfree : gridRectangleFree grid = true) : RectangleFree (matrixOfBoolGrid n grid) := by
  intro rA rB hrne cA cB hcne
  have hrow_ord : ∀ {x y : Fin n}, x.1 < y.1 →
      ∀ {u v : Fin n}, u ≠ v →
        ¬(matrixOfBoolGrid n grid x u = true ∧ matrixOfBoolGrid n grid x v = true ∧
          matrixOfBoolGrid n grid y u = true ∧ matrixOfBoolGrid n grid y v = true) := by
    intro x y hxy u v huv ⟨hxu, hxv, hyu, hyv⟩
    have hpair := gridRectangleFree_pair grid hfree hxy
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with huv_lt | hvu_lt
    · exact atMostOneSharedTrue_sound _ _ hpair huv_lt ⟨hxu, hxv, hyu, hyv⟩
    · exact atMostOneSharedTrue_sound _ _ hpair hvu_lt ⟨hxv, hxu, hyv, hyu⟩
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
  · exact hrow_ord hlt hcne
  · rintro ⟨hAA, hAB, hBA, hBB⟩
    exact hrow_ord hgt hcne ⟨hBA, hBB, hAA, hAB⟩

theorem filter_fin_eq_rowTrueCount :
    ∀ (row : List Bool) (m : ℕ), row.length = m →
      (univ.filter (fun c : Fin m => listGetBool row c.1 = true)).card = rowTrueCount row
  | [], 0, _ => by simp [rowTrueCount]
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | b :: bs, m + 1, h => by
      have hm : bs.length = m := Nat.succ.inj (by simpa using h)
      rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ]
      have ih := filter_fin_eq_rowTrueCount bs m hm
      rw [card_eq_sum_ones, sum_filter] at ih
      have hzero : (if listGetBool (b :: bs) (0 : Fin (m + 1)).1 = true then 1 else 0) =
          (if b = true then 1 else 0) := rfl
      have hsucc : (∑ i : Fin m, if listGetBool (b :: bs) i.succ.1 = true then 1 else 0) =
          (∑ i : Fin m, if listGetBool bs i.1 = true then 1 else 0) := rfl
      rw [hzero, hsucc, ih]
      cases b <;> simp [rowTrueCount]

theorem sum_rowDeg_grid_eq_gridTrueCount (n : ℕ) :
    ∀ (grid : List (List Bool)) (m : ℕ), grid.length = m →
      (∀ row ∈ grid, row.length = n) →
      (∑ r : Fin m, (univ.filter (fun c : Fin n =>
        listGetBool (listGetBoolRow grid r.1) c.1 = true)).card) = gridTrueCount grid
  | [], 0, _, _ => by simp [gridTrueCount]
  | [], _ + 1, h, _ => by simp at h
  | _ :: _, 0, h, _ => by simp at h
  | row :: rs, m + 1, h, hlen => by
      have hm : rs.length = m := Nat.succ.inj (by simpa using h)
      rw [Fin.sum_univ_succ]
      have hhead := filter_fin_eq_rowTrueCount row n (hlen row (by simp))
      have htail := sum_rowDeg_grid_eq_gridTrueCount n rs m hm
        (fun r hr => hlen r (List.mem_cons_of_mem _ hr))
      have hzero : listGetBoolRow (row :: rs) (0 : Fin (m + 1)).1 = row := rfl
      have hsucc : (∑ i : Fin m, (univ.filter (fun c : Fin n =>
          listGetBool (listGetBoolRow (row :: rs) i.succ.1) c.1 = true)).card) =
          (∑ i : Fin m, (univ.filter (fun c : Fin n =>
          listGetBool (listGetBoolRow rs i.1) c.1 = true)).card) := rfl
      rw [hzero, hhead, hsucc, htail]
      rfl

theorem zarankiewicz_lower_of_grid {n target : ℕ} (grid : List (List Bool))
    (hvalid : checkLowerWitnessGrid n target grid = true) :
    ZarankiewiczRectangleFreeLower n target := by
  unfold checkLowerWitnessGrid at hvalid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hvalid
  rcases hvalid with ⟨⟨⟨hlen, hrows⟩, hfree⟩, htarget⟩
  refine ⟨matrixOfBoolGrid n grid, rectangleFree_matrixOfBoolGrid hfree, ?_⟩
  rw [← sum_rowDeg_eq_totalOnes]
  have hcount := sum_rowDeg_grid_eq_gridTrueCount n grid n hlen hrows
  unfold rowDeg rowSupport matrixOfBoolGrid
  omega

/-- Explicit `33 × 33` rectangle-free binary witness grid of weight `195`. -/
def lowerWitnessGridThirtyThree : List (List Bool) := [
  [false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false],
  [false, true, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false],
  [false, false, false, false, true, true, false, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false],
  [true, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, true, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false],
  [true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true],
  [false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, true, false, true, true, false, false, false],
  [false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false],
  [true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, true, true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, true, true, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  [false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, true]
]

theorem zarankiewicz_thirtyThree_lower_witness : ZarankiewiczRectangleFreeLower 33 195 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtyThree rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`195 ≤ z(33; 2) ≤ 199`)**:
combines the explicit weight-`195` rectangle-free witness with the new stratified
Roman–Farkas upper bound `199`. -/
theorem zarankiewicz_thirtyThree_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 33 195 ∧ ZarankiewiczRectangleFreeUpper 33 199 :=
  ⟨zarankiewicz_thirtyThree_lower_witness, zarankiewicz_thirtyThree_upper_record⟩

/-- Explicit `34 × 34` rectangle-free binary witness grid of weight `204`. -/
def lowerWitnessGridThirtyFour : List (List Bool) := [
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false],
  [true, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, false],
  [false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true],
  [false, false, true, false, true, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  [true, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false],
  [true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true],
  [false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false],
  [false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false],
  [false, true, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false],
  [true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, true, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, true, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, true, false, false, false, true, false, false, false, false, false],
  [false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, true],
  [false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true, false, false],
  [false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true],
  [true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false]
]

theorem zarankiewicz_thirtyFour_lower_witness : ZarankiewiczRectangleFreeLower 34 204 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtyFour rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`204 ≤ z(34; 2) ≤ 208`)**:
combines the explicit weight-`204` rectangle-free witness with the new stratified
Roman–Farkas upper bound `208`. -/
theorem zarankiewicz_thirtyFour_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 34 204 ∧ ZarankiewiczRectangleFreeUpper 34 208 :=
  ⟨zarankiewicz_thirtyFour_lower_witness, zarankiewicz_thirtyFour_upper_record⟩

/-- Explicit `35 × 35` rectangle-free binary witness grid of weight `213`. -/
def lowerWitnessGridThirtyFive : List (List Bool) := [
  [false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false],
  [true, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false],
  [false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false],
  [false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true],
  [true, true, false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false],
  [false, true, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false],
  [true, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, true, false],
  [false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true],
  [false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false],
  [false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, true, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false]
]

theorem zarankiewicz_thirtyFive_lower_witness : ZarankiewiczRectangleFreeLower 35 213 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtyFive rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`213 ≤ z(35; 2) ≤ 216`)**:
combines the explicit weight-`213` rectangle-free witness with the new stratified
Roman–Farkas upper bound `216`. -/
theorem zarankiewicz_thirtyFive_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 35 213 ∧ ZarankiewiczRectangleFreeUpper 35 216 :=
  ⟨zarankiewicz_thirtyFive_lower_witness, zarankiewicz_thirtyFive_upper_record⟩

/-- Explicit `36 × 36` rectangle-free binary witness grid of weight `221`. -/
def lowerWitnessGridThirtySix : List (List Bool) := [
  [false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false],
  [false, true, false, true, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true],
  [false, true, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true],
  [false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, true, false, false, false],
  [true, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, true, false, false, true, true, false],
  [false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, true, true, false, true, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, true, false, false, true, false],
  [false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true],
  [false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false],
  [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false],
  [true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false],
  [true, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true],
  [false, false, false, false, true, false, false, true, false, false, false, false, false, true, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, true, false],
  [false, false, false, false, false, false, false, true, true, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, true, false, false]
]

theorem zarankiewicz_thirtySix_lower_witness : ZarankiewiczRectangleFreeLower 36 221 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtySix rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`221 ≤ z(36; 2) ≤ 225`)**:
combines the explicit weight-`221` rectangle-free witness with the new stratified
Roman–Farkas upper bound `225`. -/
theorem zarankiewicz_thirtySix_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 36 221 ∧ ZarankiewiczRectangleFreeUpper 36 225 :=
  ⟨zarankiewicz_thirtySix_lower_witness, zarankiewicz_thirtySix_upper_record⟩

/-- Explicit `37 × 37` rectangle-free binary witness grid of weight `228`. -/
def lowerWitnessGridThirtySeven : List (List Bool) := [
  [true, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, true],
  [false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false],
  [false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false],
  [false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false],
  [false, true, true, false, false, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true, false, true, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true],
  [false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, true, false, true, false, false, true],
  [false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, true, false, false, true, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false],
  [false, true, false, false, false, false, false, false, true, false, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, true],
  [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, true, false, false, false, false, false],
  [false, false, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, true, false, true, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true],
  [false, true, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, true, true, false, false, false, true, true, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false],
  [false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, true, false, false, false, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, true, false, false, true, true, false, false, false, false, false, true, false, true, false, false],
  [false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false]
]

theorem zarankiewicz_thirtySeven_lower_witness : ZarankiewiczRectangleFreeLower 37 228 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtySeven rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`228 ≤ z(37; 2) ≤ 235`)**:
combines the explicit weight-`228` rectangle-free witness with the new stratified
Roman–Farkas upper bound `235`. -/
theorem zarankiewicz_thirtySeven_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 37 228 ∧ ZarankiewiczRectangleFreeUpper 37 235 :=
  ⟨zarankiewicz_thirtySeven_lower_witness, zarankiewicz_thirtySeven_upper_record⟩

/-- Explicit `38 × 38` rectangle-free binary witness grid of weight `238`. -/
def lowerWitnessGridThirtyEight : List (List Bool) := [
  [false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false, false],
  [false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false],
  [false, false, false, true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, true],
  [false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, true, false, true, false, false, false, false, true, false, true, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, false, true, false],
  [false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, true, false, true, false, false, false, false],
  [true, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, true, false],
  [false, false, false, false, true, false, false, true, true, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, true],
  [false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, true, true, false, false, false, false, false, false, false, true, false, false, false, false, true],
  [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, true, true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, false, false, false, false, false, true, false, false, false, false, false, true, true, false, false, false, false],
  [false, true, false, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, true, false, false, true, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, false, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, true, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, false, true, true, false, true],
  [false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, true, false, false, true, false, false, false, true, false, false, false],
  [false, false, false, false, true, false, true, false, false, false, true, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, true, false, false, false, false, false, true, false, true, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, true, true, false, false, false, false, true, false, false, false, false, false, true, false],
  [false, true, false, false, true, false, false, false, false, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, true, false, false, false],
  [false, false, false, false, false, true, false, false, true, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, true, false, false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, true, true],
  [true, false, true, false, false, false, false, true, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, true, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true],
  [false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, true, false, false, true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, true, false, false, false, false, true, false, false, true, false, false, false, true, false, false]
]

theorem zarankiewicz_thirtyEight_lower_witness : ZarankiewiczRectangleFreeLower 38 238 :=
  zarankiewicz_lower_of_grid lowerWitnessGridThirtyEight rfl

/-- **Certified Two-Sided Zarankiewicz Bracket (`238 ≤ z(38; 2) ≤ 246`)**:
combines the explicit weight-`238` rectangle-free witness with the new stratified
Roman–Farkas upper bound `246`. -/
theorem zarankiewicz_thirtyEight_two_sided_bracket :
    ZarankiewiczRectangleFreeLower 38 238 ∧ ZarankiewiczRectangleFreeUpper 38 246 :=
  ⟨zarankiewicz_thirtyEight_lower_witness, zarankiewicz_thirtyEight_upper_record⟩

end TruthMines.ZarankiewiczExtremalBounds

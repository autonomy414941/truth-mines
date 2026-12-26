module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.Results.RandomizedTarskiTripling.Base2D
public import TruthMines.Results.RandomizedTarskiTripling.SublabelChain

/-!
# Recursive Dimension-Tripling Hierarchy, Expectation Compiler, and Grid Embedding

This module assembles the decoupled `(w, L)` recursive dimension-tripling family
`levelMap w r L hw ω j : Grid (gridWidth w r L) (2 * 3 ^ r) → Grid (gridWidth w r L) (2 * 3 ^ r)`:

1. `levelMap_isUniqueTarski`: coordinatewise monotonicity and unique fixed point
   `levelFixedPoint w r L hw ω j` for all `r ≥ 0`, `w ≥ 2`, and `j : Fin L`.
2. `compileLevel` and `compileLevel_queriesUsed_sum_le`: multi-instance recursive compilation of
   adaptive `Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)` query programs to top-label threshold
   programs `OracleProg ℕ Bool Ans` with exact evaluation and seed-summed query inequality
   `b ^ (r + 1) * ∑ ω, ... ≤ 8 * 24 ^ r * ∑ ω, ...`.
3. `embedGridMap` and `pullbackTree`: monotonicity- and unique-fixed-point-preserving grid/dimension
   padding `(n₀, d₀) ↪ (n, d)`.
4. `gridSize_one_le` and `gridSize_le_two_pow`: explicit grid-width upper bounds
   `gridSize (4 ^ b) 1 ≤ 2 ^ (10 * b + 3)` and `gridSize (4 ^ b) k ≤ 2 ^ (3 * b * (k + 2) ^ 2)`
   for `b ≥ 2`.
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-! ## Recursive Seed Space and Grid Positivity -/

/-- Recursive random seed for level `r` (`d_r = 2 * 3 ^ r`) with stripe width `w` and top label
count `L`. -/
@[reducible]
def LevelSeed (w : ℕ) : ℕ → ℕ → Type
  | 0, L => Fin (L + 1) → Fin w
  | r + 1, L => SublabelSeed w L × (Fin (subBlockCount w L) → LevelSeed w r (subLabelCount w L))

noncomputable instance instFintypeLevelSeed (w : ℕ) : ∀ (r L : ℕ), Fintype (LevelSeed w r L)
  | 0, L => inferInstanceAs (Fintype (Fin (L + 1) → Fin w))
  | r + 1, L =>
      letI : Fintype (LevelSeed w r (subLabelCount w L)) :=
        instFintypeLevelSeed w r (subLabelCount w L)
      inferInstanceAs
        (Fintype (SublabelSeed w L × (Fin (subBlockCount w L) → LevelSeed w r (subLabelCount w L))))

lemma nonempty_levelSeed {w : ℕ} (hw : 1 ≤ w) : ∀ (r L : ℕ), Nonempty (LevelSeed w r L)
  | 0, _ => ⟨fun _ => ⟨0, hw⟩⟩
  | r + 1, L =>
      let ⟨s0⟩ := nonempty_levelSeed hw r (subLabelCount w L)
      ⟨(fun _ => ⟨0, hw⟩, fun _ => s0)⟩

lemma subBlockCount_pos (w L : ℕ) : 1 ≤ subBlockCount w L := by
  dsimp only [subBlockCount]
  omega

lemma subBlockCount_ge_three {w L : ℕ} (hw : 1 ≤ w) : 3 ≤ subBlockCount w L := by
  dsimp only [subBlockCount]
  have : 2 * 1 ≤ (4 * L + 2) * w := Nat.mul_le_mul (by omega) hw
  omega

lemma gridWidth_pos {w : ℕ} (hw : 1 ≤ w) : ∀ (r L : ℕ), 1 ≤ gridWidth w r L
  | 0, L => by
      dsimp only [gridWidth]
      exact Nat.mul_pos hw (Nat.succ_pos L)
  | r + 1, L => by
      dsimp only [gridWidth]
      exact Nat.mul_pos (subBlockCount_pos w L) (gridWidth_pos hw r (subLabelCount w L))

lemma two_mul_three_pow_pos (r : ℕ) : 1 ≤ 2 * 3 ^ r := by
  have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  omega

/-! ## Minimum Coordinate Value and Seed-Independent `blockLabel` -/

/-- Minimum coordinate value over `Fin (d + 1)`. -/
def minCoordAux {n : ℕ} : ∀ {d : ℕ}, (Fin (d + 1) → Fin n) → ℕ
  | 0, U => (U 0).1
  | _ + 1, U => min (U 0).1 (minCoordAux (fun i => U i.succ))

lemma minCoordAux_le {n : ℕ} :
    ∀ {d : ℕ} (U : Fin (d + 1) → Fin n) (c : Fin (d + 1)), minCoordAux U ≤ (U c).1
  | 0, U, c => by
      have hc : c = 0 := Fin.ext (by have := c.2; omega)
      subst hc; exact le_rfl
  | _ + 1, U, c => by
      refine Fin.cases ?_ ?_ c
      · exact Nat.min_le_left _ _
      · intro i
        exact le_trans (Nat.min_le_right _ _) (minCoordAux_le (fun j => U j.succ) i)

lemma exists_eq_minCoordAux {n : ℕ} :
    ∀ {d : ℕ} (U : Fin (d + 1) → Fin n), ∃ c : Fin (d + 1), (U c).1 = minCoordAux U
  | 0, U => ⟨0, rfl⟩
  | _ + 1, U => by
      dsimp only [minCoordAux]
      by_cases h : (U 0).1 ≤ minCoordAux (fun i => U i.succ)
      · exact ⟨0, (Nat.min_eq_left h).symm⟩
      · obtain ⟨i, hi⟩ := exists_eq_minCoordAux (fun j => U j.succ)
        exact ⟨i.succ, by rw [hi, Nat.min_eq_right (le_of_not_ge h)]⟩

lemma minCoordAux_mono {n : ℕ} :
    ∀ {d : ℕ} {U₁ U₂ : Fin (d + 1) → Fin n},
      (∀ c, (U₁ c).1 ≤ (U₂ c).1) → minCoordAux U₁ ≤ minCoordAux U₂
  | 0, _, _, h => h 0
  | _ + 1, _, _, h =>
      min_le_min (h 0) (minCoordAux_mono fun i => h i.succ)

/-- Minimum coordinate value of a point `U : Grid n d` (`1 ≤ d`). -/
def minCoordVal {n d : ℕ} (hd : 1 ≤ d) (U : Grid n d) : ℕ :=
  minCoordAux (d := d - 1) (fun i => U ⟨i.1, by omega⟩)

lemma minCoordVal_le {n d : ℕ} (hd : 1 ≤ d) (U : Grid n d) (c : Fin d) :
    minCoordVal hd U ≤ (U c).1 := by
  have h := minCoordAux_le (d := d - 1) (fun i => U ⟨i.1, by omega⟩) ⟨c.1, by omega⟩
  simpa [minCoordVal] using h

lemma exists_eq_minCoordVal {n d : ℕ} (hd : 1 ≤ d) (U : Grid n d) :
    ∃ c : Fin d, (U c).1 = minCoordVal hd U := by
  obtain ⟨i, hi⟩ := exists_eq_minCoordAux (d := d - 1) (fun i => U ⟨i.1, by omega⟩)
  exact ⟨⟨i.1, by omega⟩, hi⟩

lemma minCoordVal_lt {n d : ℕ} (hd : 1 ≤ d) (U : Grid n d) :
    minCoordVal hd U < n := by
  obtain ⟨c, hc⟩ := exists_eq_minCoordVal hd U
  rw [← hc]
  exact (U c).2

lemma minCoordVal_mono {n d : ℕ} (hd : 1 ≤ d) {U₁ U₂ : Grid n d} (h : U₁ ≤ U₂) :
    minCoordVal hd U₁ ≤ minCoordVal hd U₂ :=
  minCoordAux_mono fun i => h ⟨i.1, by omega⟩

lemma minCoordVal_const {n d : ℕ} (hd : 1 ≤ d) (x : Fin n) :
    minCoordVal hd (fun _ => x) = x.1 := by
  apply le_antisymm
  · exact minCoordVal_le hd (fun _ => x) ⟨0, hd⟩
  · obtain ⟨c, hc⟩ := exists_eq_minCoordVal hd (fun _ => x)
    rw [← hc]

/-- Seed-independent monotone block label `blockLabel w r L P ∈ [0, L]` on
`Grid (gridWidth w r L) (2 * 3 ^ r)`. -/
def blockLabel (w r L : ℕ) (P : Grid (gridWidth w r L) (2 * 3 ^ r)) : ℕ :=
  match r with
  | 0 => minCoordVal (two_mul_three_pow_pos 0) P / w
  | r' + 1 =>
      (minCoordVal (two_mul_three_pow_pos (r' + 1)) P /
        gridWidth w r' (subLabelCount w L)) / (4 * w)

lemma blockLabel_mono (w r L : ℕ) : Monotone (blockLabel w r L) := by
  intro P₁ P₂ hle
  cases r with
  | zero =>
      dsimp only [blockLabel]
      exact Nat.div_le_div_right (minCoordVal_mono _ hle)
  | succ r' =>
      dsimp only [blockLabel]
      exact Nat.div_le_div_right (Nat.div_le_div_right (minCoordVal_mono _ hle))

/-- Upper corner `(n - 1, ..., n - 1)` of `Grid n d` (`1 ≤ n`). -/
def upperCorner {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : Grid n d :=
  fun _ => ⟨n - 1, by omega⟩

lemma blockLabel_upperCorner {w : ℕ} (hw : 1 ≤ w) (r L : ℕ) :
    blockLabel w r L (upperCorner (gridWidth_pos hw r L) (2 * 3 ^ r)) = L := by
  cases r with
  | zero =>
      unfold blockLabel upperCorner
      dsimp only
      rw [minCoordVal_const]
      dsimp only [gridWidth]
      have h1 : w * (L + 1) - 1 = L * w + (w - 1) := by
        have : w * (L + 1) = L * w + w := by ring
        omega
      rw [h1, mul_add_div_stripe hw (by omega)]
  | succ r' =>
      unfold blockLabel upperCorner
      dsimp only
      rw [minCoordVal_const]
      dsimp only
      have hn' : 1 ≤ gridWidth w r' (subLabelCount w L) := gridWidth_pos hw r' (subLabelCount w L)
      have hgw : gridWidth w (r' + 1) L - 1 =
          ((4 * L + 2) * w) * gridWidth w r' (subLabelCount w L) +
            (gridWidth w r' (subLabelCount w L) - 1) := by
        change subBlockCount w L * gridWidth w r' (subLabelCount w L) - 1 = _
        dsimp only [subBlockCount]
        have : ((4 * L + 2) * w + 1) * gridWidth w r' (subLabelCount w L) =
            ((4 * L + 2) * w) * gridWidth w r' (subLabelCount w L) +
              gridWidth w r' (subLabelCount w L) := by ring
        omega
      rw [hgw, mul_add_div_stripe hn' (by omega)]
      have h4w : 1 ≤ 4 * w := by omega
      have h2 : (4 * L + 2) * w = L * (4 * w) + 2 * w := by ring
      rw [h2, mul_add_div_stripe h4w (by omega)]

/-! ## Three-Block Coordinate Splitting, Local Clipping, and Pairwise Scores -/

lemma dim_succ_eq (r : ℕ) : 2 * 3 ^ (r + 1) = 3 * (2 * 3 ^ r) := by ring

/-- First sub-block of `2 * 3 ^ r` coordinates inside `Grid N (2 * 3 ^ (r + 1))`. -/
def subCoord0 {N r : ℕ} (P : Grid N (2 * 3 ^ (r + 1))) : Grid N (2 * 3 ^ r) :=
  fun i => P ⟨i.1, by have := i.2; have := dim_succ_eq r; omega⟩

/-- Second sub-block of `2 * 3 ^ r` coordinates inside `Grid N (2 * 3 ^ (r + 1))`. -/
def subCoord1 {N r : ℕ} (P : Grid N (2 * 3 ^ (r + 1))) : Grid N (2 * 3 ^ r) :=
  fun i => P ⟨2 * 3 ^ r + i.1, by have := i.2; have := dim_succ_eq r; omega⟩

/-- Third sub-block of `2 * 3 ^ r` coordinates inside `Grid N (2 * 3 ^ (r + 1))`. -/
def subCoord2 {N r : ℕ} (P : Grid N (2 * 3 ^ (r + 1))) : Grid N (2 * 3 ^ r) :=
  fun i => P ⟨2 * (2 * 3 ^ r) + i.1, by have := i.2; have := dim_succ_eq r; omega⟩

/-- Join three `Grid N (2 * 3 ^ r)` points into `Grid N (2 * 3 ^ (r + 1))`. -/
def joinCoords {N r : ℕ} (U0 U1 U2 : Grid N (2 * 3 ^ r)) : Grid N (2 * 3 ^ (r + 1)) :=
  fun c =>
    if h0 : c.1 < 2 * 3 ^ r then
      U0 ⟨c.1, h0⟩
    else if h1 : c.1 < 2 * (2 * 3 ^ r) then
      U1 ⟨c.1 - 2 * 3 ^ r, by omega⟩
    else
      U2 ⟨c.1 - 2 * (2 * 3 ^ r), by have := c.2; have := dim_succ_eq r; omega⟩

@[simp]
lemma subCoord0_joinCoords {N r : ℕ} (U0 U1 U2 : Grid N (2 * 3 ^ r)) :
    subCoord0 (joinCoords U0 U1 U2) = U0 := by
  funext i
  dsimp only [subCoord0, joinCoords]
  simp only [i.2, ↓reduceDIte]

@[simp]
lemma subCoord1_joinCoords {N r : ℕ} (U0 U1 U2 : Grid N (2 * 3 ^ r)) :
    subCoord1 (joinCoords U0 U1 U2) = U1 := by
  funext i
  dsimp only [subCoord1, joinCoords]
  have hnot0 : ¬ (2 * 3 ^ r + i.1 < 2 * 3 ^ r) := by omega
  have h1 : 2 * 3 ^ r + i.1 < 2 * (2 * 3 ^ r) := by have := i.2; omega
  simp only [hnot0, h1, ↓reduceDIte]
  congr 1
  ext; dsimp only; omega

@[simp]
lemma subCoord2_joinCoords {N r : ℕ} (U0 U1 U2 : Grid N (2 * 3 ^ r)) :
    subCoord2 (joinCoords U0 U1 U2) = U2 := by
  funext i
  dsimp only [subCoord2, joinCoords]
  have hnot0 : ¬ (2 * (2 * 3 ^ r) + i.1 < 2 * 3 ^ r) := by omega
  have hnot1 : ¬ (2 * (2 * 3 ^ r) + i.1 < 2 * (2 * 3 ^ r)) := by omega
  simp only [hnot0, hnot1, ↓reduceDIte]
  congr 1
  ext; dsimp only; omega

lemma joinCoords_subCoords {N r : ℕ} (P : Grid N (2 * 3 ^ (r + 1))) :
    joinCoords (subCoord0 P) (subCoord1 P) (subCoord2 P) = P := by
  funext c
  dsimp only [joinCoords, subCoord0, subCoord1, subCoord2]
  by_cases h0 : c.1 < 2 * 3 ^ r
  · simp only [h0, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte]
    by_cases h1 : c.1 < 2 * (2 * 3 ^ r)
    · simp only [h1, ↓reduceDIte]
      congr 1; ext; dsimp only; omega
    · simp only [h1, ↓reduceDIte]
      congr 1; ext; dsimp only; omega

lemma subCoord0_mono {N r : ℕ} {P₁ P₂ : Grid N (2 * 3 ^ (r + 1))} (h : P₁ ≤ P₂) :
    subCoord0 P₁ ≤ subCoord0 P₂ := fun i => h ⟨i.1, _⟩

lemma subCoord1_mono {N r : ℕ} {P₁ P₂ : Grid N (2 * 3 ^ (r + 1))} (h : P₁ ≤ P₂) :
    subCoord1 P₁ ≤ subCoord1 P₂ := fun i => h ⟨2 * 3 ^ r + i.1, _⟩

lemma subCoord2_mono {N r : ℕ} {P₁ P₂ : Grid N (2 * 3 ^ (r + 1))} (h : P₁ ≤ P₂) :
    subCoord2 P₁ ≤ subCoord2 P₂ := fun i => h ⟨2 * (2 * 3 ^ r) + i.1, _⟩

lemma joinCoords_mono {N r : ℕ} {U0 V0 U1 V1 U2 V2 : Grid N (2 * 3 ^ r)}
    (h0 : U0 ≤ V0) (h1 : U1 ≤ V1) (h2 : U2 ≤ V2) :
    joinCoords U0 U1 U2 ≤ joinCoords V0 V1 V2 := by
  intro c
  dsimp only [joinCoords]
  by_cases hc0 : c.1 < 2 * 3 ^ r
  · simp only [hc0, ↓reduceDIte]; exact h0 _
  · simp only [hc0, ↓reduceDIte]
    by_cases hc1 : c.1 < 2 * (2 * 3 ^ r)
    · simp only [hc1, ↓reduceDIte]; exact h1 _
    · simp only [hc1, ↓reduceDIte]; exact h2 _

lemma minCoordVal_joinCoords {N r : ℕ} (U0 U1 U2 : Grid N (2 * 3 ^ r)) :
    minCoordVal (two_mul_three_pow_pos (r + 1)) (joinCoords U0 U1 U2) =
      min (minCoordVal (two_mul_three_pow_pos r) U0)
        (min (minCoordVal (two_mul_three_pow_pos r) U1)
             (minCoordVal (two_mul_three_pow_pos r) U2)) := by
  have hd := two_mul_three_pow_pos r
  have hd1 := two_mul_three_pow_pos (r + 1)
  have hdim := dim_succ_eq r
  apply le_antisymm
  · refine le_min ?_ (le_min ?_ ?_)
    · obtain ⟨i, hi⟩ := exists_eq_minCoordVal hd U0
      calc
        minCoordVal hd1 (joinCoords U0 U1 U2)
            ≤ (joinCoords U0 U1 U2 ⟨i.1, by have := i.2; omega⟩).1 :=
              minCoordVal_le hd1 (joinCoords U0 U1 U2) _
        _ = (subCoord0 (joinCoords U0 U1 U2) i).1 := rfl
        _ = (U0 i).1 := by rw [subCoord0_joinCoords]
        _ = minCoordVal hd U0 := hi
    · obtain ⟨i, hi⟩ := exists_eq_minCoordVal hd U1
      calc
        minCoordVal hd1 (joinCoords U0 U1 U2)
            ≤ (joinCoords U0 U1 U2 ⟨2 * 3 ^ r + i.1, by have := i.2; omega⟩).1 :=
              minCoordVal_le hd1 (joinCoords U0 U1 U2) _
        _ = (subCoord1 (joinCoords U0 U1 U2) i).1 := rfl
        _ = (U1 i).1 := by rw [subCoord1_joinCoords]
        _ = minCoordVal hd U1 := hi
    · obtain ⟨i, hi⟩ := exists_eq_minCoordVal hd U2
      calc
        minCoordVal hd1 (joinCoords U0 U1 U2)
            ≤ (joinCoords U0 U1 U2 ⟨2 * (2 * 3 ^ r) + i.1, by have := i.2; omega⟩).1 :=
              minCoordVal_le hd1 (joinCoords U0 U1 U2) _
        _ = (subCoord2 (joinCoords U0 U1 U2) i).1 := rfl
        _ = (U2 i).1 := by rw [subCoord2_joinCoords]
        _ = minCoordVal hd U2 := hi
  · obtain ⟨c, hc⟩ := exists_eq_minCoordVal hd1 (joinCoords U0 U1 U2)
    rw [← hc]
    dsimp only [joinCoords]
    by_cases h0 : c.1 < 2 * 3 ^ r
    · simp only [h0, ↓reduceDIte]
      exact le_trans (Nat.min_le_left _ _) (minCoordVal_le hd U0 _)
    · simp only [h0, ↓reduceDIte]
      by_cases h1 : c.1 < 2 * (2 * 3 ^ r)
      · simp only [h1, ↓reduceDIte]
        exact le_trans (Nat.min_le_right _ _)
          (le_trans (Nat.min_le_left _ _) (minCoordVal_le hd U1 _))
      · simp only [h1, ↓reduceDIte]
        exact le_trans (Nat.min_le_right _ _)
          (le_trans (Nat.min_le_right _ _) (minCoordVal_le hd U2 _))

/-- Minimum sub-block index `indBlock U < subBlockCount w L` of a `2 * 3 ^ r`-dimensional component
at level `r + 1`. -/
def indBlock {w r L : ℕ} (U : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) : ℕ :=
  minCoordVal (two_mul_three_pow_pos r) U / gridWidth w r (subLabelCount w L)

lemma indBlock_lt {w r L : ℕ} (_hw : 1 ≤ w)
    (U : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) :
    indBlock U < subBlockCount w L := by
  have hlt : minCoordVal (two_mul_three_pow_pos r) U < gridWidth w (r + 1) L :=
    minCoordVal_lt (two_mul_three_pow_pos r) U
  have hgw : gridWidth w (r + 1) L =
      gridWidth w r (subLabelCount w L) * subBlockCount w L := by
    dsimp only [gridWidth]
    exact Nat.mul_comm _ _
  exact Nat.div_lt_of_lt_mul (hgw ▸ hlt)

lemma indBlock_mono {w r L : ℕ} {U₁ U₂ : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)}
    (h : U₁ ≤ U₂) : indBlock U₁ ≤ indBlock U₂ :=
  Nat.div_le_div_right (minCoordVal_mono _ h)

/-- Clamped local coordinate `clipLocal hw a U` inside sub-block `a`. -/
def clipLocal {w r L : ℕ} (hw : 1 ≤ w) (a : ℕ)
    (U : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) :
    Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r) :=
  let n' := gridWidth w r (subLabelCount w L)
  have hn' : 1 ≤ n' := gridWidth_pos hw r (subLabelCount w L)
  fun c => ⟨min (n' - 1) ((U c).1 - a * n'), by omega⟩

lemma clipLocal_mono {w r L : ℕ} (hw : 1 ≤ w) (a : ℕ)
    {U₁ U₂ : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)} (h : U₁ ≤ U₂) :
    clipLocal hw a U₁ ≤ clipLocal hw a U₂ := by
  intro c
  rw [Fin.le_iff_val_le_val]
  have hc : (U₁ c).1 ≤ (U₂ c).1 := h c
  dsimp only [clipLocal]
  omega

/-- Lift a local point `u` in `Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)` into
sub-block `a : Fin (subBlockCount w L)`. -/
def liftBlock {w r L : ℕ} (a : Fin (subBlockCount w L))
    (u : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    Grid (gridWidth w (r + 1) L) (2 * 3 ^ r) :=
  fun c => ⟨a.1 * gridWidth w r (subLabelCount w L) + (u c).1, by
    have ha : a.1 + 1 ≤ subBlockCount w L := Nat.succ_le_of_lt a.2
    have hmul : (a.1 + 1) * gridWidth w r (subLabelCount w L) ≤
        subBlockCount w L * gridWidth w r (subLabelCount w L) :=
      Nat.mul_le_mul_right _ ha
    have hexp : (a.1 + 1) * gridWidth w r (subLabelCount w L) =
        a.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) := by ring
    have hu := (u c).2
    dsimp only [gridWidth]
    omega⟩

lemma liftBlock_mono {w r L : ℕ} {a₁ a₂ : Fin (subBlockCount w L)}
    {u₁ u₂ : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)}
    (ha : a₁ ≤ a₂) (hu : u₁ ≤ u₂) :
    liftBlock a₁ u₁ ≤ liftBlock a₂ u₂ := by
  intro c
  rw [Fin.le_iff_val_le_val]
  dsimp only [liftBlock]
  by_cases heq : a₁ = a₂
  · subst heq
    have := hu c
    rw [Fin.le_iff_val_le_val] at this
    omega
  · have hlt : a₁.1 + 1 ≤ a₂.1 :=
      Nat.succ_le_of_lt (lt_of_le_of_ne ha (fun h => heq (Fin.ext h)))
    have hmul : (a₁.1 + 1) * gridWidth w r (subLabelCount w L) ≤
        a₂.1 * gridWidth w r (subLabelCount w L) :=
      Nat.mul_le_mul_right _ hlt
    have hexp : (a₁.1 + 1) * gridWidth w r (subLabelCount w L) =
        a₁.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) := by ring
    have hu₁ := (u₁ c).2
    omega

lemma minCoordVal_liftBlock_bounds {w r L : ℕ} (a : Fin (subBlockCount w L))
    (u : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    a.1 * gridWidth w r (subLabelCount w L) ≤
        minCoordVal (two_mul_three_pow_pos r) (liftBlock a u) ∧
      minCoordVal (two_mul_three_pow_pos r) (liftBlock a u) <
        a.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) := by
  obtain ⟨c, hc⟩ := exists_eq_minCoordVal (two_mul_three_pow_pos r) (liftBlock a u)
  rw [← hc]
  dsimp only [liftBlock]
  have := (u c).2
  omega

@[simp]
lemma indBlock_liftBlock {w r L : ℕ} (hw : 1 ≤ w) (a : Fin (subBlockCount w L))
    (u : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    indBlock (liftBlock a u) = a.1 := by
  have hn' : 1 ≤ gridWidth w r (subLabelCount w L) := gridWidth_pos hw r (subLabelCount w L)
  have hb := minCoordVal_liftBlock_bounds a u
  set m := minCoordVal (two_mul_three_pow_pos r) (liftBlock a u)
  have hm : m = a.1 * gridWidth w r (subLabelCount w L) +
      (m - a.1 * gridWidth w r (subLabelCount w L)) := by omega
  dsimp only [indBlock]
  change m / gridWidth w r (subLabelCount w L) = a.1
  rw [hm, mul_add_div_stripe hn' (by omega)]

@[simp]
lemma clipLocal_liftBlock_self {w r L : ℕ} (hw : 1 ≤ w) (a : Fin (subBlockCount w L))
    (u : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    clipLocal hw a.1 (liftBlock a u) = u := by
  funext c
  apply Fin.ext
  dsimp only [clipLocal, liftBlock]
  have := (u c).2
  omega

lemma clipLocal_eq_upperCorner_of_lt_indBlock {w r L : ℕ} (hw : 1 ≤ w)
    {a : ℕ} {U : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)} (hlt : a < indBlock U) :
    clipLocal hw a U = upperCorner (gridWidth_pos hw r (subLabelCount w L)) (2 * 3 ^ r) := by
  set n' := gridWidth w r (subLabelCount w L)
  have hn' : 1 ≤ n' := gridWidth_pos hw r (subLabelCount w L)
  have hmul : (a + 1) * n' ≤ (minCoordVal (two_mul_three_pow_pos r) U / n') * n' :=
    Nat.mul_le_mul_right n' (Nat.succ_le_of_lt hlt)
  have hdiv_le : (minCoordVal (two_mul_three_pow_pos r) U / n') * n' ≤
      minCoordVal (two_mul_three_pow_pos r) U := Nat.div_mul_le_self _ _
  have hexp : (a + 1) * n' = a * n' + n' := by ring
  funext c
  apply Fin.ext
  dsimp only [clipLocal, upperCorner]
  have hle_c := minCoordVal_le (two_mul_three_pow_pos r) U c
  dsimp only [n'] at *
  omega

lemma blockLabel_clipLocal_of_lt_indBlock {w r L : ℕ} (hw : 1 ≤ w)
    {a : ℕ} {U : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)} (hlt : a < indBlock U) :
    blockLabel w r (subLabelCount w L) (clipLocal hw a U) = subLabelCount w L := by
  rw [clipLocal_eq_upperCorner_of_lt_indBlock hw hlt, blockLabel_upperCorner hw]

/-- Upward-closed indicator term `m` for the pairwise block score `pairScore`. -/
def pairScoreTerm {w r L : ℕ} (hw : 1 ≤ w)
    (U V : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) (m : ℕ) : ℕ :=
  if m ≤ indBlock U ∧ m + 1 ≤ indBlock V ∧
      (L + 1) * w + 1 ≤
        blockLabel w r (subLabelCount w L) (clipLocal hw m U) +
          blockLabel w r (subLabelCount w L) (clipLocal hw (m + 1) V) then
    1
  else
    0

/-- Monotone pairwise score `A(U, V) ∈ [0, subBlockCount w L - 1]`. -/
def pairScore {w r L : ℕ} (hw : 1 ≤ w)
    (U V : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) : ℕ :=
  ∑ m : Fin (subBlockCount w L - 1), pairScoreTerm hw U V m.1

lemma pairScore_mono {w r L : ℕ} (hw : 1 ≤ w)
    {U₁ U₂ V₁ V₂ : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    pairScore hw U₁ V₁ ≤ pairScore hw U₂ V₂ := by
  refine Finset.sum_le_sum fun m _ => ?_
  dsimp only [pairScoreTerm]
  have hu := indBlock_mono hU
  have hv := indBlock_mono hV
  have hlblU := blockLabel_mono w r (subLabelCount w L) (clipLocal_mono hw m.1 hU)
  have hlblV := blockLabel_mono w r (subLabelCount w L) (clipLocal_mono hw (m.1 + 1) hV)
  split_ifs <;> omega

lemma pairScore_le {w r L : ℕ} (hw : 1 ≤ w)
    (U V : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) :
    pairScore hw U V ≤ subBlockCount w L - 1 := by
  calc
    pairScore hw U V
        ≤ ∑ _m : Fin (subBlockCount w L - 1), 1 := by
          refine Finset.sum_le_sum fun m _ => ?_
          dsimp only [pairScoreTerm]
          split_ifs <;> omega
    _ = subBlockCount w L - 1 := by simp

lemma sum_fin_indicator_lt {K k : ℕ} (hk : k ≤ K) :
    (∑ m : Fin K, if m.1 < k then 1 else 0) = k := by
  induction K generalizing k with
  | zero =>
      have hk0 : k = 0 := by omega
      subst hk0; simp
  | succ K' ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      by_cases hlt : K' < k
      · have hk_eq : k = K' + 1 := by omega
        subst hk_eq
        have hcongr :
            (∑ i : Fin K', if i.1 < K' + 1 then 1 else 0) =
              (∑ i : Fin K', if i.1 < K' then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have := i.2; simp [this, Nat.lt_succ_of_lt this]
        rw [hcongr, ih le_rfl]
        simp
      · rw [ih (by omega)]
        simp [hlt]

lemma pairScore_eq {w r L : ℕ} (hw : 1 ≤ w)
    (U V : Grid (gridWidth w (r + 1) L) (2 * 3 ^ r)) :
    pairScore hw U V =
      if indBlock V ≤ indBlock U then
        indBlock V
      else if indBlock V = indBlock U + 1 then
        indBlock U +
          (if (L + 1) * w + 1 ≤
              blockLabel w r (subLabelCount w L) (clipLocal hw (indBlock U) U) +
                blockLabel w r (subLabelCount w L) (clipLocal hw (indBlock U + 1) V) then
            1
          else
            0)
      else
        indBlock U + 1 := by
  set u := indBlock U
  set v := indBlock V
  have hu_lt : u < subBlockCount w L := indBlock_lt hw U
  have hv_lt : v < subBlockCount w L := indBlock_lt hw V
  have hM_le_L' : (L + 1) * w + 1 ≤ subLabelCount w L := by
    dsimp only [subLabelCount]; omega
  by_cases hvu : v ≤ u
  · rw [ite_eq_left_iff.mpr (fun hc => absurd hvu hc)]
    have hcongr :
        (∑ m : Fin (subBlockCount w L - 1), pairScoreTerm hw U V m.1) =
          (∑ m : Fin (subBlockCount w L - 1), if m.1 < v then 1 else 0) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [pairScoreTerm]
      by_cases hmv : m.1 < v
      · have hmu : m.1 < u := lt_of_lt_of_le hmv hvu
        have hlbl : blockLabel w r (subLabelCount w L) (clipLocal hw m.1 U) = subLabelCount w L :=
          blockLabel_clipLocal_of_lt_indBlock hw hmu
        rw [hlbl]
        split_ifs <;> omega
      · split_ifs <;> omega
    dsimp only [pairScore]
    rw [hcongr, sum_fin_indicator_lt (by omega)]
  · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hvu)]
    by_cases hveq : v = u + 1
    · rw [ite_eq_left_iff.mpr (fun hc => absurd hveq hc)]
      set b := if (L + 1) * w + 1 ≤
          blockLabel w r (subLabelCount w L) (clipLocal hw u U) +
            blockLabel w r (subLabelCount w L) (clipLocal hw (u + 1) V) then 1 else 0
      have hsplit :
          (∑ m : Fin (subBlockCount w L - 1), pairScoreTerm hw U V m.1) =
            (∑ m : Fin (subBlockCount w L - 1), if m.1 < u then 1 else 0) +
              (∑ m : Fin (subBlockCount w L - 1), if m.1 = u then b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [pairScoreTerm]
        by_cases hlt : m.1 < u
        · have hne : m.1 ≠ u := by omega
          have hlbl : blockLabel w r (subLabelCount w L) (clipLocal hw m.1 U) = subLabelCount w L :=
            blockLabel_clipLocal_of_lt_indBlock hw hlt
          rw [hlbl]
          simp only [hlt, hne, ↓reduceIte, add_zero]
          split_ifs <;> omega
        · by_cases heq : m.1 = u
          · rw [heq]
            have hnot_u : ¬ (u < u) := lt_irrefl u
            simp only [hnot_u, ↓reduceIte, zero_add]
            dsimp only [b]
            split_ifs <;> omega
          · simp only [hlt, heq, ↓reduceIte]
            split_ifs <;> omega
      dsimp only [pairScore]
      rw [hsplit, sum_fin_indicator_lt (by omega)]
      congr 1
      let uFin : Fin (subBlockCount w L - 1) := ⟨u, by omega⟩
      have hsingle :
          (∑ m : Fin (subBlockCount w L - 1), if m.1 = u then b else 0) =
            (∑ m : Fin (subBlockCount w L - 1), if m = uFin then b else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : m = uFin
        · subst hm; simp [uFin]
        · have hne : m.1 ≠ u := fun h => hm (Fin.ext h)
          simp [hm, hne]
      rw [hsingle]
      simp
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hveq)]
      have huv1 : u + 1 < v := by omega
      have hcongr :
          (∑ m : Fin (subBlockCount w L - 1), pairScoreTerm hw U V m.1) =
            (∑ m : Fin (subBlockCount w L - 1), if m.1 < u + 1 then 1 else 0) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [pairScoreTerm]
        by_cases hmu : m.1 < u + 1
        · have hmv : m.1 + 1 < v := by omega
          have hlbl :
              blockLabel w r (subLabelCount w L) (clipLocal hw (m.1 + 1) V) = subLabelCount w L :=
            blockLabel_clipLocal_of_lt_indBlock hw hmv
          rw [hlbl]
          split_ifs <;> omega
        · split_ifs <;> omega
      dsimp only [pairScore]
      rw [hcongr, sum_fin_indicator_lt (by omega)]

/-! ## Recursive Dimension-Tripling Family: Monotonicity and Unique Fixed Point -/

/-- Total pairwise score `S(P) = A(X, Y) + A(X, Z) + A(Y, Z)` on `Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))`. -/
def totalTriplingScore {w r L : ℕ} (hw : 1 ≤ w)
    (P : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) : ℕ :=
  let X := subCoord0 P
  let Y := subCoord1 P
  let Z := subCoord2 P
  pairScore hw X Y + pairScore hw X Z + pairScore hw Y Z

lemma totalTriplingScore_le {w r L : ℕ} (hw : 1 ≤ w)
    (P : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) :
    totalTriplingScore hw P ≤ 3 * (subBlockCount w L - 1) := by
  dsimp only [totalTriplingScore]
  have h1 := pairScore_le hw (subCoord0 P) (subCoord1 P)
  have h2 := pairScore_le hw (subCoord0 P) (subCoord2 P)
  have h3 := pairScore_le hw (subCoord1 P) (subCoord2 P)
  omega

lemma totalTriplingScore_mono {w r L : ℕ} (hw : 1 ≤ w)
    {P₁ P₂ : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))} (h : P₁ ≤ P₂) :
    totalTriplingScore hw P₁ ≤ totalTriplingScore hw P₂ := by
  dsimp only [totalTriplingScore]
  have h1 := pairScore_mono hw (subCoord0_mono h) (subCoord1_mono h)
  have h2 := pairScore_mono hw (subCoord0_mono h) (subCoord2_mono h)
  have h3 := pairScore_mono hw (subCoord1_mono h) (subCoord2_mono h)
  omega

/-- First target sub-block `r1 = (S - 1) / 3`. -/
def targetBlock1 {w r L : ℕ} (hw : 1 ≤ w)
    (P : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) : Fin (subBlockCount w L) :=
  ⟨(totalTriplingScore hw P - 1) / 3, by
    have := totalTriplingScore_le hw P
    have := subBlockCount_pos w L
    omega⟩

/-- Second target sub-block `r2 = (S + 1) / 3`. -/
def targetBlock2 {w r L : ℕ} (hw : 1 ≤ w)
    (P : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) : Fin (subBlockCount w L) :=
  ⟨(totalTriplingScore hw P + 1) / 3, by
    have := totalTriplingScore_le hw P
    have := subBlockCount_pos w L
    omega⟩

/-- Third target sub-block `r3 = min (N - 1) ((S + 3) / 3)`. -/
def targetBlock3 {w r L : ℕ} (hw : 1 ≤ w)
    (P : Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) : Fin (subBlockCount w L) :=
  ⟨min (subBlockCount w L - 1) ((totalTriplingScore hw P + 3) / 3), by
    have := subBlockCount_pos w L
    omega⟩

/-- Recursive level-`r` hard Tarski map on `Grid (gridWidth w r L) (2 * 3 ^ r)`. -/
def levelMap (w : ℕ) :
    ∀ (r L : ℕ) (_hw : 1 ≤ w),
      LevelSeed w r L → Fin L →
        Grid (gridWidth w r L) (2 * 3 ^ r) → Grid (gridWidth w r L) (2 * 3 ^ r)
  | 0, L, hw, P, j => base2DMap w L hw P j
  | r + 1, L, hw, ω, j => fun P =>
      let r1 := targetBlock1 hw P
      let r2 := targetBlock2 hw P
      let r3 := targetBlock3 hw P
      let v1 := levelMap w r (subLabelCount w L) hw (ω.2 r1)
        (sublabelVal w L ω.1 j r1) (clipLocal hw r1.1 (subCoord0 P))
      let v2 := levelMap w r (subLabelCount w L) hw (ω.2 r2)
        (sublabelVal w L ω.1 j r2) (clipLocal hw r2.1 (subCoord1 P))
      let v3 := levelMap w r (subLabelCount w L) hw (ω.2 r3)
        (sublabelVal w L ω.1 j r3) (clipLocal hw r3.1 (subCoord2 P))
      joinCoords (liftBlock r1 v1) (liftBlock r2 v2) (liftBlock r3 v3)

lemma switchIdx_add_two_lt {w L : ℕ} (hw : 1 ≤ w) (j : Fin L) :
    4 * j.1 * w + 3 < subBlockCount w L := by
  have hj : j.1 + 1 ≤ L := Nat.succ_le_of_lt j.2
  have hmul : (4 * j.1 + 4) * w ≤ (4 * L + 2) * w :=
    Nat.mul_le_mul_right w (by omega)
  have hexp : (4 * j.1 + 4) * w = 4 * j.1 * w + 4 * w := by ring
  dsimp only [subBlockCount]
  omega

/-- Unique fixed point of `levelMap w r L hw ω j`. -/
def levelFixedPoint (w : ℕ) :
    ∀ (r L : ℕ) (_hw : 1 ≤ w),
      LevelSeed w r L → Fin L → Grid (gridWidth w r L) (2 * 3 ^ r)
  | 0, L, _, P, j => base2DFixedPoint w L P j
  | r + 1, L, hw, ω, j =>
      have hlt := switchIdx_add_two_lt hw j
      let q0 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 1, by omega⟩
      let q1 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 2, by omega⟩
      let q2 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 3, hlt⟩
      let u0 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q0) (sublabelVal w L ω.1 j q0)
      let u1 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q1) (sublabelVal w L ω.1 j q1)
      let u2 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q2) (sublabelVal w L ω.1 j q2)
      joinCoords (liftBlock q0 u0) (liftBlock q1 u1) (liftBlock q2 u2)

theorem blockLabel_levelFixedPoint (w : ℕ) (hw : 1 ≤ w) :
    ∀ (r L : ℕ) (ω : LevelSeed w r L) (j : Fin L),
      blockLabel w r L (levelFixedPoint w r L hw ω j) = j.1
  | 0, L, P, j => by
      dsimp only [blockLabel, levelFixedPoint, minCoordVal, minCoordAux]
      have h0 : (base2DFixedPoint w L P j ⟨0, by decide⟩).1 =
          j.1 * w + (P ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 := rfl
      have h1 : (base2DFixedPoint w L P j ⟨1, by decide⟩).1 =
          (j.1 + 1) * w + (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1 := rfl
      change min (base2DFixedPoint w L P j ⟨0, by decide⟩).1
        (base2DFixedPoint w L P j ⟨1, by decide⟩).1 / w = j.1
      rw [h0, h1]
      have hle : j.1 * w + (P ⟨j.1, Nat.lt_succ_of_lt j.2⟩).1 ≤
          (j.1 + 1) * w + (P ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩).1 := by
        have hp0 := (P ⟨j.1, Nat.lt_succ_of_lt j.2⟩).2
        have hexp : (j.1 + 1) * w = j.1 * w + w := by ring
        omega
      rw [Nat.min_eq_left hle, mul_add_div_stripe hw (P _).2]
  | r + 1, L, ω, j => by
      have hlt := switchIdx_add_two_lt hw j
      let q0 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 1, by omega⟩
      let q1 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 2, by omega⟩
      let q2 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 3, hlt⟩
      let u0 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q0) (sublabelVal w L ω.1 j q0)
      let u1 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q1) (sublabelVal w L ω.1 j q1)
      let u2 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q2) (sublabelVal w L ω.1 j q2)
      change (minCoordVal (two_mul_three_pow_pos (r + 1))
          (joinCoords (liftBlock q0 u0) (liftBlock q1 u1) (liftBlock q2 u2)) /
        gridWidth w r (subLabelCount w L)) / (4 * w) = j.1
      rw [minCoordVal_joinCoords]
      have hb0 := minCoordVal_liftBlock_bounds q0 u0
      have hb1 := minCoordVal_liftBlock_bounds q1 u1
      have hb2 := minCoordVal_liftBlock_bounds q2 u2
      have hq01 : q0.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) =
          q1.1 * gridWidth w r (subLabelCount w L) := by
        dsimp only [q0, q1]; ring
      have hq12 : q1.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) =
          q2.1 * gridWidth w r (subLabelCount w L) := by
        dsimp only [q1, q2]; ring
      have hmin_eq :
          min (minCoordVal (two_mul_three_pow_pos r) (liftBlock q0 u0))
            (min (minCoordVal (two_mul_three_pow_pos r) (liftBlock q1 u1))
                 (minCoordVal (two_mul_three_pow_pos r) (liftBlock q2 u2))) =
          minCoordVal (two_mul_three_pow_pos r) (liftBlock q0 u0) := by
        omega
      rw [hmin_eq]
      change indBlock (liftBlock q0 u0) / (4 * w) = j.1
      rw [indBlock_liftBlock hw q0 u0]
      dsimp only [q0]
      have h4w : 1 ≤ 4 * w := by omega
      have hexp : 4 * j.1 * w + 1 = j.1 * (4 * w) + 1 := by ring
      rw [hexp, mul_add_div_stripe h4w (by omega)]

lemma liftBlock_le_of_lt {w r L : ℕ} {a₁ a₂ : Fin (subBlockCount w L)} (hlt : a₁ < a₂)
    (u₁ u₂ : Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    liftBlock a₁ u₁ ≤ liftBlock a₂ u₂ := by
  intro c
  rw [Fin.le_iff_val_le_val]
  dsimp only [liftBlock]
  have h1 : a₁.1 + 1 ≤ a₂.1 := Nat.succ_le_of_lt hlt
  have hmul : (a₁.1 + 1) * gridWidth w r (subLabelCount w L) ≤
      a₂.1 * gridWidth w r (subLabelCount w L) := Nat.mul_le_mul_right _ h1
  have hexp : (a₁.1 + 1) * gridWidth w r (subLabelCount w L) =
      a₁.1 * gridWidth w r (subLabelCount w L) + gridWidth w r (subLabelCount w L) := by ring
  have hu₁ := (u₁ c).2
  omega

theorem levelMap_monotone (w : ℕ) :
    ∀ (r L : ℕ) (hw : 1 ≤ w) (ω : LevelSeed w r L) (j : Fin L),
      Monotone (levelMap w r L hw ω j)
  | 0, L, hw, P, j => base2DMap_monotone w L hw P j
  | r + 1, L, hw, ω, j => by
      intro P₁ P₂ hle
      dsimp only [levelMap]
      have hS : totalTriplingScore hw P₁ ≤ totalTriplingScore hw P₂ :=
        totalTriplingScore_mono hw hle
      have hr1 : targetBlock1 hw P₁ ≤ targetBlock1 hw P₂ := by
        rw [Fin.le_iff_val_le_val]; dsimp only [targetBlock1]; omega
      have hr2 : targetBlock2 hw P₁ ≤ targetBlock2 hw P₂ := by
        rw [Fin.le_iff_val_le_val]; dsimp only [targetBlock2]; omega
      have hr3 : targetBlock3 hw P₁ ≤ targetBlock3 hw P₂ := by
        rw [Fin.le_iff_val_le_val]; dsimp only [targetBlock3]; omega
      refine joinCoords_mono ?_ ?_ ?_
      · by_cases heq1 : targetBlock1 hw P₁ = targetBlock1 hw P₂
        · rw [heq1]
          exact liftBlock_mono le_rfl (levelMap_monotone w r (subLabelCount w L) hw _ _
            (clipLocal_mono hw _ (subCoord0_mono hle)))
        · exact liftBlock_le_of_lt (lt_of_le_of_ne hr1 heq1) _ _
      · by_cases heq2 : targetBlock2 hw P₁ = targetBlock2 hw P₂
        · rw [heq2]
          exact liftBlock_mono le_rfl (levelMap_monotone w r (subLabelCount w L) hw _ _
            (clipLocal_mono hw _ (subCoord1_mono hle)))
        · exact liftBlock_le_of_lt (lt_of_le_of_ne hr2 heq2) _ _
      · by_cases heq3 : targetBlock3 hw P₁ = targetBlock3 hw P₂
        · rw [heq3]
          exact liftBlock_mono le_rfl (levelMap_monotone w r (subLabelCount w L) hw _ _
            (clipLocal_mono hw _ (subCoord2_mono hle)))
        · exact liftBlock_le_of_lt (lt_of_le_of_ne hr3 heq3) _ _

lemma pairScore_liftBlocks_fixed {w r L : ℕ} (hw2 : 2 ≤ w) (hw : 1 ≤ w)
    (ω : LevelSeed w (r + 1) L) (j : Fin L)
    (a b : Fin (subBlockCount w L)) :
    let ua := levelFixedPoint w r (subLabelCount w L) hw (ω.2 a) (sublabelVal w L ω.1 j a)
    let ub := levelFixedPoint w r (subLabelCount w L) hw (ω.2 b) (sublabelVal w L ω.1 j b)
    pairScore hw (liftBlock a ua) (liftBlock b ub) =
      if b.1 ≤ a.1 then
        b.1
      else if b.1 = a.1 + 1 then
        a.1 + (if a.1 ≤ 4 * j.1 * w + 1 then 1 else 0)
      else
        a.1 + 1 := by
  intro ua ub
  rw [pairScore_eq hw, indBlock_liftBlock hw a ua, indBlock_liftBlock hw b ub]
  by_cases hba : b.1 ≤ a.1
  · simp only [hba, ↓reduceIte]
  · simp only [hba, ↓reduceIte]
    by_cases hbeq : b.1 = a.1 + 1
    · simp only [hbeq, ↓reduceIte]
      have hb_fin : b = ⟨a.1 + 1, hbeq ▸ b.2⟩ := Fin.ext hbeq
      have hclip_a : clipLocal hw a.1 (liftBlock a ua) = ua := clipLocal_liftBlock_self hw a ua
      have hclip_b : clipLocal hw (a.1 + 1) (liftBlock b ub) = ub := by
        rw [← hbeq]
        exact clipLocal_liftBlock_self hw b ub
      rw [hclip_a, hclip_b,
          blockLabel_levelFixedPoint w hw r (subLabelCount w L),
          blockLabel_levelFixedPoint w hw r (subLabelCount w L)]
      have hiff := sublabelVal_sum_ge_iff w L hw2 ω.1 j (m := a.1) (hbeq ▸ b.2)
      have ha_eq : (⟨a.1, by omega⟩ : Fin (subBlockCount w L)) = a := Fin.ext rfl
      rw [ha_eq, ← hb_fin] at hiff
      by_cases hle : a.1 ≤ 4 * j.1 * w + 1
      · simp only [hle, hiff.mpr hle, ↓reduceIte]
      · have hnot : ¬ ((L + 1) * w + 1 ≤
            (sublabelVal w L ω.1 j a).1 + (sublabelVal w L ω.1 j b).1) :=
          fun hc => hle (hiff.mp hc)
        simp only [hle, hnot, ↓reduceIte]
    · simp only [hbeq, ↓reduceIte]

theorem levelMap_fixed_iff (w : ℕ) (hw2 : 2 ≤ w) :
    ∀ (r L : ℕ) (hw : 1 ≤ w) (ω : LevelSeed w r L) (j : Fin L)
      (P : Grid (gridWidth w r L) (2 * 3 ^ r)),
      levelMap w r L hw ω j P = P ↔ P = levelFixedPoint w r L hw ω j
  | 0, L, hw, P_seed, j, pt => base2DMap_fixed_iff w L hw P_seed j pt
  | r + 1, L, hw, ω, j, P => by
      have hN3 : 3 ≤ subBlockCount w L := subBlockCount_ge_three hw
      have hsw_lt : 4 * j.1 * w + 3 < subBlockCount w L := switchIdx_add_two_lt hw j
      constructor
      · intro hfix
        set r1 := targetBlock1 hw P
        set r2 := targetBlock2 hw P
        set r3 := targetBlock3 hw P
        set X := subCoord0 P
        set Y := subCoord1 P
        set Z := subCoord2 P
        set v1 := levelMap w r (subLabelCount w L) hw (ω.2 r1)
          (sublabelVal w L ω.1 j r1) (clipLocal hw r1.1 X)
        set v2 := levelMap w r (subLabelCount w L) hw (ω.2 r2)
          (sublabelVal w L ω.1 j r2) (clipLocal hw r2.1 Y)
        set v3 := levelMap w r (subLabelCount w L) hw (ω.2 r3)
          (sublabelVal w L ω.1 j r3) (clipLocal hw r3.1 Z)
        have hjoin : joinCoords (liftBlock r1 v1) (liftBlock r2 v2) (liftBlock r3 v3) = P := hfix
        have hX_lift : liftBlock r1 v1 = X := by
          have := congrArg subCoord0 hjoin
          simpa only [subCoord0_joinCoords] using this
        have hY_lift : liftBlock r2 v2 = Y := by
          have := congrArg subCoord1 hjoin
          simpa only [subCoord1_joinCoords] using this
        have hZ_lift : liftBlock r3 v3 = Z := by
          have := congrArg subCoord2 hjoin
          simpa only [subCoord2_joinCoords] using this
        have hv1_fix : levelMap w r (subLabelCount w L) hw (ω.2 r1)
            (sublabelVal w L ω.1 j r1) (clipLocal hw r1.1 X) = clipLocal hw r1.1 X := by
          change v1 = clipLocal hw r1.1 X
          rw [← hX_lift, clipLocal_liftBlock_self hw]
        have hv2_fix : levelMap w r (subLabelCount w L) hw (ω.2 r2)
            (sublabelVal w L ω.1 j r2) (clipLocal hw r2.1 Y) = clipLocal hw r2.1 Y := by
          change v2 = clipLocal hw r2.1 Y
          rw [← hY_lift, clipLocal_liftBlock_self hw]
        have hv3_fix : levelMap w r (subLabelCount w L) hw (ω.2 r3)
            (sublabelVal w L ω.1 j r3) (clipLocal hw r3.1 Z) = clipLocal hw r3.1 Z := by
          change v3 = clipLocal hw r3.1 Z
          rw [← hZ_lift, clipLocal_liftBlock_self hw]
        have hu1 : clipLocal hw r1.1 X = levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r1) (sublabelVal w L ω.1 j r1) :=
          (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ _).mp hv1_fix
        have hu2 : clipLocal hw r2.1 Y = levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r2) (sublabelVal w L ω.1 j r2) :=
          (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ _).mp hv2_fix
        have hu3 : clipLocal hw r3.1 Z = levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r3) (sublabelVal w L ω.1 j r3) :=
          (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ _).mp hv3_fix
        have hX_eq : X = liftBlock r1 (levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r1) (sublabelVal w L ω.1 j r1)) := by
          rw [← hX_lift]; congr 1; rw [← hu1]; exact hv1_fix
        have hY_eq : Y = liftBlock r2 (levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r2) (sublabelVal w L ω.1 j r2)) := by
          rw [← hY_lift]; congr 1; rw [← hu2]; exact hv2_fix
        have hZ_eq : Z = liftBlock r3 (levelFixedPoint w r (subLabelCount w L) hw
            (ω.2 r3) (sublabelVal w L ω.1 j r3)) := by
          rw [← hZ_lift]; congr 1; rw [← hu3]; exact hv3_fix
        set S := totalTriplingScore hw P
        have hS_le : S ≤ 3 * (subBlockCount w L - 1) := totalTriplingScore_le hw P
        have hS_def : S = pairScore hw X Y + pairScore hw X Z + pairScore hw Y Z := rfl
        rw [hX_eq, hY_eq, hZ_eq,
            pairScore_liftBlocks_fixed hw2 hw ω j r1 r2,
            pairScore_liftBlocks_fixed hw2 hw ω j r1 r3,
            pairScore_liftBlocks_fixed hw2 hw ω j r2 r3] at hS_def
        have hr1_val : r1.1 = (S - 1) / 3 := rfl
        have hr2_val : r2.1 = (S + 1) / 3 := rfl
        have hr3_val : r3.1 = min (subBlockCount w L - 1) ((S + 3) / 3) := rfl
        have hS_target : S = 3 * (4 * j.1 * w + 1) + 3 := by
          rw [hr1_val, hr2_val, hr3_val] at hS_def
          split_ifs at hS_def <;> omega
        have hr1_eq : r1 = ⟨4 * j.1 * w + 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hr1_val, hS_target]; omega)
        have hr2_eq : r2 = ⟨4 * j.1 * w + 2, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hr2_val, hS_target]; omega)
        have hr3_eq : r3 = ⟨4 * j.1 * w + 3, hsw_lt⟩ :=
          Fin.ext (by dsimp only; rw [hr3_val, hS_target]; omega)
        rw [← joinCoords_subCoords P]
        change joinCoords X Y Z = levelFixedPoint w (r + 1) L hw ω j
        rw [hX_eq, hY_eq, hZ_eq, hr1_eq, hr2_eq, hr3_eq]
        rfl
      · rintro rfl
        let q0 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 1, by omega⟩
        let q1 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 2, by omega⟩
        let q2 : Fin (subBlockCount w L) := ⟨4 * j.1 * w + 3, hsw_lt⟩
        let u0 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q0) (sublabelVal w L ω.1 j q0)
        let u1 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q1) (sublabelVal w L ω.1 j q1)
        let u2 := levelFixedPoint w r (subLabelCount w L) hw (ω.2 q2) (sublabelVal w L ω.1 j q2)
        let Pstar := joinCoords (liftBlock q0 u0) (liftBlock q1 u1) (liftBlock q2 u2)
        have hS_star : totalTriplingScore hw Pstar = 3 * (4 * j.1 * w + 1) + 3 := by
          dsimp only [totalTriplingScore, Pstar]
          rw [subCoord0_joinCoords, subCoord1_joinCoords, subCoord2_joinCoords,
              pairScore_liftBlocks_fixed hw2 hw ω j q0 q1,
              pairScore_liftBlocks_fixed hw2 hw ω j q0 q2,
              pairScore_liftBlocks_fixed hw2 hw ω j q1 q2]
          dsimp only [q0, q1, q2]
          split_ifs <;> omega
        have hr1_star : targetBlock1 hw Pstar = q0 :=
          Fin.ext (by dsimp only [targetBlock1, q0]; rw [hS_star]; omega)
        have hr2_star : targetBlock2 hw Pstar = q1 :=
          Fin.ext (by dsimp only [targetBlock2, q1]; rw [hS_star]; omega)
        have hr3_star : targetBlock3 hw Pstar = q2 :=
          Fin.ext (by dsimp only [targetBlock3, q2]; rw [hS_star]; omega)
        change levelMap w (r + 1) L hw ω j Pstar = Pstar
        dsimp only [levelMap]
        rw [hr1_star, hr2_star, hr3_star]
        dsimp only [Pstar]
        rw [subCoord0_joinCoords, subCoord1_joinCoords, subCoord2_joinCoords,
            clipLocal_liftBlock_self hw q0 u0,
            clipLocal_liftBlock_self hw q1 u1,
            clipLocal_liftBlock_self hw q2 u2,
            (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ u0).mpr rfl,
            (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ u1).mpr rfl,
            (levelMap_fixed_iff w hw2 r (subLabelCount w L) hw _ _ u2).mpr rfl]

theorem levelMap_isUniqueTarski (w r L : ℕ) (hw2 : 2 ≤ w) (hw : 1 ≤ w)
    (ω : LevelSeed w r L) (j : Fin L) :
    IsUniqueTarski (levelMap w r L hw ω j) :=
  ⟨levelMap_monotone w r L hw ω j,
   levelFixedPoint w r L hw ω j,
   (levelMap_fixed_iff w hw2 r L hw ω j _).mpr rfl,
   fun _ hx => (levelMap_fixed_iff w hw2 r L hw ω j _).mp hx⟩

/-! ## Multi-Copy `StepProg` Multiplexer and Recursive Expectation Compiler -/

lemma mul_add_mod_stripe {m a r : ℕ} (hr : r < m) :
    (a * m + r) % m = r := by
  rw [Nat.mul_comm a m, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

/-- Flattened coordinate index `(idx, c) ↦ idx * m + c` in `Fin (M * m)`. -/
def muxCoord {m M : ℕ} (idx : Fin M) (c : Fin m) : Fin (M * m) :=
  ⟨idx.1 * m + c.1, by
    have hi : idx.1 + 1 ≤ M := Nat.succ_le_of_lt idx.2
    have hmul : (idx.1 + 1) * m ≤ M * m := Nat.mul_le_mul_right m hi
    have hexp : (idx.1 + 1) * m = idx.1 * m + m := by ring
    have := c.2
    omega⟩

lemma muxCoord_div {m M : ℕ} (hm : 1 ≤ m) (idx : Fin M) (c : Fin m) :
    (muxCoord idx c).1 / m = idx.1 :=
  mul_add_div_stripe hm c.2

lemma muxCoord_mod {m M : ℕ} (idx : Fin M) (c : Fin m) :
    (muxCoord idx c).1 % m = c.1 :=
  mul_add_mod_stripe c.2

/-- Equivalence `(Fin M → Fin m → α) ≃ (Fin (M * m) → α)` (`1 ≤ m`). -/
def muxSeedEquiv {M m : ℕ} (hm : 1 ≤ m) (α : Type) :
    (Fin M → Fin m → α) ≃ (Fin (M * m) → α) where
  toFun fam mc :=
    fam ⟨mc.1 / m, Nat.div_lt_of_lt_mul (Nat.mul_comm M m ▸ mc.2)⟩
        ⟨mc.1 % m, Nat.mod_lt _ hm⟩
  invFun flat idx c := flat (muxCoord idx c)
  left_inv fam := by
    funext idx c
    dsimp only
    have h1 : (⟨(muxCoord idx c).1 / m,
        Nat.div_lt_of_lt_mul (Nat.mul_comm M m ▸ (muxCoord idx c).2)⟩ : Fin M) = idx :=
      Fin.ext (muxCoord_div hm idx c)
    have h2 : (⟨(muxCoord idx c).1 % m, Nat.mod_lt _ hm⟩ : Fin m) = c :=
      Fin.ext (muxCoord_mod idx c)
    rw [h1, h2]
  right_inv flat := by
    funext mc
    dsimp only
    congr 1
    apply Fin.ext
    dsimp only [muxCoord]
    have := Nat.div_add_mod mc.1 m
    linarith

/-- Multiplexed threshold lists over `Fin (M * m)` encoding `(copy_idx, t) ↦ copy_idx * stride + t`. -/
def muxThresholds (M stride : ℕ) {m : ℕ} (hm : 1 ≤ m) (thresholds : Fin m → List ℕ)
    (mc : Fin (M * m)) : List ℕ :=
  (thresholds ⟨mc.1 % m, Nat.mod_lt _ hm⟩).map (fun t => (mc.1 / m) * stride + t)

lemma muxThresholds_length (M stride : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (thresholds : Fin m → List ℕ) (mc : Fin (M * m)) :
    (muxThresholds M stride hm thresholds mc).length =
      (thresholds ⟨mc.1 % m, Nat.mod_lt _ hm⟩).length :=
  List.length_map _

/-- Lift a single-copy `StepProg` for copy `idx : Fin M` into the `M`-copy multiplexed `StepProg`. -/
def StepProg.liftMux {m W : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ} {R : Type}
    (M stride : ℕ) (idx : Fin M) :
    StepProg m W thresholds R → StepProg (M * m) W (muxThresholds M stride hm thresholds) R
  | .ret r => .ret r
  | .cmp c pivot ltB eqB gtB =>
      let mc := muxCoord idx c
      have hlen : (muxThresholds M stride hm thresholds mc).length = (thresholds c).length := by
        rw [muxThresholds_length]
        congr 2; ext; exact muxCoord_mod idx c
      .cmp mc pivot
        (ltB.liftMux hm M stride idx)
        (fun vals => (eqB (fun k => vals (k.cast hlen.symm))).liftMux hm M stride idx)
        (gtB.liftMux hm M stride idx)

lemma StepProg.liftMux_depthLe {m W : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ} {R : Type}
    (M stride : ℕ) (idx : Fin M) (s : StepProg m W thresholds R) :
    ∀ {d : ℕ}, s.DepthLe d → (s.liftMux hm M stride idx).DepthLe d := by
  induction s with
  | ret _ => intro _ _; trivial
  | cmp _ _ _ _ _ ihLt ihEq ihGt =>
      intro d hd
      cases d with
      | zero => cases hd
      | succ d' =>
          rcases hd with ⟨hLt, hEq, hGt⟩
          exact ⟨ihLt hLt, fun _ => ihEq _ (hEq _), ihGt hGt⟩

/-- Multiplexed threshold oracle `code ↦ lbl_pair (code / stride, code % stride)`. -/
def muxLbl {M : ℕ} (stride : ℕ) (lbl_pair : Fin M × ℕ → Bool) (code : ℕ) : Bool :=
  if h : code / stride < M then
    lbl_pair (⟨code / stride, h⟩, code % stride)
  else
    false

lemma StepProg.liftMux_eval {m W : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ} {R : Type}
    (M stride : ℕ) (hstride : 1 ≤ stride)
    (hthresh : ∀ (c : Fin m) (k : Fin (thresholds c).length), (thresholds c).get k < stride)
    (ω_fam : Fin M → Fin m → Fin W) (lbl_pair : Fin M × ℕ → Bool)
    (idx : Fin M) (s : StepProg m W thresholds R) :
    (s.liftMux hm M stride idx).eval (muxSeedEquiv hm (Fin W) ω_fam) (muxLbl stride lbl_pair) =
      s.eval (ω_fam idx) (fun t => lbl_pair (idx, t)) := by
  induction s with
  | ret _ => rfl
  | cmp c pivot ltB eqB gtB ihLt ihEq ihGt =>
      dsimp only [StepProg.liftMux, StepProg.eval]
      have hcoord : muxSeedEquiv hm (Fin W) ω_fam (muxCoord idx c) = ω_fam idx c := by
        exact congrFun (congrFun ((muxSeedEquiv hm (Fin W)).left_inv ω_fam) idx) c
      rw [hcoord]
      by_cases hlt : ω_fam idx c < pivot
      · simp only [hlt, ↓reduceIte]; exact ihLt
      · simp only [hlt, ↓reduceIte]
        by_cases heq : ω_fam idx c = pivot
        · simp only [heq, ↓reduceIte]
          rw [ihEq]
          congr 2
          funext k
          have hlist :
              muxThresholds M stride hm thresholds (muxCoord idx c) =
                (thresholds c).map (fun t => idx.1 * stride + t) := by
            dsimp only [muxThresholds]
            rw [muxCoord_div hm idx c]
            congr 2
            exact Fin.ext (muxCoord_mod idx c)
          have hget_any :
              ∀ {l : List ℕ} (hl : l = (thresholds c).map (fun t => idx.1 * stride + t))
                (hk : (thresholds c).length = l.length),
                l.get (k.cast hk) = idx.1 * stride + (thresholds c).get k := by
            rintro _ rfl hk
            simp
          rw [hget_any hlist]
          have ht_lt : (thresholds c).get k < stride := hthresh c k
          have hdiv : (idx.1 * stride + (thresholds c).get k) / stride = idx.1 :=
            mul_add_div_stripe hstride ht_lt
          have hmod : (idx.1 * stride + (thresholds c).get k) % stride = (thresholds c).get k :=
            mul_add_mod_stripe ht_lt
          have hlt_M : (idx.1 * stride + (thresholds c).get k) / stride < M := by
            rw [hdiv]; exact idx.2
          dsimp only [muxLbl]
          simp only [hlt_M, ↓reduceDIte]
          congr 1
          ext
          · exact hdiv
          · exact hmod
        · simp only [heq, ↓reduceIte]; exact ihGt

/-- Decode a multiplexed `OracleProg ℕ Bool Ans` into `OracleProg (Fin M × ℕ) Bool Ans`. -/
def decodeMuxProg {Ans : Type} (M stride : ℕ) :
    OracleProg ℕ Bool Ans → OracleProg (Fin M × ℕ) Bool Ans
  | .done ans => .done ans
  | .query code next =>
      if h : code / stride < M then
        .query (⟨code / stride, h⟩, code % stride) fun b => decodeMuxProg M stride (next b)
      else
        decodeMuxProg M stride (next false)

lemma decodeMuxProg_eval {Ans : Type} (M stride : ℕ)
    (P : OracleProg ℕ Bool Ans) (lbl_pair : Fin M × ℕ → Bool) :
    (decodeMuxProg M stride P).eval lbl_pair = P.eval (muxLbl stride lbl_pair) := by
  induction P with
  | done _ => rfl
  | query code next ih =>
      dsimp only [decodeMuxProg, muxLbl, OracleProg.eval]
      by_cases h : code / stride < M
      · simp only [h, ↓reduceDIte, OracleProg.eval]
        exact ih _
      · simp only [h, ↓reduceDIte]
        exact ih false

lemma decodeMuxProg_queriesUsed_le {Ans : Type} (M stride : ℕ)
    (P : OracleProg ℕ Bool Ans) (lbl_pair : Fin M × ℕ → Bool) :
    (decodeMuxProg M stride P).queriesUsed lbl_pair ≤ P.queriesUsed (muxLbl stride lbl_pair) := by
  induction P with
  | done _ => exact le_rfl
  | query code next ih =>
      dsimp only [decodeMuxProg, muxLbl, OracleProg.queriesUsed]
      by_cases h : code / stride < M
      · simp only [h, ↓reduceDIte, OracleProg.queriesUsed]
        exact Nat.add_le_add_left (ih _) 1
      · simp only [h, ↓reduceDIte]
        exact le_trans (ih false) (Nat.le_add_left _ 1)

/-- Compile a multi-copy `OracleProg (Fin M × Q) R Ans` given a single-copy `StepProg` simulator. -/
def compileFamilyStep {m : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ}
    {Q R Ans : Type} (b M stride : ℕ)
    (stepSim : Q → StepProg m (4 ^ b) thresholds R)
    (ω_fam : Fin M → Fin m → Fin (4 ^ b))
    (prog : OracleProg (Fin M × Q) R Ans) :
    OracleProg (Fin M × ℕ) Bool Ans :=
  decodeMuxProg M stride
    (compileProg
      (fun mq : Fin M × Q => (stepSim mq.2).liftMux hm M stride mq.1)
      (muxSeedEquiv hm (Fin (4 ^ b)) ω_fam)
      prog)

lemma compileFamilyStep_eval {m : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ}
    {Q R Ans : Type} (b M stride : ℕ) (hstride : 1 ≤ stride)
    (hthresh : ∀ (c : Fin m) (k : Fin (thresholds c).length), (thresholds c).get k < stride)
    (stepSim : Q → StepProg m (4 ^ b) thresholds R)
    (ω_fam : Fin M → Fin m → Fin (4 ^ b))
    (lbl_pair : Fin M × ℕ → Bool)
    (prog : OracleProg (Fin M × Q) R Ans) :
    (compileFamilyStep hm b M stride stepSim ω_fam prog).eval lbl_pair =
      prog.eval (fun mq => (stepSim mq.2).eval (ω_fam mq.1) (fun t => lbl_pair (mq.1, t))) := by
  dsimp only [compileFamilyStep]
  rw [decodeMuxProg_eval, compileProg_eval]
  congr 1
  funext mq
  exact StepProg.liftMux_eval hm M stride hstride hthresh ω_fam lbl_pair mq.1 (stepSim mq.2)

lemma compileFamilyStep_queriesUsed_sum_le {m : ℕ} (hm : 1 ≤ m) {thresholds : Fin m → List ℕ}
    {Q R Ans : Type} (b K C_cmp M stride : ℕ) (hstride : 1 ≤ stride)
    (stepSim : Q → StepProg m (4 ^ b) thresholds R)
    (hK : ∀ c : Fin m, (thresholds c).length ≤ K)
    (hdepth : ∀ q : Q, (stepSim q).DepthLe C_cmp)
    (hthresh : ∀ (c : Fin m) (k : Fin (thresholds c).length), (thresholds c).get k < stride)
    (lbl_pair : Fin M × ℕ → Bool)
    (prog : OracleProg (Fin M × Q) R Ans) :
    b * (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
          (compileFamilyStep hm b M stride stepSim ω_fam prog).queriesUsed lbl_pair) ≤
      (2 * K * C_cmp) *
        (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
          prog.queriesUsed
            (fun mq => (stepSim mq.2).eval (ω_fam mq.1) (fun t => lbl_pair (mq.1, t)))) := by
  have hK_mux : ∀ mc : Fin (M * m), (muxThresholds M stride hm thresholds mc).length ≤ K := by
    intro mc
    rw [muxThresholds_length]
    exact hK _
  have hdepth_mux :
      ∀ mq : Fin M × Q, ((stepSim mq.2).liftMux hm M stride mq.1).DepthLe C_cmp :=
    fun mq => StepProg.liftMux_depthLe hm M stride mq.1 (stepSim mq.2) (hdepth mq.2)
  have hcore := compileProg_queriesUsed_sum_le b K C_cmp
    (fun mq : Fin M × Q => (stepSim mq.2).liftMux hm M stride mq.1)
    hK_mux hdepth_mux (muxLbl stride lbl_pair) prog
  calc
    b * (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
          (compileFamilyStep hm b M stride stepSim ω_fam prog).queriesUsed lbl_pair)
        ≤ b * (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
                (compileProg
                  (fun mq : Fin M × Q => (stepSim mq.2).liftMux hm M stride mq.1)
                  (muxSeedEquiv hm (Fin (4 ^ b)) ω_fam)
                  prog).queriesUsed (muxLbl stride lbl_pair)) := by
          refine Nat.mul_le_mul_left b (Finset.sum_le_sum fun ω_fam _ => ?_)
          exact decodeMuxProg_queriesUsed_le M stride _ lbl_pair
    _ = b * (∑ flat : Fin (M * m) → Fin (4 ^ b),
              (compileProg
                (fun mq : Fin M × Q => (stepSim mq.2).liftMux hm M stride mq.1)
                flat prog).queriesUsed (muxLbl stride lbl_pair)) := by
          congr 1
          exact Equiv.sum_comp (muxSeedEquiv hm (Fin (4 ^ b)))
            (fun flat => (compileProg
              (fun mq : Fin M × Q => (stepSim mq.2).liftMux hm M stride mq.1)
              flat prog).queriesUsed (muxLbl stride lbl_pair))
    _ ≤ (2 * K * C_cmp) *
          (∑ flat : Fin (M * m) → Fin (4 ^ b),
            prog.queriesUsed
              (fun mq => ((stepSim mq.2).liftMux hm M stride mq.1).eval
                flat (muxLbl stride lbl_pair))) := hcore
    _ = (2 * K * C_cmp) *
          (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
            prog.queriesUsed
              (fun mq => ((stepSim mq.2).liftMux hm M stride mq.1).eval
                (muxSeedEquiv hm (Fin (4 ^ b)) ω_fam) (muxLbl stride lbl_pair))) := by
          congr 1
          exact (Equiv.sum_comp (muxSeedEquiv hm (Fin (4 ^ b)))
            (fun flat => prog.queriesUsed
              (fun mq => ((stepSim mq.2).liftMux hm M stride mq.1).eval
                flat (muxLbl stride lbl_pair)))).symm
    _ = (2 * K * C_cmp) *
          (∑ ω_fam : Fin M → Fin m → Fin (4 ^ b),
            prog.queriesUsed
              (fun mq => (stepSim mq.2).eval (ω_fam mq.1) (fun t => lbl_pair (mq.1, t)))) := by
          congr 1
          refine Finset.sum_congr rfl fun ω_fam _ => ?_
          congr 1
          funext mq
          exact StepProg.liftMux_eval hm M stride hstride hthresh ω_fam lbl_pair mq.1 (stepSim mq.2)

/-! ## Recursive Multi-Instance `compileLevelFamily` and Top-Level Deterministic Tradeoff -/

lemma base2DThresholds_get_lt (L : ℕ) (c : Fin (L + 1))
    (k : Fin (base2DThresholds L c).length) :
    (base2DThresholds L c).get k < L + 2 := by
  rw [List.get_eq_getElem]
  have hk : k.1 < 1 := by
    have := k.2; simpa [base2DThresholds] using this
  have hk0 : k.1 = 0 := by omega
  simp only [base2DThresholds, hk0, List.getElem_cons_zero]
  have := c.2
  omega

lemma sublabelThresholds_get_lt (L : ℕ) (c : Fin (2 * L + 1))
    (k : Fin (sublabelThresholds L c).length) :
    (sublabelThresholds L c).get k < L + 2 := by
  rw [List.get_eq_getElem]
  have hlen := sublabelThresholds_length L c
  have hk : k.1 < 2 := by have := k.2; omega
  have hc := c.2
  dsimp only [sublabelThresholds]
  rcases (by omega : k.1 = 0 ∨ k.1 = 1) with h0 | h1
  · split_ifs <;> simp [h0] <;> omega
  · split_ifs <;> simp [h1] <;> omega

/-- Map a post-processing function over the output of a `StepProg`. -/
def StepProg.map {m W : ℕ} {thresholds : Fin m → List ℕ} {R₁ R₂ : Type} (f : R₁ → R₂) :
    StepProg m W thresholds R₁ → StepProg m W thresholds R₂
  | .ret r => .ret (f r)
  | .cmp c pivot ltB eqB gtB =>
      .cmp c pivot (ltB.map f) (fun vals => (eqB vals).map f) (gtB.map f)

lemma StepProg.map_depthLe {m W : ℕ} {thresholds : Fin m → List ℕ} {R₁ R₂ : Type}
    (f : R₁ → R₂) (s : StepProg m W thresholds R₁) :
    ∀ {d : ℕ}, s.DepthLe d → (s.map f).DepthLe d := by
  induction s with
  | ret _ => intro _ _; trivial
  | cmp _ _ _ _ _ ihLt ihEq ihGt =>
      intro d hd
      cases d with
      | zero => cases hd
      | succ d' =>
          rcases hd with ⟨hLt, hEq, hGt⟩
          exact ⟨ihLt hLt, fun _ => ihEq _ (hEq _), ihGt hGt⟩

lemma StepProg.map_eval {m W : ℕ} {thresholds : Fin m → List ℕ} {R₁ R₂ : Type}
    (f : R₁ → R₂) (s : StepProg m W thresholds R₁)
    (ω : Fin m → Fin W) (lbl : ℕ → Bool) :
    (s.map f).eval ω lbl = f (s.eval ω lbl) := by
  induction s with
  | ret _ => rfl
  | cmp c pivot ltB eqB gtB ihLt ihEq ihGt =>
      dsimp only [StepProg.map, StepProg.eval]
      by_cases hlt : ω c < pivot
      · simp only [hlt, ↓reduceIte]; exact ihLt
      · simp only [hlt, ↓reduceIte]
        by_cases heq : ω c = pivot
        · simp only [heq, ↓reduceIte]; exact ihEq _
        · simp only [heq, ↓reduceIte]; exact ihGt

/-- Hit-gated `StepProg` answering `labelOracle (sublabelVal w L ω j q.1).1 q.2 = decide (q.2 ≤ sublabelVal)`. -/
def sublabelLabelStep (w L : ℕ) (hw : 1 ≤ w)
    (q : Fin (subBlockCount w L) × ℕ) :
    StepProg (2 * L + 1) w (sublabelThresholds L) Bool :=
  if q.2 = 0 then
    .ret true
  else
    (sublabelStep w L hw (q.1, q.2 - 1)).map Bool.not

lemma sublabelLabelStep_depthLe (w L : ℕ) (hw : 1 ≤ w)
    (q : Fin (subBlockCount w L) × ℕ) :
    (sublabelLabelStep w L hw q).DepthLe 2 := by
  unfold sublabelLabelStep
  split_ifs
  · trivial
  · exact StepProg.map_depthLe Bool.not _ (sublabelStep_depthLe w L hw _)

lemma sublabelLabelStep_eval (w L : ℕ) (hw2 : 2 ≤ w) (hw : 1 ≤ w)
    (ω : SublabelSeed w L) (j : Fin L) (q : Fin (subBlockCount w L) × ℕ) :
    (sublabelLabelStep w L hw q).eval ω (labelOracle j.1) =
      labelOracle (sublabelVal w L ω j q.1).1 q.2 := by
  unfold sublabelLabelStep
  by_cases h0 : q.2 = 0
  · simp [h0, StepProg.eval, labelOracle]
  · simp only [h0, ↓reduceIte, StepProg.map_eval, sublabelStep_eval w L hw2 ω j]
    dsimp only [labelOracle]
    by_cases hle : (sublabelVal w L ω j q.1).1 ≤ q.2 - 1
    · have hnot : ¬ (q.2 ≤ (sublabelVal w L ω j q.1).1) := by omega
      simp [hle, hnot]
    · have hyes : q.2 ≤ (sublabelVal w L ω j q.1).1 := by omega
      simp [hle, hyes]

/-- Rename queries in an `OracleProg` via `f : Q₁ → Q₂`. -/
def OracleProg.mapQuery {Q₁ Q₂ R Ans : Type} (f : Q₁ → Q₂) :
    OracleProg Q₁ R Ans → OracleProg Q₂ R Ans
  | .done ans => .done ans
  | .query q next => .query (f q) fun r => (next r).mapQuery f

lemma OracleProg.mapQuery_eval {Q₁ Q₂ R Ans : Type} (f : Q₁ → Q₂)
    (P : OracleProg Q₁ R Ans) (O : Q₂ → R) :
    (P.mapQuery f).eval O = P.eval (fun q => O (f q)) := by
  induction P with
  | done _ => rfl
  | query q next ih => exact ih (O (f q))

lemma OracleProg.mapQuery_queriesUsed {Q₁ Q₂ R Ans : Type} (f : Q₁ → Q₂)
    (P : OracleProg Q₁ R Ans) (O : Q₂ → R) :
    (P.mapQuery f).queriesUsed O = P.queriesUsed (fun q => O (f q)) := by
  induction P with
  | done _ => rfl
  | query q next ih =>
      dsimp only [OracleProg.mapQuery, OracleProg.queriesUsed]
      rw [ih (O (f q))]

/-- Unroll an `M`-copy level-`(r + 1)` grid query program into an `(M * subBlockCount w L)`-copy
level-`r` grid query program making `3` sub-queries per outer query. -/
def unrollTriplingFamily {w r L M : ℕ} {Ans : Type} (hw : 1 ≤ w) :
    OracleProg (Fin M × Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1)))
      (Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) Ans →
    OracleProg (Fin (M * subBlockCount w L) ×
        Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r))
      (Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) Ans
  | .done ans => .done ans
  | .query (idx, P) next =>
      let r1 := targetBlock1 hw P
      let r2 := targetBlock2 hw P
      let r3 := targetBlock3 hw P
      .query (muxCoord idx r1, clipLocal hw r1.1 (subCoord0 P)) fun v1 =>
      .query (muxCoord idx r2, clipLocal hw r2.1 (subCoord1 P)) fun v2 =>
      .query (muxCoord idx r3, clipLocal hw r3.1 (subCoord2 P)) fun v3 =>
        unrollTriplingFamily hw
          (next (joinCoords (liftBlock r1 v1) (liftBlock r2 v2) (liftBlock r3 v3)))

/-- Assembled `M`-copy level-`(r + 1)` oracle induced by an `(M * subBlockCount w L)`-copy
level-`r` oracle. -/
def assembleFamilyOracle {w r L M : ℕ} (hw : 1 ≤ w)
    (O_sub : Fin (M * subBlockCount w L) ×
        Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r) →
      Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    Fin M × Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1)) →
      Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))
  | (idx, P) =>
      let r1 := targetBlock1 hw P
      let r2 := targetBlock2 hw P
      let r3 := targetBlock3 hw P
      joinCoords
        (liftBlock r1 (O_sub (muxCoord idx r1, clipLocal hw r1.1 (subCoord0 P))))
        (liftBlock r2 (O_sub (muxCoord idx r2, clipLocal hw r2.1 (subCoord1 P))))
        (liftBlock r3 (O_sub (muxCoord idx r3, clipLocal hw r3.1 (subCoord2 P))))

lemma unrollTriplingFamily_eval {w r L M : ℕ} {Ans : Type} (hw : 1 ≤ w)
    (prog : OracleProg (Fin M × Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1)))
      (Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) Ans)
    (O_sub : Fin (M * subBlockCount w L) ×
        Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r) →
      Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    (unrollTriplingFamily hw prog).eval O_sub =
      prog.eval (assembleFamilyOracle hw O_sub) := by
  induction prog with
  | done _ => rfl
  | query mq next ih =>
      rcases mq with ⟨idx, P⟩
      exact ih _

lemma unrollTriplingFamily_queriesUsed {w r L M : ℕ} {Ans : Type} (hw : 1 ≤ w)
    (prog : OracleProg (Fin M × Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1)))
      (Grid (gridWidth w (r + 1) L) (2 * 3 ^ (r + 1))) Ans)
    (O_sub : Fin (M * subBlockCount w L) ×
        Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r) →
      Grid (gridWidth w r (subLabelCount w L)) (2 * 3 ^ r)) :
    (unrollTriplingFamily hw prog).queriesUsed O_sub =
      3 * prog.queriesUsed (assembleFamilyOracle hw O_sub) := by
  induction prog with
  | done _ => rfl
  | query mq next ih =>
      rcases mq with ⟨idx, P⟩
      dsimp only [unrollTriplingFamily, assembleFamilyOracle, OracleProg.queriesUsed]
      rw [ih]
      ring

/-- Equivalence splitting an `M`-copy level-`(r + 1)` seed family into `M` sublabel seeds and
`M * subBlockCount w L` level-`r` sub-block seeds. -/
def levelSeedFamilyEquiv (w r L M : ℕ) :
    (Fin M → LevelSeed w (r + 1) L) ≃
      (Fin M → SublabelSeed w L) ×
        (Fin (M * subBlockCount w L) → LevelSeed w r (subLabelCount w L)) where
  toFun ω :=
    (fun idx => (ω idx).1,
     muxSeedEquiv (subBlockCount_pos w L) (LevelSeed w r (subLabelCount w L))
       (fun idx => (ω idx).2))
  invFun p idx :=
    (p.1 idx,
     (muxSeedEquiv (subBlockCount_pos w L) (LevelSeed w r (subLabelCount w L))).symm p.2 idx)
  left_inv ω := by
    funext idx
    dsimp only
    exact Prod.ext rfl
      (congrFun ((muxSeedEquiv (subBlockCount_pos w L)
        (LevelSeed w r (subLabelCount w L))).left_inv (fun i => (ω i).2)) idx)
  right_inv p := by
    rcases p with ⟨ω_sub, ω_blk⟩
    dsimp only
    exact Prod.ext rfl
      ((muxSeedEquiv (subBlockCount_pos w L)
        (LevelSeed w r (subLabelCount w L))).right_inv ω_blk)

/-- Recursive multi-instance compiler from `M` copies of `Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)`
to `M` copies of threshold queries `OracleProg (Fin M × ℕ) Bool Ans`. -/
def compileLevelFamily {Ans : Type} (b : ℕ) :
    ∀ (r L M : ℕ),
      (Fin M → LevelSeed (4 ^ b) r L) →
      OracleProg (Fin M × Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
        (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans →
      OracleProg (Fin M × ℕ) Bool Ans
  | 0, L, M, ω, prog =>
      compileFamilyStep (Nat.succ_pos L) b M (L + 2)
        (base2DStep (4 ^ b) L (Nat.one_le_pow b 4 (by decide)))
        ω prog
  | r + 1, L, M, ω, prog =>
      let hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
      let N := subBlockCount (4 ^ b) L
      let L' := subLabelCount (4 ^ b) L
      let p := levelSeedFamilyEquiv (4 ^ b) r L M ω
      let prog3 := unrollTriplingFamily hw prog
      let prog_sub := compileLevelFamily b r L' (M * N) p.2 prog3
      let prog_sub' : OracleProg (Fin M × (Fin N × ℕ)) Bool Ans :=
        prog_sub.mapQuery fun mbt =>
          (⟨mbt.1.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mbt.1.2)⟩,
           (⟨mbt.1.1 % N, Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩, mbt.2))
      compileFamilyStep (by omega : 1 ≤ 2 * L + 1) b M (L + 2)
        (sublabelLabelStep (4 ^ b) L hw) p.1 prog_sub'

theorem compileLevelFamily_eval {Ans : Type} (b : ℕ) (hb : 1 ≤ b) :
    ∀ (r L M : ℕ) (ω : Fin M → LevelSeed (4 ^ b) r L) (j_fam : Fin M → Fin L)
      (prog : OracleProg (Fin M × Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
        (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans),
      (compileLevelFamily b r L M ω prog).eval
          (fun it => labelOracle (j_fam it.1).1 it.2) =
        prog.eval (fun mq =>
          levelMap (4 ^ b) r L (Nat.one_le_pow b 4 (by decide))
            (ω mq.1) (j_fam mq.1) mq.2)
  | 0, L, M, ω, j_fam, prog => by
      dsimp only [compileLevelFamily]
      rw [compileFamilyStep_eval (Nat.succ_pos L) b M (L + 2) (by omega)
            (base2DThresholds_get_lt L)]
      congr 1
      funext mq
      exact base2DStep_eval (4 ^ b) L (Nat.one_le_pow b 4 (by decide))
        (ω mq.1) (j_fam mq.1) mq.2
  | r + 1, L, M, ω, j_fam, prog => by
      have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
      have hw2 : 2 ≤ 4 ^ b :=
        le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
      let N := subBlockCount (4 ^ b) L
      let L' := subLabelCount (4 ^ b) L
      dsimp only [compileLevelFamily]
      rw [compileFamilyStep_eval (by omega : 1 ≤ 2 * L + 1) b M (L + 2) (by omega)
            (sublabelThresholds_get_lt L)]
      rw [OracleProg.mapQuery_eval]
      let j'_fam : Fin (M * N) → Fin L' := fun mb =>
        sublabelVal (4 ^ b) L
          ((ω ⟨mb.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mb.2)⟩).1)
          (j_fam ⟨mb.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mb.2)⟩)
          ⟨mb.1 % N, Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩
      have horacle_eq :
          (fun mbt : Fin (M * N) × ℕ =>
            (sublabelLabelStep (4 ^ b) L hw
              (⟨mbt.1.1 % N, Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩, mbt.2)).eval
              ((levelSeedFamilyEquiv (4 ^ b) r L M ω).1
                ⟨mbt.1.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mbt.1.2)⟩)
              (fun t => labelOracle
                (j_fam ⟨mbt.1.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mbt.1.2)⟩).1 t)) =
          (fun mbt : Fin (M * N) × ℕ => labelOracle (j'_fam mbt.1).1 mbt.2) := by
        funext mbt
        exact sublabelLabelStep_eval (4 ^ b) L hw2 hw _ _ _
      rw [horacle_eq, compileLevelFamily_eval b hb r L' (M * N) _ j'_fam,
          unrollTriplingFamily_eval hw]
      congr 1
      funext mq
      rcases mq with ⟨idx, P⟩
      dsimp only [assembleFamilyOracle, levelMap, j'_fam, L', N]
      have hdiv_mod : ∀ a : Fin (subBlockCount (4 ^ b) L),
          (⟨(muxCoord idx a).1 / subBlockCount (4 ^ b) L,
              Nat.div_lt_of_lt_mul (Nat.mul_comm M _ ▸ (muxCoord idx a).2)⟩ : Fin M) = idx ∧
          (⟨(muxCoord idx a).1 % subBlockCount (4 ^ b) L,
              Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩ : Fin (subBlockCount (4 ^ b) L)) = a :=
        fun a => ⟨Fin.ext (muxCoord_div (subBlockCount_pos (4 ^ b) L) idx a),
                  Fin.ext (muxCoord_mod idx a)⟩
      have hseed : ∀ a : Fin (subBlockCount (4 ^ b) L),
          (levelSeedFamilyEquiv (4 ^ b) r L M ω).2 (muxCoord idx a) = (ω idx).2 a :=
        fun a => congrFun (congrFun ((muxSeedEquiv (subBlockCount_pos (4 ^ b) L)
          (LevelSeed (4 ^ b) r (subLabelCount (4 ^ b) L))).left_inv (fun i => (ω i).2)) idx) a
      rcases hdiv_mod (targetBlock1 hw P) with ⟨hd1, hm1⟩
      rcases hdiv_mod (targetBlock2 hw P) with ⟨hd2, hm2⟩
      rcases hdiv_mod (targetBlock3 hw P) with ⟨hd3, hm3⟩
      rw [hseed (targetBlock1 hw P), hseed (targetBlock2 hw P), hseed (targetBlock3 hw P)]
      simp only [hd1, hm1, hd2, hm2, hd3, hm3]

theorem compileLevelFamily_queriesUsed_sum_le {Ans : Type} (b : ℕ) (hb : 1 ≤ b) :
    ∀ (r L M : ℕ) (j_fam : Fin M → Fin L)
      (prog : OracleProg (Fin M × Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
        (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans),
      b ^ (r + 1) *
          (∑ ω : Fin M → LevelSeed (4 ^ b) r L,
            (compileLevelFamily b r L M ω prog).queriesUsed
              (fun it => labelOracle (j_fam it.1).1 it.2)) ≤
        (8 * 24 ^ r) *
          (∑ ω : Fin M → LevelSeed (4 ^ b) r L,
            prog.queriesUsed (fun mq =>
              levelMap (4 ^ b) r L (Nat.one_le_pow b 4 (by decide))
                (ω mq.1) (j_fam mq.1) mq.2))
  | 0, L, M, j_fam, prog => by
      have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
      dsimp only [compileLevelFamily]
      have h := compileFamilyStep_queriesUsed_sum_le (Nat.succ_pos L)
        b 1 4 M (L + 2) (by omega)
        (base2DStep (4 ^ b) L hw)
        (fun _ => le_rfl)
        (base2DStep_depthLe (4 ^ b) L hw)
        (base2DThresholds_get_lt L)
        (fun it => labelOracle (j_fam it.1).1 it.2) prog
      calc
        b ^ (0 + 1) *
            (∑ ω : Fin M → LevelSeed (4 ^ b) 0 L,
              (compileFamilyStep (Nat.succ_pos L) b M (L + 2)
                (base2DStep (4 ^ b) L hw) ω prog).queriesUsed
                (fun it => labelOracle (j_fam it.1).1 it.2))
            = b *
              (∑ ω : Fin M → Fin (L + 1) → Fin (4 ^ b),
                (compileFamilyStep (Nat.succ_pos L) b M (L + 2)
                  (base2DStep (4 ^ b) L hw) ω prog).queriesUsed
                  (fun it => labelOracle (j_fam it.1).1 it.2)) := by
              rw [pow_one]
        _ ≤ (2 * 1 * 4) *
              (∑ ω : Fin M → Fin (L + 1) → Fin (4 ^ b),
                prog.queriesUsed (fun mq =>
                  (base2DStep (4 ^ b) L hw mq.2).eval (ω mq.1)
                    (fun t => labelOracle (j_fam (mq.1, t).1).1 (mq.1, t).2))) := h
        _ = (8 * 24 ^ 0) *
              (∑ ω : Fin M → LevelSeed (4 ^ b) 0 L,
                prog.queriesUsed (fun mq =>
                  levelMap (4 ^ b) 0 L hw (ω mq.1) (j_fam mq.1) mq.2)) := by
              change 8 * _ = 8 * _
              congr 1
              refine Finset.sum_congr rfl fun ω _ => ?_
              congr 1; funext mq
              exact base2DStep_eval (4 ^ b) L hw (ω mq.1) (j_fam mq.1) mq.2
  | r + 1, L, M, j_fam, prog => by
      have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
      have hw2 : 2 ≤ 4 ^ b :=
        le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
      let N := subBlockCount (4 ^ b) L
      let L' := subLabelCount (4 ^ b) L
      let e := levelSeedFamilyEquiv (4 ^ b) r L M
      let prog3 := unrollTriplingFamily hw prog
      let mkSub' : (Fin (M * N) → LevelSeed (4 ^ b) r L') →
          OracleProg (Fin M × (Fin N × ℕ)) Bool Ans :=
        fun ω_blk =>
          (compileLevelFamily b r L' (M * N) ω_blk prog3).mapQuery fun mbt =>
            (⟨mbt.1.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mbt.1.2)⟩,
             (⟨mbt.1.1 % N, Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩, mbt.2))
      let mkJ' := fun (ω_sub : Fin M → SublabelSeed (4 ^ b) L) (mb : Fin (M * N)) =>
        sublabelVal (4 ^ b) L
          (ω_sub ⟨mb.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mb.2)⟩)
          (j_fam ⟨mb.1 / N, Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ mb.2)⟩)
          ⟨mb.1 % N, Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩
      have hlhs_equiv :
          (∑ ω : Fin M → LevelSeed (4 ^ b) (r + 1) L,
            (compileLevelFamily b (r + 1) L M ω prog).queriesUsed
              (fun it => labelOracle (j_fam it.1).1 it.2)) =
          (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
            ∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
              (compileFamilyStep (by omega : 1 ≤ 2 * L + 1) b M (L + 2)
                (sublabelLabelStep (4 ^ b) L hw) ω_sub (mkSub' ω_blk)).queriesUsed
                (fun it => labelOracle (j_fam it.1).1 it.2)) := by
        calc
          _ = ∑ p : (Fin M → SublabelSeed (4 ^ b) L) ×
                (Fin (M * N) → LevelSeed (4 ^ b) r L'),
                (compileFamilyStep (by omega : 1 ≤ 2 * L + 1) b M (L + 2)
                  (sublabelLabelStep (4 ^ b) L hw) p.1 (mkSub' p.2)).queriesUsed
                  (fun it => labelOracle (j_fam it.1).1 it.2) :=
              Equiv.sum_comp e _
          _ = _ := Fintype.sum_prod_type_right _
      have hstep_sub : ∀ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
          b * (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                (compileFamilyStep (by omega : 1 ≤ 2 * L + 1) b M (L + 2)
                  (sublabelLabelStep (4 ^ b) L hw) ω_sub (mkSub' ω_blk)).queriesUsed
                  (fun it => labelOracle (j_fam it.1).1 it.2)) ≤
            8 * (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                  (compileLevelFamily b r L' (M * N) ω_blk prog3).queriesUsed
                    (fun mbt => labelOracle (mkJ' ω_sub mbt.1).1 mbt.2)) := by
        intro ω_blk
        have h1 := compileFamilyStep_queriesUsed_sum_le (by omega : 1 ≤ 2 * L + 1)
          b 2 2 M (L + 2) (by omega)
          (sublabelLabelStep (4 ^ b) L hw)
          (sublabelThresholds_length_le L)
          (sublabelLabelStep_depthLe (4 ^ b) L hw)
          (sublabelThresholds_get_lt L)
          (fun it => labelOracle (j_fam it.1).1 it.2)
          (mkSub' ω_blk)
        have h2 :
            (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
              (mkSub' ω_blk).queriesUsed (fun mq =>
                (sublabelLabelStep (4 ^ b) L hw mq.2).eval (ω_sub mq.1)
                  (fun t => labelOracle (j_fam mq.1).1 t))) =
            (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
              (compileLevelFamily b r L' (M * N) ω_blk prog3).queriesUsed
                (fun mbt => labelOracle (mkJ' ω_sub mbt.1).1 mbt.2)) := by
          refine Finset.sum_congr rfl fun ω_sub _ => ?_
          dsimp only [mkSub']
          rw [OracleProg.mapQuery_queriesUsed]
          congr 1; funext mbt
          exact sublabelLabelStep_eval (4 ^ b) L hw2 hw _ _ _
        dsimp only at h1
        rw [h2] at h1
        exact h1
      have hstep_blk : ∀ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
          b ^ (r + 1) *
            (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
              (compileLevelFamily b r L' (M * N) ω_blk prog3).queriesUsed
                (fun mbt => labelOracle (mkJ' ω_sub mbt.1).1 mbt.2)) ≤
          (3 * 8 * 24 ^ r) *
            (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
              prog.queriesUsed (fun mq =>
                levelMap (4 ^ b) (r + 1) L hw (e.symm (ω_sub, ω_blk) mq.1) (j_fam mq.1) mq.2)) := by
        intro ω_sub
        have hih := compileLevelFamily_queriesUsed_sum_le b hb r L' (M * N) (mkJ' ω_sub) prog3
        have hrhs_eq :
            (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
              prog3.queriesUsed (fun mq =>
                levelMap (4 ^ b) r L' hw (ω_blk mq.1) (mkJ' ω_sub mq.1) mq.2)) =
            3 * (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
              prog.queriesUsed (fun mq =>
                levelMap (4 ^ b) (r + 1) L hw (e.symm (ω_sub, ω_blk) mq.1) (j_fam mq.1) mq.2)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω_blk _ => ?_
          dsimp only [prog3]
          rw [unrollTriplingFamily_queriesUsed hw]
          congr 2; funext mq
          rcases mq with ⟨idx, P⟩
          dsimp only [assembleFamilyOracle, levelMap, e, levelSeedFamilyEquiv, mkJ']
          have hdiv_mod : ∀ a : Fin N,
              (⟨(muxCoord idx a).1 / N,
                  Nat.div_lt_of_lt_mul (Nat.mul_comm M N ▸ (muxCoord idx a).2)⟩ : Fin M) = idx ∧
              (⟨(muxCoord idx a).1 % N,
                  Nat.mod_lt _ (subBlockCount_pos (4 ^ b) L)⟩ : Fin N) = a :=
            fun a => ⟨Fin.ext (muxCoord_div (subBlockCount_pos (4 ^ b) L) idx a),
                      Fin.ext (muxCoord_mod idx a)⟩
          rcases hdiv_mod (targetBlock1 hw P) with ⟨hd1, hm1⟩
          rcases hdiv_mod (targetBlock2 hw P) with ⟨hd2, hm2⟩
          rcases hdiv_mod (targetBlock3 hw P) with ⟨hd3, hm3⟩
          simp only [hd1, hm1, hd2, hm2, hd3, hm3]
          rfl
        rw [hrhs_eq] at hih
        calc
          b ^ (r + 1) * _
              ≤ (8 * 24 ^ r) * (3 * _) := hih
          _ = (3 * 8 * 24 ^ r) * _ := by ring
      have hrhs_equiv :
          (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
            ∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
              prog.queriesUsed (fun mq =>
                levelMap (4 ^ b) (r + 1) L hw (e.symm (ω_sub, ω_blk) mq.1) (j_fam mq.1) mq.2)) =
          (∑ ω : Fin M → LevelSeed (4 ^ b) (r + 1) L,
            prog.queriesUsed (fun mq =>
              levelMap (4 ^ b) (r + 1) L hw (ω mq.1) (j_fam mq.1) mq.2)) := by
        calc
          _ = ∑ p : (Fin M → SublabelSeed (4 ^ b) L) ×
                (Fin (M * N) → LevelSeed (4 ^ b) r L'),
                prog.queriesUsed (fun mq =>
                  levelMap (4 ^ b) (r + 1) L hw (e.symm p mq.1) (j_fam mq.1) mq.2) :=
              (Fintype.sum_prod_type _).symm
          _ = _ := Equiv.sum_comp e.symm
              (fun ω => prog.queriesUsed (fun mq =>
                levelMap (4 ^ b) (r + 1) L hw (ω mq.1) (j_fam mq.1) mq.2))
      calc
        b ^ (r + 1 + 1) *
            (∑ ω : Fin M → LevelSeed (4 ^ b) (r + 1) L,
              (compileLevelFamily b (r + 1) L M ω prog).queriesUsed
                (fun it => labelOracle (j_fam it.1).1 it.2))
            = b ^ (r + 1) *
                (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
                  b * (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                        (compileFamilyStep (by omega : 1 ≤ 2 * L + 1) b M (L + 2)
                          (sublabelLabelStep (4 ^ b) L hw) ω_sub (mkSub' ω_blk)).queriesUsed
                          (fun it => labelOracle (j_fam it.1).1 it.2))) := by
              rw [hlhs_equiv, ← Finset.mul_sum, pow_succ]
              ring
        _ ≤ b ^ (r + 1) *
              (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
                8 * (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                      (compileLevelFamily b r L' (M * N) ω_blk prog3).queriesUsed
                        (fun mbt => labelOracle (mkJ' ω_sub mbt.1).1 mbt.2))) :=
              Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ω_blk _ => hstep_sub ω_blk)
        _ = 8 *
              (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                b ^ (r + 1) *
                  (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
                    (compileLevelFamily b r L' (M * N) ω_blk prog3).queriesUsed
                      (fun mbt => labelOracle (mkJ' ω_sub mbt.1).1 mbt.2))) := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              rw [← Finset.mul_sum]
              ring
        _ ≤ 8 *
              (∑ ω_sub : Fin M → SublabelSeed (4 ^ b) L,
                (3 * 8 * 24 ^ r) *
                  (∑ ω_blk : Fin (M * N) → LevelSeed (4 ^ b) r L',
                    prog.queriesUsed (fun mq =>
                      levelMap (4 ^ b) (r + 1) L hw
                        (e.symm (ω_sub, ω_blk) mq.1) (j_fam mq.1) mq.2))) :=
              Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun ω_sub _ => hstep_blk ω_sub)
        _ = (8 * 24 ^ (r + 1)) *
              (∑ ω : Fin M → LevelSeed (4 ^ b) (r + 1) L,
                prog.queriesUsed (fun mq =>
                  levelMap (4 ^ b) (r + 1) L hw (ω mq.1) (j_fam mq.1) mq.2)) := by
              rw [← Finset.mul_sum, hrhs_equiv]
              ring

/-! ## Single-Instance Specialization and Top-Level Deterministic `QueryTree` Bound -/

/-- Equivalence `(Fin 1 → α) ≃ α`. -/
def finOneArrowEquiv (α : Type) : (Fin 1 → α) ≃ α where
  toFun f := f 0
  invFun a _ := a
  left_inv f := by
    funext i
    have hi : i = 0 := Fin.ext (by have := i.2; omega)
    rw [hi]
  right_inv _ := rfl

/-- Single-instance top-level compiler from `Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)` queries to
threshold queries `OracleProg ℕ Bool Ans`. -/
def compileLevel {Ans : Type} (b r L : ℕ) (ω : LevelSeed (4 ^ b) r L)
    (prog : OracleProg (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
      (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans) :
    OracleProg ℕ Bool Ans :=
  (compileLevelFamily b r L 1 (fun _ => ω) (prog.mapQuery fun q => (0, q))).mapQuery Prod.snd

theorem compileLevel_eval {Ans : Type} (b r L : ℕ) (hb : 1 ≤ b)
    (ω : LevelSeed (4 ^ b) r L) (j : Fin L)
    (prog : OracleProg (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
      (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans) :
    (compileLevel b r L ω prog).eval (labelOracle j.1) =
      prog.eval (levelMap (4 ^ b) r L (Nat.one_le_pow b 4 (by decide)) ω j) := by
  dsimp only [compileLevel]
  rw [OracleProg.mapQuery_eval]
  have h := compileLevelFamily_eval b hb r L 1 (fun _ => ω) (fun _ => j)
    (prog.mapQuery fun q => (0, q))
  rw [h, OracleProg.mapQuery_eval]

theorem compileLevel_queriesUsed_sum_le {Ans : Type} (b r L : ℕ) (hb : 1 ≤ b) (j : Fin L)
    (prog : OracleProg (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r))
      (Grid (gridWidth (4 ^ b) r L) (2 * 3 ^ r)) Ans) :
    b ^ (r + 1) *
        (∑ ω : LevelSeed (4 ^ b) r L,
          (compileLevel b r L ω prog).queriesUsed (labelOracle j.1)) ≤
      (8 * 24 ^ r) *
        (∑ ω : LevelSeed (4 ^ b) r L,
          prog.queriesUsed (levelMap (4 ^ b) r L (Nat.one_le_pow b 4 (by decide)) ω j)) := by
  have hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
  have hfam := compileLevelFamily_queriesUsed_sum_le b hb r L 1 (fun _ => j)
    (prog.mapQuery fun q => (0, q))
  have hlhs :
      (∑ ω : LevelSeed (4 ^ b) r L,
        (compileLevel b r L ω prog).queriesUsed (labelOracle j.1)) =
      (∑ ω_f : Fin 1 → LevelSeed (4 ^ b) r L,
        (compileLevelFamily b r L 1 ω_f (prog.mapQuery fun q => (0, q))).queriesUsed
          (fun it => labelOracle j.1 it.2)) := by
    rw [← Equiv.sum_comp (finOneArrowEquiv (LevelSeed (4 ^ b) r L)).symm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [compileLevel, finOneArrowEquiv]
    rw [OracleProg.mapQuery_queriesUsed]
    rfl
  have hrhs :
      (∑ ω_f : Fin 1 → LevelSeed (4 ^ b) r L,
        (prog.mapQuery fun q => (0, q)).queriesUsed
          (fun mq => levelMap (4 ^ b) r L hw (ω_f mq.1) j mq.2)) =
      (∑ ω : LevelSeed (4 ^ b) r L,
        prog.queriesUsed (levelMap (4 ^ b) r L hw ω j)) := by
    rw [← Equiv.sum_comp (finOneArrowEquiv (LevelSeed (4 ^ b) r L)).symm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only [finOneArrowEquiv]
    rw [OracleProg.mapQuery_queriesUsed]
    rfl
  rw [hlhs, ← hrhs]
  exact hfam

/-- Exact `ℕ` seed-and-label deterministic tradeoff inequality for any `QueryTree` on the canonical
`(k, b)` family `Grid (gridSize (4 ^ b) k) (2 * 3 ^ k)`. -/
theorem levelMap_tree_succeeds_sum_le_nat (k b : ℕ) (hb : 1 ≤ b)
    (T : QueryTree (gridSize (4 ^ b) k) (2 * 3 ^ k)) :
    let hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
    b ^ (k + 2) *
        (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
          T.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) ≤
      b ^ (k + 2) * 2 ^ b * Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) +
        (8 * 24 ^ k) *
          (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
            T.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) := by
  intro hw
  classical
  dsimp only [gridSize] at T
  have hw2 : 2 ≤ 4 ^ b :=
    le_trans (by decide : 2 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
  have hper_seed : ∀ ω : LevelSeed (4 ^ b) k (4 ^ b),
      b * (∑ j : Fin (4 ^ b), T.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw ω j)) ≤
        b * 2 ^ b +
          ∑ j : Fin (4 ^ b),
            (compileLevel b k (4 ^ b) ω T.toOracleProg).queriesUsed (labelOracle j.1) := by
    intro ω
    let good : Fin (4 ^ b) → Grid (gridWidth (4 ^ b) k (4 ^ b)) (2 * 3 ^ k) → Bool :=
      fun j ans => decide (ans = levelFixedPoint (4 ^ b) k (4 ^ b) hw ω j)
    have huniq : ∀ ans j₁ j₂, good j₁ ans = true → good j₂ ans = true → j₁ = j₂ := by
      intro ans j₁ j₂ h₁ h₂
      have heq₁ : ans = levelFixedPoint (4 ^ b) k (4 ^ b) hw ω j₁ := of_decide_eq_true h₁
      have heq₂ : ans = levelFixedPoint (4 ^ b) k (4 ^ b) hw ω j₂ := of_decide_eq_true h₂
      apply Fin.ext
      rw [← blockLabel_levelFixedPoint (4 ^ b) hw k (4 ^ b) ω j₁,
          ← blockLabel_levelFixedPoint (4 ^ b) hw k (4 ^ b) ω j₂, ← heq₁, ← heq₂]
    have hguess := label_guess_bound good huniq (compileLevel b k (4 ^ b) ω T.toOracleProg) b
    have hconv :
        (∑ j : Fin (4 ^ b), T.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw ω j)) =
          (∑ j : Fin (4 ^ b),
            if good j ((compileLevel b k (4 ^ b) ω T.toOracleProg).eval (labelOracle j.1)) = true
            then 1 else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [compileLevel_eval b k (4 ^ b) hb ω j T.toOracleProg, QueryTree.toOracleProg_eval]
      dsimp only [QueryTree.succeedsNat, good]
      have hiff := levelMap_fixed_iff (4 ^ b) hw2 k (4 ^ b) hw ω j
        (T.eval (levelMap (4 ^ b) k (4 ^ b) hw ω j))
      by_cases hfp : T.eval (levelMap (4 ^ b) k (4 ^ b) hw ω j) =
          levelFixedPoint (4 ^ b) k (4 ^ b) hw ω j
      · have hyes := hiff.mpr hfp
        simp only [hyes, ↓reduceIte]
        simp [hfp]
      · have hnot : ¬ (levelMap (4 ^ b) k (4 ^ b) hw ω j
            (T.eval (levelMap (4 ^ b) k (4 ^ b) hw ω j)) =
            T.eval (levelMap (4 ^ b) k (4 ^ b) hw ω j)) :=
          fun hc => hfp (hiff.mp hc)
        simp [hfp, hnot]
    rw [hconv]
    exact hguess
  calc
    b ^ (k + 2) *
        (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
          T.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2))
        = b ^ (k + 1) *
            (∑ ω : LevelSeed (4 ^ b) k (4 ^ b),
              b * (∑ j : Fin (4 ^ b), T.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw ω j))) := by
          rw [Fintype.sum_prod_type, ← Finset.mul_sum]
          have : b ^ (k + 2) = b ^ (k + 1) * b := by ring
          rw [this, Nat.mul_assoc]
    _ ≤ b ^ (k + 1) *
          (∑ ω : LevelSeed (4 ^ b) k (4 ^ b),
            (b * 2 ^ b +
              ∑ j : Fin (4 ^ b),
                (compileLevel b k (4 ^ b) ω T.toOracleProg).queriesUsed (labelOracle j.1))) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun ω _ => hper_seed ω)
    _ = b ^ (k + 2) * 2 ^ b * Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) +
          (∑ j : Fin (4 ^ b),
            b ^ (k + 1) *
              (∑ ω : LevelSeed (4 ^ b) k (4 ^ b),
                (compileLevel b k (4 ^ b) ω T.toOracleProg).queriesUsed (labelOracle j.1))) := by
          rw [Finset.sum_add_distrib, Nat.mul_add, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, Finset.sum_comm, ← Finset.mul_sum]
          simp only [Nat.cast_id]
          ring
    _ ≤ b ^ (k + 2) * 2 ^ b * Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) +
          (∑ j : Fin (4 ^ b),
            (8 * 24 ^ k) *
              (∑ ω : LevelSeed (4 ^ b) k (4 ^ b),
                T.toOracleProg.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw ω j))) := by
          refine Nat.add_le_add_left ?_ _
          refine Finset.sum_le_sum fun j _ => ?_
          exact compileLevel_queriesUsed_sum_le b k (4 ^ b) hb j T.toOracleProg
    _ = b ^ (k + 2) * 2 ^ b * Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) +
          (8 * 24 ^ k) *
            (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
              T.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) := by
          simp only [QueryTree.toOracleProg_queriesUsed]
          rw [← Finset.mul_sum, Fintype.sum_prod_type_right]

/-! ## Grid and Dimension Embedding `(n₀, d₀) ↪ (n, d)` -/

/-- Project `Grid n d` onto `Grid n₀ d₀` (`1 ≤ n₀`, `d₀ ≤ d`) by clamping the first `d₀` coordinates
to `n₀ - 1`. -/
def projGrid {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hd : d₀ ≤ d) (X : Grid n d) : Grid n₀ d₀ :=
  fun c => ⟨min (n₀ - 1) (X ⟨c.1, lt_of_lt_of_le c.2 hd⟩).1, by omega⟩

/-- Inject `Grid n₀ d₀` into `Grid n d` (`1 ≤ n₀ ≤ n`, `d₀ ≤ d`) by padding trailing coordinates
with `0`. -/
def injGrid {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (x : Grid n₀ d₀) : Grid n d :=
  fun C =>
    if h : C.1 < d₀ then
      ⟨(x ⟨C.1, h⟩).1, lt_of_lt_of_le (x ⟨C.1, h⟩).2 hn⟩
    else
      ⟨0, lt_of_lt_of_le hn₀ hn⟩

@[simp]
lemma projGrid_injGrid {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (x : Grid n₀ d₀) :
    projGrid hn₀ hd (injGrid hn₀ hn (d := d) x) = x := by
  funext c
  apply Fin.ext
  dsimp only [projGrid, injGrid]
  simp only [c.2, ↓reduceDIte, Fin.eta]
  have := (x c).2
  omega

/-- Embed a map `f₀ : Grid n₀ d₀ → Grid n₀ d₀` into `Grid n d → Grid n d`. -/
def embedGridMap {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (f₀ : Grid n₀ d₀ → Grid n₀ d₀) (X : Grid n d) : Grid n d :=
  injGrid hn₀ hn (f₀ (projGrid hn₀ hd X))

lemma embedGridMap_monotone {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    {f₀ : Grid n₀ d₀ → Grid n₀ d₀} (hf₀ : Monotone f₀) :
    Monotone (embedGridMap hn₀ hn hd f₀) := by
  intro X₁ X₂ hle C
  have hproj : projGrid hn₀ hd X₁ ≤ projGrid hn₀ hd X₂ := by
    intro c
    rw [Fin.le_iff_val_le_val]
    have hc : (X₁ ⟨c.1, lt_of_lt_of_le c.2 hd⟩).1 ≤ (X₂ ⟨c.1, lt_of_lt_of_le c.2 hd⟩).1 := hle _
    dsimp only [projGrid]
    omega
  have hf := hf₀ hproj
  dsimp only [embedGridMap, injGrid]
  by_cases hC : C.1 < d₀
  · simp only [hC, ↓reduceDIte, Fin.le_iff_val_le_val]
    exact hf ⟨C.1, hC⟩
  · simp only [hC, ↓reduceDIte, le_rfl]

lemma embedGridMap_fixed_iff {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (f₀ : Grid n₀ d₀ → Grid n₀ d₀) (X : Grid n d) :
    embedGridMap hn₀ hn hd f₀ X = X ↔
      f₀ (projGrid hn₀ hd X) = projGrid hn₀ hd X ∧ X = injGrid hn₀ hn (projGrid hn₀ hd X) := by
  constructor
  · intro hfix
    have hproj : f₀ (projGrid hn₀ hd X) = projGrid hn₀ hd X := by
      have := congrArg (projGrid hn₀ hd) hfix
      simpa only [embedGridMap, projGrid_injGrid] using this
    refine ⟨hproj, ?_⟩
    calc
      X = embedGridMap hn₀ hn hd f₀ X := hfix.symm
      _ = injGrid hn₀ hn (projGrid hn₀ hd X) := by
            dsimp only [embedGridMap]
            rw [hproj]
  · rintro ⟨hfp, hX⟩
    dsimp only [embedGridMap]
    rw [hfp, ← hX]

theorem embedGridMap_isUniqueTarski {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    {f₀ : Grid n₀ d₀ → Grid n₀ d₀} (hf₀ : IsUniqueTarski f₀) :
    IsUniqueTarski (embedGridMap hn₀ hn hd f₀) := by
  rcases hf₀ with ⟨hmono, x₀, hx₀, huniq₀⟩
  refine ⟨embedGridMap_monotone hn₀ hn hd hmono, injGrid hn₀ hn x₀, ?_, ?_⟩
  · dsimp only [embedGridMap]
    rw [projGrid_injGrid, hx₀]
  · intro X hX
    obtain ⟨hfp, hX_inj⟩ := (embedGridMap_fixed_iff hn₀ hn hd f₀ X).mp hX
    rw [hX_inj, huniq₀ _ hfp]

/-- Pull back a `QueryTree n d` along `(projGrid, injGrid)` to a `QueryTree n₀ d₀`. -/
def pullbackTree {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d) :
    QueryTree n d → QueryTree n₀ d₀
  | .leaf ans => .leaf (projGrid hn₀ hd ans)
  | .query X next =>
      .query (projGrid hn₀ hd X) fun y => pullbackTree hn₀ hn hd (next (injGrid hn₀ hn y))

lemma pullbackTree_eval {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (T : QueryTree n d) (f₀ : Grid n₀ d₀ → Grid n₀ d₀) :
    (pullbackTree hn₀ hn hd T).eval f₀ = projGrid hn₀ hd (T.eval (embedGridMap hn₀ hn hd f₀)) := by
  induction T with
  | leaf _ => rfl
  | query X next ih => exact ih _

lemma pullbackTree_queriesUsed {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (T : QueryTree n d) (f₀ : Grid n₀ d₀ → Grid n₀ d₀) :
    (pullbackTree hn₀ hn hd T).queriesUsed f₀ = T.queriesUsed (embedGridMap hn₀ hn hd f₀) := by
  induction T with
  | leaf _ => rfl
  | query X next ih =>
      dsimp only [pullbackTree, QueryTree.queriesUsed]
      rw [ih]
      rfl

lemma succeedsNat_embedGridMap_le {n₀ n d₀ d : ℕ} (hn₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (hd : d₀ ≤ d)
    (T : QueryTree n d) (f₀ : Grid n₀ d₀ → Grid n₀ d₀) :
    T.succeedsNat (embedGridMap hn₀ hn hd f₀) ≤ (pullbackTree hn₀ hn hd T).succeedsNat f₀ := by
  dsimp only [QueryTree.succeedsNat]
  rw [pullbackTree_eval]
  by_cases h : embedGridMap hn₀ hn hd f₀ (T.eval (embedGridMap hn₀ hn hd f₀)) =
      T.eval (embedGridMap hn₀ hn hd f₀)
  · have hfp := ((embedGridMap_fixed_iff hn₀ hn hd f₀ _).mp h).1
    simp [h, hfp]
  · simp [h]

/-- Normalized `ℝ` deterministic `QueryTree` tradeoff inequality on `(n, d)` for the embedded
canonical `(k, b)` hard family (`d ≥ 2 * 3 ^ k`, `n ≥ gridSize (4 ^ b) k`). -/
theorem embedded_levelMap_tree_succeeds_sum_le_real
    (k b n d : ℕ) (hb : 1 ≤ b) (hd : 2 * 3 ^ k ≤ d) (hn : gridSize (4 ^ b) k ≤ n)
    (T : QueryTree n d) :
    let hw : 1 ≤ 4 ^ b := Nat.one_le_pow b 4 (by decide)
    let hn₀ : 1 ≤ gridSize (4 ^ b) k := gridWidth_pos hw k (4 ^ b)
    (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
        (T.succeedsNat (embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ)) ≤
      (1 / 2 : ℝ) ^ b * (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b)) : ℝ) +
        ((8 * 24 ^ k : ℝ) / ((b : ℝ) ^ (k + 2))) *
          (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
            (T.queriesUsed (embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ)) := by
  intro hw hn₀
  let T₀ := pullbackTree hn₀ hn hd T
  have hnat := levelMap_tree_succeeds_sum_le_nat k b hb T₀
  have hnat_real :
      ((b : ℝ) ^ (k + 2)) *
        (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
          (T₀.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) ≤
      ((b : ℝ) ^ (k + 2)) * (2 : ℝ) ^ b * (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) : ℝ) +
        (8 * 24 ^ k : ℝ) *
          (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
            (T₀.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) := by
    exact_mod_cast hnat
  have hpull_succ :
      (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
        (T.succeedsNat (embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ)) ≤
      (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
        (T₀.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact_mod_cast succeedsNat_embedGridMap_le hn₀ hn hd T _
  have hpull_q :
      (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
        (T₀.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) =
      (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
        (T.queriesUsed (embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg Nat.cast (pullbackTree_queriesUsed hn₀ hn hd T _)
  have hb_pos : (0 : ℝ) < (b : ℝ) ^ (k + 2) := by positivity
  have hcard_prod :
      (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b)) : ℝ) =
        (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) : ℝ) * (4 : ℝ) ^ b := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    rfl
  have hhalf_pow :
      (2 : ℝ) ^ b * (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) : ℝ) =
        (1 / 2 : ℝ) ^ b * (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b)) : ℝ) := by
    rw [hcard_prod]
    have h24 : (1 / 2 : ℝ) ^ b * (4 : ℝ) ^ b = (2 : ℝ) ^ b := by
      rw [← mul_pow]
      norm_num
    rw [← h24]
    ring
  have hcomb :
      ((b : ℝ) ^ (k + 2)) *
        (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
          (T.succeedsNat (embedGridMap hn₀ hn hd (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ)) ≤
      ((b : ℝ) ^ (k + 2)) *
        ((1 / 2 : ℝ) ^ b * (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b)) : ℝ) +
          ((8 * 24 ^ k : ℝ) / ((b : ℝ) ^ (k + 2))) *
            (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
              (T.queriesUsed (embedGridMap hn₀ hn hd
                (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2)) : ℝ))) := by
    calc
      ((b : ℝ) ^ (k + 2)) * _
          ≤ ((b : ℝ) ^ (k + 2)) *
              (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
                (T₀.succeedsNat (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpull_succ hb_pos.le
      _ ≤ ((b : ℝ) ^ (k + 2)) * (2 : ℝ) ^ b *
            (Fintype.card (LevelSeed (4 ^ b) k (4 ^ b)) : ℝ) +
          (8 * 24 ^ k : ℝ) *
            (∑ p : LevelSeed (4 ^ b) k (4 ^ b) × Fin (4 ^ b),
              (T₀.queriesUsed (levelMap (4 ^ b) k (4 ^ b) hw p.1 p.2) : ℝ)) := hnat_real
      _ = _ := by
            rw [hpull_q, mul_assoc ((b : ℝ) ^ (k + 2)) ((2 : ℝ) ^ b), hhalf_pow, mul_add]
            congr 1
            rw [← mul_assoc, mul_div_cancel₀ _ hb_pos.ne']
  have hinv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hb_pos.le)
  simpa only [inv_mul_cancel_left₀ hb_pos.ne'] using hinv

/-! ## Explicit Grid-Width Upper Bounds -/

lemma four_pow_eq_two_pow (b : ℕ) : 4 ^ b = 2 ^ (2 * b) := by
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]

/-- Explicit `6`-dimensional (`k = 1`) grid-width upper bound: `gridSize (4 ^ b) 1 ≤ 2 ^ (10 * b + 3)`
for every `b ≥ 2`. -/
theorem gridSize_one_le (b : ℕ) (hb : 2 ≤ b) :
    gridSize (4 ^ b) 1 ≤ 2 ^ (10 * b + 3) := by
  set w := 4 ^ b
  have hw16 : 16 ≤ w :=
    le_trans (by decide : 16 ≤ 4 ^ 2) (Nat.pow_le_pow_right (by decide) hb)
  have hf1 : 2 * ((4 * w + 2) * w + 1) ≤ 9 * w ^ 2 := by nlinarith
  have hf2 : 8 * ((w + 1) * w + 3) ≤ 9 * w ^ 2 := by nlinarith
  have hprod16 :
      16 * (((4 * w + 2) * w + 1) * ((w + 1) * w + 3)) ≤ 16 * (8 * w ^ 4) := by
    calc
      16 * (((4 * w + 2) * w + 1) * ((w + 1) * w + 3))
          = (2 * ((4 * w + 2) * w + 1)) * (8 * ((w + 1) * w + 3)) := by ring
      _ ≤ (9 * w ^ 2) * (9 * w ^ 2) := Nat.mul_le_mul hf1 hf2
      _ = 81 * w ^ 4 := by ring
      _ ≤ 128 * w ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * (8 * w ^ 4) := by ring
  have hprod : ((4 * w + 2) * w + 1) * ((w + 1) * w + 3) ≤ 8 * w ^ 4 :=
    Nat.le_of_mul_le_mul_left hprod16 (by decide : 0 < 16)
  have hgs : gridSize w 1 ≤ 8 * w ^ 5 := by
    dsimp only [gridSize, gridWidth, subBlockCount, subLabelCount]
    calc
      ((4 * w + 2) * w + 1) * (w * ((w + 1) * w + 2 + 1))
          = w * (((4 * w + 2) * w + 1) * ((w + 1) * w + 3)) := by ring
      _ ≤ w * (8 * w ^ 4) := Nat.mul_le_mul_left w hprod
      _ = 8 * w ^ 5 := by ring
  have hpow : 8 * w ^ 5 = 2 ^ (10 * b + 3) := by
    dsimp only [w]
    rw [four_pow_eq_two_pow, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    congr 1
    ring
  exact hpow ▸ hgs

lemma gridWidth_le_two_pow_aux {b : ℕ} (hb : 1 ≤ b) :
    ∀ (r : ℕ) {L E : ℕ},
      L + 2 ≤ 2 ^ E →
      gridWidth (4 ^ b) r L ≤ 2 ^ ((r + 1) * E + (r + 1) * (r + 2) * b + 2 * r)
  | 0, L, E, hLE => by
      dsimp only [gridWidth]
      calc
        4 ^ b * (L + 1)
            ≤ 4 ^ b * (L + 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ 2 ^ (2 * b) * 2 ^ E := by
              rw [four_pow_eq_two_pow]
              exact Nat.mul_le_mul_left _ hLE
        _ = 2 ^ ((0 + 1) * E + (0 + 1) * (0 + 2) * b + 2 * 0) := by
              rw [← pow_add]
              congr 1; ring
  | r + 1, L, E, hLE => by
      have hw4 : 4 ≤ 4 ^ b :=
        le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb)
      have hblk : subBlockCount (4 ^ b) L ≤ 2 ^ (E + 2 * b + 2) := by
        dsimp only [subBlockCount]
        calc
          (4 * L + 2) * 4 ^ b + 1
              ≤ (4 * (L + 2)) * 4 ^ b := by nlinarith
          _ ≤ (4 * 2 ^ E) * 4 ^ b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hLE)
          _ = 2 ^ 2 * 2 ^ E * 2 ^ (2 * b) := by
                rw [four_pow_eq_two_pow, show (4 : ℕ) = 2 ^ 2 by decide]
          _ = 2 ^ (E + 2 * b + 2) := by
                rw [← pow_add, ← pow_add]
                congr 1; ring
      have hsub : subLabelCount (4 ^ b) L + 2 ≤ 2 ^ (E + 2 * b) := by
        dsimp only [subLabelCount]
        calc
          (L + 1) * 4 ^ b + 2 + 2
              ≤ (L + 2) * 4 ^ b := by nlinarith
          _ ≤ 2 ^ E * 2 ^ (2 * b) := by
                rw [four_pow_eq_two_pow]
                exact Nat.mul_le_mul_right _ hLE
          _ = 2 ^ (E + 2 * b) := (pow_add 2 E (2 * b)).symm
      have hih := gridWidth_le_two_pow_aux hb r hsub
      dsimp only [gridWidth]
      calc
        subBlockCount (4 ^ b) L * gridWidth (4 ^ b) r (subLabelCount (4 ^ b) L)
            ≤ 2 ^ (E + 2 * b + 2) *
                2 ^ ((r + 1) * (E + 2 * b) + (r + 1) * (r + 2) * b + 2 * r) :=
              Nat.mul_le_mul hblk hih
        _ = 2 ^ ((r + 1 + 1) * E + (r + 1 + 1) * (r + 1 + 2) * b + 2 * (r + 1)) := by
              rw [← pow_add]
              congr 1; ring

/-- Quasipolynomial all-`k` grid-width upper bound: `gridSize (4 ^ b) k ≤ 2 ^ (3 * b * (k + 2) ^ 2)`
for every `b ≥ 2` and `k ≥ 0`. -/
theorem gridSize_le_two_pow (b k : ℕ) (hb : 2 ≤ b) :
    gridSize (4 ^ b) k ≤ 2 ^ (3 * b * (k + 2) ^ 2) := by
  have hb1 : 1 ≤ b := by omega
  have hw4 : 4 ≤ 4 ^ b :=
    le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) hb1)
  have htop : 4 ^ b + 2 ≤ 2 ^ (2 * b + 1) := by
    rw [pow_succ, ← four_pow_eq_two_pow]
    omega
  have haux := gridWidth_le_two_pow_aux hb1 k htop
  have hexp :
      (k + 1) * (2 * b + 1) + (k + 1) * (k + 2) * b + 2 * k ≤ 3 * b * (k + 2) ^ 2 := by
    have hlin : 3 * k + 1 ≤ 2 * (2 * k ^ 2 + 7 * k + 8) := by nlinarith
    have hmul : 2 * (2 * k ^ 2 + 7 * k + 8) ≤ b * (2 * k ^ 2 + 7 * k + 8) :=
      Nat.mul_le_mul_right _ hb
    calc
      (k + 1) * (2 * b + 1) + (k + 1) * (k + 2) * b + 2 * k
          = b * (k ^ 2 + 5 * k + 4) + (3 * k + 1) := by ring
      _ ≤ b * (k ^ 2 + 5 * k + 4) + b * (2 * k ^ 2 + 7 * k + 8) :=
            Nat.add_le_add_left (le_trans hlin hmul) _
      _ = 3 * b * (k + 2) ^ 2 := by ring
  exact le_trans haux (Nat.pow_le_pow_right (by decide) hexp)

end TruthMines.Results.RandomizedTarskiTripling

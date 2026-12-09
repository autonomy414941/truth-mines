module

public import TruthMines.HadwigerCoveringFourDim.IlluminationAndHomothets
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

/-!
# Closed-Form 64-Fold Symmetric 88-Box Cover of the 4-Cube 2-Skeleton

Assigning the omitted degenerate coordinate `(f + 1) mod 4` to every edge of `[0, 1]^4` with
free axis `f ∈ Fin 4` yields an explicit 4-family 88-box cover (`16` corner `(1/4)^4` boxes,
`32` edge `(1/2, 1/4, 1/4, 0)` boxes, `8` diagonal central `[1/4, 3/4]^2` face boxes, and
`32` adjacent half-strip face boxes) invariant under `ℤ/4 ⋉ (ℤ/2)^4` of order 64. Every box
has exact rational side-sum `1` and satisfies `∑_{k ≠ j} width_k ≥ 1/4` for every omitted
coordinate `j : Fin 4`, enabling both 4-axis and 3-axis partial retreats without an 89-box
table.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators

/-- Rational axis-parallel closed box in `ℝ^4`, represented by `(lo, hi)` per coordinate. -/
abbrev QBox := Fin 4 → ℚ × ℚ

namespace QBox

def Valid (B : QBox) : Prop :=
  ∀ k : Fin 4, 0 ≤ (B k).1 ∧ (B k).1 ≤ (B k).2 ∧ (B k).2 ≤ 1

instance decidableValid (B : QBox) : Decidable B.Valid :=
  Fintype.decidableForallFintype

def width (B : QBox) (k : Fin 4) : ℚ := (B k).2 - (B k).1

def sideSum (B : QBox) : ℚ := ∑ k : Fin 4, B.width k

def center (B : QBox) (k : Fin 4) : ℚ := ((B k).1 + (B k).2) / 2

def Contains (B : QBox) (x : Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 4, ((B k).1 : ℝ) ≤ x k ∧ x k ≤ ((B k).2 : ℝ)

def ContainsScaled (B : QBox) (r x : Fin 4 → ℝ) : Prop :=
  ∀ k : Fin 4, r k * ((B k).1 : ℝ) ≤ x k ∧ x k ≤ r k * ((B k).2 : ℝ)

end QBox

/-- Point `x ∈ ℝ^4` lies in the 2-skeleton of `∏_{k=0}^3 [0, r_k]`: inside the box with at least
two distinct coordinates fixed at their lower or upper endpoints `0` or `r_k`. -/
def InTwoSkeleton (r x : Fin 4 → ℝ) : Prop :=
  (∀ k : Fin 4, 0 ≤ x k ∧ x k ≤ r k) ∧
    ∃ i j : Fin 4, i ≠ j ∧ (x i = 0 ∨ x i = r i) ∧ (x j = 0 ∨ x j = r j)

/-- The 2-skeleton (all 24 closed unit squares) of `[0, 1]^4`. -/
def InUnitTwoSkeleton (x : Fin 4 → ℝ) : Prop :=
  InTwoSkeleton (fun _ => 1) x

/-- Structured index of the 88 boxes (`16 + 32 + 8 + 32 = 88`). -/
inductive QuarterBoxIndex where
  | corner (b0 b1 b2 b3 : Bool)
  | edge (f : Fin 4) (v1 v2 v3 : Bool)
  | diagFace (p : Fin 2) (v1 v3 : Bool)
  | adjFace (f : Fin 4) (half v2 v3 : Bool)
  deriving DecidableEq, Repr

/-- Cyclic offset `(k - f) mod 4` in `Fin 4`. -/
def cyclicOffset (f k : Fin 4) : Fin 4 :=
  ⟨(k.val + 4 - f.val) % 4, Nat.mod_lt _ (by decide)⟩

def cornerSeg (b : Bool) : ℚ × ℚ :=
  if b then (3 / 4, 1) else (0, 1 / 4)

def endPtSeg (b : Bool) : ℚ × ℚ :=
  if b then (1, 1) else (0, 0)

def halfSeg (b : Bool) : ℚ × ℚ :=
  if b then (1 / 2, 1) else (0, 1 / 2)

/-- Closed-form definition of each of the 88 quarter-grid boxes. -/
def quarterBox : QuarterBoxIndex → QBox
  | .corner b0 b1 b2 b3 => fun k =>
      match k with
      | ⟨0, _⟩ => cornerSeg b0
      | ⟨1, _⟩ => cornerSeg b1
      | ⟨2, _⟩ => cornerSeg b2
      | ⟨3, _⟩ => cornerSeg b3
  | .edge f v1 v2 v3 => fun k =>
      match cyclicOffset f k with
      | ⟨0, _⟩ => (1 / 4, 3 / 4)
      | ⟨1, _⟩ => endPtSeg v1
      | ⟨2, _⟩ => cornerSeg v2
      | ⟨3, _⟩ => cornerSeg v3
  | .diagFace p v1 v3 => fun k =>
      let f : Fin 4 := ⟨p.val, by omega⟩
      match cyclicOffset f k with
      | ⟨0, _⟩ => (1 / 4, 3 / 4)
      | ⟨1, _⟩ => endPtSeg v1
      | ⟨2, _⟩ => (1 / 4, 3 / 4)
      | ⟨3, _⟩ => endPtSeg v3
  | .adjFace f half v2 v3 => fun k =>
      match cyclicOffset f k with
      | ⟨0, _⟩ => (1 / 4, 3 / 4)
      | ⟨1, _⟩ => halfSeg half
      | ⟨2, _⟩ => endPtSeg v2
      | ⟨3, _⟩ => endPtSeg v3

def bitOf (n sh : ℕ) : Bool := (n >>> sh) &&& 1 == 1
def bitVal (b : Bool) : ℕ := if b then 1 else 0

/-- Explicit bijection `Fin 88 → QuarterBoxIndex`. -/
def fin88ToIndex (m : Fin 88) : QuarterBoxIndex :=
  if m.val < 16 then
    .corner (bitOf m.val 0) (bitOf m.val 1) (bitOf m.val 2) (bitOf m.val 3)
  else if h2 : m.val < 48 then
    let u := m.val - 16
    .edge ⟨u / 8, by omega⟩ (bitOf u 0) (bitOf u 1) (bitOf u 2)
  else if h3 : m.val < 56 then
    let u := m.val - 48
    .diagFace ⟨u / 4, by omega⟩ (bitOf u 0) (bitOf u 1)
  else
    let u := m.val - 56
    .adjFace ⟨u / 8, by omega⟩ (bitOf u 0) (bitOf u 1) (bitOf u 2)

/-- Explicit inverse `QuarterBoxIndex → Fin 88`. -/
def indexToFin88 : QuarterBoxIndex → Fin 88
  | .corner b0 b1 b2 b3 =>
      ⟨bitVal b0 + 2 * bitVal b1 + 4 * bitVal b2 + 8 * bitVal b3, by
        cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩
  | .edge f v1 v2 v3 =>
      ⟨16 + 8 * f.val + bitVal v1 + 2 * bitVal v2 + 4 * bitVal v3, by
        have := f.isLt
        cases v1 <;> cases v2 <;> cases v3 <;> dsimp [bitVal] <;> omega⟩
  | .diagFace p v1 v3 =>
      ⟨48 + 4 * p.val + bitVal v1 + 2 * bitVal v3, by
        have := p.isLt
        cases v1 <;> cases v3 <;> dsimp [bitVal] <;> omega⟩
  | .adjFace f half v2 v3 =>
      ⟨56 + 8 * f.val + bitVal half + 2 * bitVal v2 + 4 * bitVal v3, by
        have := f.isLt
        cases half <;> cases v2 <;> cases v3 <;> dsimp [bitVal] <;> omega⟩

theorem fin88ToIndex_indexToFin88 :
    ∀ idx : QuarterBoxIndex, fin88ToIndex (indexToFin88 idx) = idx
  | .corner b0 b1 b2 b3 => by
      revert b0 b1 b2 b3; decide +kernel
  | .edge f v1 v2 v3 => by
      revert f v1 v2 v3; decide +kernel
  | .diagFace p v1 v3 => by
      revert p v1 v3; decide +kernel
  | .adjFace f half v2 v3 => by
      revert f half v2 v3; decide +kernel

/-- The 88 quarter-grid boxes indexed by `Fin 88`. -/
def symmetricQuarterBox (m : Fin 88) : QBox :=
  quarterBox (fin88ToIndex m)

/-- Every one of the 88 boxes satisfies `0 ≤ l_k ≤ r_k ≤ 1` in all 4 coordinates. -/
theorem symmetricQuarterBox_valid : ∀ m : Fin 88, (symmetricQuarterBox m).Valid := by
  decide +kernel

/-- Every one of the 88 boxes has exact side-sum `1`. -/
theorem symmetricQuarterBox_sideSum : ∀ m : Fin 88, (symmetricQuarterBox m).sideSum = 1 := by
  decide +kernel

/-- Crucial 3-axis partial-retreat inequality: omitting ANY single coordinate `j : Fin 4`
still leaves width-sum at least `1 / 4` on the other three coordinates for every box `m : Fin 88`. -/
theorem symmetricQuarterBox_threeAxis_width_ge_quarter :
    ∀ (m : Fin 88) (j : Fin 4),
      (1 / 4 : ℚ) ≤ ∑ k ∈ Finset.univ.erase j, (symmetricQuarterBox m).width k := by
  decide +kernel

private lemma mem_cornerSeg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hc : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    ((cornerSeg (decide ((1 / 2 : ℝ) ≤ t))).1 : ℝ) ≤ t ∧
      t ≤ ((cornerSeg (decide ((1 / 2 : ℝ) ≤ t))).2 : ℝ) := by
  rcases hc with hle | hge
  · have hnot : decide ((1 / 2 : ℝ) ≤ t) = false :=
      decide_eq_false (by linarith)
    rw [hnot]
    dsimp [cornerSeg]
    norm_num
    exact ⟨h0, hle⟩
  · have hyes : decide ((1 / 2 : ℝ) ≤ t) = true :=
      decide_eq_true (by linarith)
    rw [hyes]
    dsimp [cornerSeg]
    norm_num
    exact ⟨hge, h1⟩

private lemma mem_endPtSeg {t : ℝ} (he : t = 0 ∨ t = 1) :
    ((endPtSeg (decide ((1 / 2 : ℝ) ≤ t))).1 : ℝ) ≤ t ∧
      t ≤ ((endPtSeg (decide ((1 / 2 : ℝ) ≤ t))).2 : ℝ) := by
  rcases he with rfl | rfl <;> norm_num [endPtSeg]

private lemma mem_halfSeg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((halfSeg (decide ((1 / 2 : ℝ) ≤ t))).1 : ℝ) ≤ t ∧
      t ≤ ((halfSeg (decide ((1 / 2 : ℝ) ≤ t))).2 : ℝ) := by
  by_cases h : (1 / 2 : ℝ) ≤ t
  · rw [decide_eq_true h]
    dsimp [halfSeg]
    norm_num
    exact ⟨h, h1⟩
  · rw [decide_eq_false h]
    dsimp [halfSeg]
    norm_num
    exact ⟨h0, by linarith⟩

private lemma corner_or_mid (t : ℝ) :
    (t ≤ 1 / 4 ∨ 3 / 4 ≤ t) ∨ (1 / 4 ≤ t ∧ t ≤ 3 / 4) := by
  by_cases h1 : t ≤ 1 / 4
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : 3 / 4 ≤ t
    · exact Or.inl (Or.inr h2)
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Cyclic shift `f + d` in `Fin 4`. -/
def cycAdd (f d : Fin 4) : Fin 4 :=
  ⟨(f.val + d.val) % 4, Nat.mod_lt _ (by decide)⟩

theorem cyclicOffset_cycAdd : ∀ (f d : Fin 4), cyclicOffset f (cycAdd f d) = d := by
  decide +kernel

theorem cycAdd_cyclicOffset : ∀ (f k : Fin 4), cycAdd f (cyclicOffset f k) = k := by
  decide +kernel

private theorem two_of_three_cycAdd :
    ∀ (f i j : Fin 4), f ≠ i → f ≠ j → i ≠ j →
      ((cycAdd f 1 = i ∨ cycAdd f 1 = j) ∧ (cycAdd f 3 = i ∨ cycAdd f 3 = j)) ∨
      ((cycAdd f 2 = i ∨ cycAdd f 2 = j) ∧ (cycAdd f 3 = i ∨ cycAdd f 3 = j)) ∨
      ((cycAdd f 1 = i ∨ cycAdd f 1 = j) ∧ (cycAdd f 2 = i ∨ cycAdd f 2 = j)) := by
  intro f i j
  fin_cases f <;> fin_cases i <;> fin_cases j <;> decide

/-- The 88 quarter-grid boxes cover the entire 2-skeleton (all 24 unit squares) of `[0, 1]^4`. -/
theorem symmetricQuarterBox_covers_unitTwoSkeleton {x : Fin 4 → ℝ} (hx : InUnitTwoSkeleton x) :
    ∃ m : Fin 88, (symmetricQuarterBox m).Contains x := by
  obtain ⟨hbox, i, j, hij, hi, hj⟩ := hx
  suffices h : ∃ idx : QuarterBoxIndex, (quarterBox idx).Contains x by
    obtain ⟨idx, hidx⟩ := h
    refine ⟨indexToFin88 idx, ?_⟩
    simpa [symmetricQuarterBox, fin88ToIndex_indexToFin88] using hidx
  by_cases hall : ∀ k : Fin 4, x k ≤ 1 / 4 ∨ 3 / 4 ≤ x k
  · refine ⟨.corner (decide ((1 / 2 : ℝ) ≤ x 0)) (decide ((1 / 2 : ℝ) ≤ x 1))
      (decide ((1 / 2 : ℝ) ≤ x 2)) (decide ((1 / 2 : ℝ) ≤ x 3)), fun k => ?_⟩
    fin_cases k <;> exact mem_cornerSeg (hbox _).1 (hbox _).2 (hall _)
  · push Not at hall
    obtain ⟨f, hf1, hf2⟩ := hall
    have hfi : f ≠ i := by
      rintro rfl
      rcases hi with h0 | h1 <;> linarith
    have hfj : f ≠ j := by
      rintro rfl
      rcases hj with h0 | h1 <;> linarith
    have hf_mid : ((1 / 4 : ℚ) : ℝ) ≤ x f ∧ x f ≤ ((3 / 4 : ℚ) : ℝ) := by
      norm_num; exact ⟨le_of_lt hf1, le_of_lt hf2⟩
    have hend_of_eq : ∀ {a : Fin 4}, (a = i ∨ a = j) → (x a = 0 ∨ x a = 1) := by
      rintro a (rfl | rfl)
      · exact hi
      · exact hj
    have hcorner_of_end : ∀ {t : ℝ}, (t = 0 ∨ t = 1) → (t ≤ 1 / 4 ∨ 3 / 4 ≤ t) := by
      rintro t (rfl | rfl)
      · exact Or.inl (by norm_num)
      · exact Or.inr (by norm_num)
    rcases two_of_three_cycAdd f i j hfi hfj hij with ⟨h1, h3⟩ | ⟨h2, h3⟩ | ⟨h1, h2⟩
    · rcases corner_or_mid (x (cycAdd f 2)) with hf2_cor | hf2_mid
      · refine ⟨.edge f (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 1)))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 2)))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 3))), fun k => ?_⟩
        have e1 := mem_endPtSeg (hend_of_eq h1)
        have e2 := mem_cornerSeg (hbox (cycAdd f 2)).1 (hbox (cycAdd f 2)).2 hf2_cor
        have e3 := mem_cornerSeg (hbox (cycAdd f 3)).1 (hbox (cycAdd f 3)).2
          (hcorner_of_end (hend_of_eq h3))
        fin_cases f <;> fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;>
          assumption
      · have e2 : ((1 / 4 : ℚ) : ℝ) ≤ x (cycAdd f 2) ∧ x (cycAdd f 2) ≤ ((3 / 4 : ℚ) : ℝ) := by
          norm_num; exact hf2_mid
        have e1 := mem_endPtSeg (hend_of_eq h1)
        have e3 := mem_endPtSeg (hend_of_eq h3)
        fin_cases f
        · refine ⟨.diagFace 0 (decide ((1 / 2 : ℝ) ≤ x 1)) (decide ((1 / 2 : ℝ) ≤ x 3)), fun k => ?_⟩
          fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;> assumption
        · refine ⟨.diagFace 1 (decide ((1 / 2 : ℝ) ≤ x 2)) (decide ((1 / 2 : ℝ) ≤ x 0)), fun k => ?_⟩
          fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;> assumption
        · refine ⟨.diagFace 0 (decide ((1 / 2 : ℝ) ≤ x 1)) (decide ((1 / 2 : ℝ) ≤ x 3)), fun k => ?_⟩
          fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;> assumption
        · refine ⟨.diagFace 1 (decide ((1 / 2 : ℝ) ≤ x 2)) (decide ((1 / 2 : ℝ) ≤ x 0)), fun k => ?_⟩
          fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;> assumption
    · refine ⟨.adjFace f (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 1)))
        (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 2)))
        (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 3))), fun k => ?_⟩
      have e1 := mem_halfSeg (hbox (cycAdd f 1)).1 (hbox (cycAdd f 1)).2
      have e2 := mem_endPtSeg (hend_of_eq h2)
      have e3 := mem_endPtSeg (hend_of_eq h3)
      fin_cases f <;> fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;>
        assumption
    · rcases corner_or_mid (x (cycAdd f 3)) with hf3_cor | hf3_mid
      · refine ⟨.edge f (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 1)))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 2)))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 3))), fun k => ?_⟩
        have e1 := mem_endPtSeg (hend_of_eq h1)
        have e2 := mem_cornerSeg (hbox (cycAdd f 2)).1 (hbox (cycAdd f 2)).2
          (hcorner_of_end (hend_of_eq h2))
        have e3 := mem_cornerSeg (hbox (cycAdd f 3)).1 (hbox (cycAdd f 3)).2 hf3_cor
        fin_cases f <;> fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;>
          assumption
      · refine ⟨.adjFace (cycAdd f 3) (decide ((1 / 2 : ℝ) ≤ x f))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 1)))
          (decide ((1 / 2 : ℝ) ≤ x (cycAdd f 2))), fun k => ?_⟩
        have e0 : ((1 / 4 : ℚ) : ℝ) ≤ x (cycAdd f 3) ∧ x (cycAdd f 3) ≤ ((3 / 4 : ℚ) : ℝ) := by
          norm_num; exact hf3_mid
        have ef := mem_halfSeg (hbox f).1 (hbox f).2
        have e1 := mem_endPtSeg (hend_of_eq h1)
        have e2 := mem_endPtSeg (hend_of_eq h2)
        fin_cases f <;> fin_cases k <;> dsimp [quarterBox, cyclicOffset, cycAdd] at * <;>
          assumption

/-- Coordinatewise scaling of the 88 boxes covers the 2-skeleton of any positive orthotope
`∏_{k=0}^3 [0, r_k]` (`r_k > 0`). -/
theorem scaled_symmetricQuarterBox_covers_twoSkeleton {r x : Fin 4 → ℝ}
    (hr : ∀ k, 0 < r k) (hx : InTwoSkeleton r x) :
    ∃ m : Fin 88, (symmetricQuarterBox m).ContainsScaled r x := by
  let y : Fin 4 → ℝ := fun k => x k / r k
  have hy : InUnitTwoSkeleton y := by
    obtain ⟨hbox, i, j, hij, hi, hj⟩ := hx
    refine ⟨fun k => ⟨div_nonneg (hbox k).1 (le_of_lt (hr k)),
      (div_le_one (hr k)).mpr (hbox k).2⟩, i, j, hij, ?_, ?_⟩
    · rcases hi with h0 | hr_i
      · exact Or.inl (by simp [y, h0])
      · exact Or.inr (by simp [y, hr_i, div_self (ne_of_gt (hr i))])
    · rcases hj with h0 | hr_j
      · exact Or.inl (by simp [y, h0])
      · exact Or.inr (by simp [y, hr_j, div_self (ne_of_gt (hr j))])
  obtain ⟨m, hm⟩ := symmetricQuarterBox_covers_unitTwoSkeleton hy
  refine ⟨m, fun k => ?_⟩
  have hk := hm k
  dsimp [y] at hk
  have h1 : ((symmetricQuarterBox m k).1 : ℝ) * r k ≤ x k := (le_div_iff₀ (hr k)).mp hk.1
  have h2 : x k ≤ ((symmetricQuarterBox m k).2 : ℝ) * r k := (div_le_iff₀ (hr k)).mp hk.2
  exact ⟨by linarith, by linarith⟩

end TruthMines.HadwigerCoveringFourDim

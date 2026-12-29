module

public import TruthMines.Results.PlanarHappyEndingProblem.ProjectiveDirectBlockCompression

/-!
# Three-Interval Threshold Recovery and Subset-Mask Quotient Shift-Block Bounds (`10 ≤ n ≤ 14`)

This module proves the three-interval shift-block threshold recovery lemma (`shift_thresholds_spec`)
and the exact subset-mask quotient reduction on projective shift blocks
`T_a(r, c) = (a r).1 + c.1` (`a ∈ antitoneProfiles (n - 5) (n - 2)`), certifying in pure Lean 4
kernel (`0 sorry`, `0` extra `axiom`, `0 native_decide`) five new explicit Erdős–Szekeres upper
bounds:

* **`ES(10) ≤ 5325`** (`erdos_szekeres_10_le_5325`, `-320` below Mojarrad–Vlachos 2016's `5645`,
  `-248` below `erdos_szekeres_10_le_5573`),
* **`ES(11) ≤ 20409`** (`erdos_szekeres_11_le_20409`, `-900` below `21309`, `-810` below `21219`),
* **`ES(12) ≤ 78561`** (`erdos_szekeres_12_le_78561`, `-2379` below `80940`, `-2269` below `80830`),
* **`ES(13) ≤ 303296`** (`erdos_szekeres_13_le_303296`, `-5664` below `308960`, `-4806` below
  `308102`),
* **`ES(14) ≤ 1174542`** (`erdos_szekeres_14_le_1174542`, `-9578` below `1184120`).
-/

set_option Elab.async false
set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TruthMines.Results.PlanarHappyEndingProblem

open scoped Classical
open OrderedPlanarConfig

/-! ## Section A: Universal Three-Interval Threshold Recovery for Horizontal Shift Blocks -/

/-- Three-interval shift recovery function mapping a row value `y` back to its base shift profile
value `(a r).1` given threshold cutoffs `(u₁, u₂)`. -/
def shiftRecover (u₁ u₂ y : ℕ) : ℕ :=
  if y ≤ u₁ then y else if y ≤ u₂ then y - 1 else y - 2

/-- Lower threshold cutoff `u₁ = max ({0} ∪ {w' r | (u r).1 = 0})`. -/
noncomputable def shiftThreshU1 {H : ℕ} (w' : Fin H → ℕ) (u : Fin H → Fin 3) : ℕ :=
  let S0 := (Finset.univ.filter (fun r : Fin H => (u r).1 = 0)).image w'
  if h : S0.Nonempty then S0.max' h else 0

/-- Upper threshold cutoff `u₂ = max ({u₁ + 1} ∪ {w' r | (u r).1 = 1})`. -/
noncomputable def shiftThreshU2 {H : ℕ} (w' : Fin H → ℕ) (u : Fin H → Fin 3) : ℕ :=
  let u1 := shiftThreshU1 w' u
  let S1 := (Finset.univ.filter (fun r : Fin H => (u r).1 = 1)).image w'
  if h : S1.Nonempty then max (u1 + 1) (S1.max' h) else u1 + 1

/-- **Universal Three-Interval Shift-Block Threshold Lemma**:
Whenever an antitone base profile `a ∈ antitoneProfiles W_a H` and an antitone local column profile
`u ∈ antitoneProfiles 2 H` satisfy `w' r = (a r).1 + (u r).1` for all `r : Fin H`, the threshold
pair `(u₁, u₂) = (shiftThreshU1 w' u, shiftThreshU2 w' u)` satisfies `0 ≤ u₁ < u₂ ≤ W_a + 1`,
is realized by values of `w'` (unless at the default lower boundaries `0` and `u₁ + 1`), and
uniquely recovers `(a r).1 = shiftRecover u₁ u₂ (w' r)` for every `r : Fin H`. -/
lemma shift_thresholds_spec {W_a H : ℕ}
    {a : Fin H → Fin (W_a + 1)} (ha : a ∈ antitoneProfiles W_a H)
    {u : Fin H → Fin 3} (hu : u ∈ antitoneProfiles 2 H)
    {w' : Fin H → ℕ} (hw' : ∀ r : Fin H, w' r = (a r).1 + (u r).1) :
    let u₁ := shiftThreshU1 w' u
    let u₂ := shiftThreshU2 w' u
    u₁ ≤ W_a ∧ u₁ < u₂ ∧ u₂ ≤ W_a + 1 ∧
    (u₁ = 0 ∨ ∃ r : Fin H, w' r = u₁) ∧
    (u₂ = u₁ + 1 ∨ ∃ r : Fin H, w' r = u₂) ∧
    (∀ r : Fin H, (a r).1 = shiftRecover u₁ u₂ (w' r)) := by
  have haAnti := (Finset.mem_filter.mp ha).2
  have huAnti := (Finset.mem_filter.mp hu).2
  let S0 := (Finset.univ.filter (fun r : Fin H => (u r).1 = 0)).image w'
  let S1 := (Finset.univ.filter (fun r : Fin H => (u r).1 = 1)).image w'
  let u₁ := shiftThreshU1 w' u
  let u₂ := shiftThreshU2 w' u
  have hu₁Def : u₁ = if h : S0.Nonempty then S0.max' h else 0 := rfl
  have hu₂Def : u₂ = if h : S1.Nonempty then max (u₁ + 1) (S1.max' h) else u₁ + 1 := rfl
  have hu₁Le : u₁ ≤ W_a := by
    rw [hu₁Def]
    split_ifs with h0
    · obtain ⟨r₀, hr₀F, hr₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S0 h0)
      have hr₀0 : (u r₀).1 = 0 := (Finset.mem_filter.mp hr₀F).2
      have hAr : (a r₀).1 ≤ W_a := Nat.lt_succ_iff.mp (a r₀).2
      have hw0 := hw' r₀
      omega
    · exact Nat.zero_le _
  have hu₁Real : u₁ = 0 ∨ ∃ r : Fin H, w' r = u₁ := by
    rw [hu₁Def]
    split_ifs with h0
    · obtain ⟨r₀, _, hr₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S0 h0)
      exact Or.inr ⟨r₀, hr₀Eq⟩
    · exact Or.inl rfl
  have hu₁LtU₂ : u₁ < u₂ := by
    rw [hu₂Def]
    split_ifs with h1 <;> omega
  have hu₂Le : u₂ ≤ W_a + 1 := by
    rw [hu₂Def]
    split_ifs with h1
    · obtain ⟨r₁, hr₁F, hr₁Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S1 h1)
      have hr₁1 : (u r₁).1 = 1 := (Finset.mem_filter.mp hr₁F).2
      have hAr : (a r₁).1 ≤ W_a := Nat.lt_succ_iff.mp (a r₁).2
      have hw1 := hw' r₁
      omega
    · omega
  have hu₂Real : u₂ = u₁ + 1 ∨ ∃ r : Fin H, w' r = u₂ := by
    rw [hu₂Def]
    split_ifs with h1
    · by_cases hMax : u₁ + 1 ≤ S1.max' h1
      · have hEq : max (u₁ + 1) (S1.max' h1) = S1.max' h1 := Nat.max_eq_right hMax
        rw [hEq]
        obtain ⟨r₁, _, hr₁Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S1 h1)
        exact Or.inr ⟨r₁, hr₁Eq⟩
      · have hEq : max (u₁ + 1) (S1.max' h1) = u₁ + 1 := Nat.max_eq_left (by omega)
        rw [hEq]; exact Or.inl rfl
    · exact Or.inl rfl
  refine ⟨hu₁Le, hu₁LtU₂, hu₂Le, hu₁Real, hu₂Real, ?_⟩
  intro r
  have huBound : (u r).1 = 0 ∨ (u r).1 = 1 ∨ (u r).1 = 2 := by
    have := (u r).2; omega
  rcases huBound with hur0 | hur1 | hur2
  · have hIn0 : w' r ∈ S0 :=
      Finset.mem_image_of_mem w' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur0⟩)
    have hNe0 : S0.Nonempty := ⟨w' r, hIn0⟩
    have hLeU1 : w' r ≤ u₁ := by
      rw [hu₁Def, dite_eq_left hNe0]; exact Finset.le_max' S0 (w' r) hIn0
    unfold shiftRecover
    rw [ite_eq_left hLeU1, hw' r, hur0]; omega
  · have hGtU1 : u₁ < w' r := by
      rw [hu₁Def]
      split_ifs with h0
      · obtain ⟨r₀, hr₀F, hr₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S0 h0)
        have hr₀0 : (u r₀).1 = 0 := (Finset.mem_filter.mp hr₀F).2
        have hLt : r < r₀ := by
          by_contra hGe
          have hLe : r₀ ≤ r := le_of_not_gt hGe
          have : (u r).1 ≤ (u r₀).1 := huAnti r₀ r hLe
          omega
        have hALe : (a r₀).1 ≤ (a r).1 := haAnti r r₀ (le_of_lt hLt)
        have hw0 := hw' r₀; have hwr := hw' r
        omega
      · have hwr := hw' r; omega
    have hIn1 : w' r ∈ S1 :=
      Finset.mem_image_of_mem w' (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur1⟩)
    have hNe1 : S1.Nonempty := ⟨w' r, hIn1⟩
    have hLeU2 : w' r ≤ u₂ := by
      rw [hu₂Def, dite_eq_left hNe1]
      exact le_trans (Finset.le_max' S1 (w' r) hIn1) (Nat.le_max_right _ _)
    unfold shiftRecover
    rw [ite_eq_right (by omega : ¬ w' r ≤ u₁), ite_eq_left hLeU2, hw' r, hur1]; omega
  · have hGtU1Plus1 : u₁ + 1 < w' r := by
      rw [hu₁Def]
      split_ifs with h0
      · obtain ⟨r₀, hr₀F, hr₀Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S0 h0)
        have hr₀0 : (u r₀).1 = 0 := (Finset.mem_filter.mp hr₀F).2
        have hLt : r < r₀ := by
          by_contra hGe
          have : (u r).1 ≤ (u r₀).1 := huAnti r₀ r (le_of_not_gt hGe)
          omega
        have hALe : (a r₀).1 ≤ (a r).1 := haAnti r r₀ (le_of_lt hLt)
        have hw0 := hw' r₀; have hwr := hw' r
        omega
      · have hwr := hw' r; omega
    have hGtU2 : u₂ < w' r := by
      rw [hu₂Def]
      split_ifs with h1
      · obtain ⟨r₁, hr₁F, hr₁Eq⟩ := Finset.mem_image.mp (Finset.max'_mem S1 h1)
        have hr₁1 : (u r₁).1 = 1 := (Finset.mem_filter.mp hr₁F).2
        have hLt : r < r₁ := by
          by_contra hGe
          have : (u r).1 ≤ (u r₁).1 := huAnti r₁ r (le_of_not_gt hGe)
          omega
        have hALe : (a r₁).1 ≤ (a r).1 := haAnti r r₁ (le_of_lt hLt)
        have hw1 := hw' r₁; have hwr := hw' r
        omega
      · exact hGtU1Plus1
    unfold shiftRecover
    rw [ite_eq_right (by omega : ¬ w' r ≤ u₁), ite_eq_right (by omega : ¬ w' r ≤ u₂), hw' r, hur2]; omega

/-! ## Section B: Projective Shift Blocks and Binary Decision Tree Weighting (`MaskTree`) -/

/-- Projective shift block `T_a(r, c) = (a r).1 + c.1` for `a ∈ antitoneProfiles (n - 5) (n - 2)`
(`n ≥ 7`). -/
def projShiftBlock (n : ℕ) (hn : 7 ≤ n)
    (a : Fin (n - 2) → Fin (n - 5 + 1))
    (ha : a ∈ antitoneProfiles (n - 5) (n - 2)) :
    ValidProjectiveBlockMap n where
  val := fun r c => (a r).1 + c.1
  strict_row := by
    intro r
    have hAr : (a r).1 ≤ n - 5 := Nat.lt_succ_iff.mp (a r).2
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  antitone_row := by
    intro r₁ r₂ c hr
    have hAnti : (a r₂).1 ≤ (a r₁).1 := (Finset.mem_filter.mp ha).2 r₁ r₂ hr
    omega
  cross_step := by
    intro r₁ r₂ hr
    have hAnti : (a r₂).1 ≤ (a r₁).1 := (Finset.mem_filter.mp ha).2 r₁ r₂ (le_of_lt hr)
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

/-- Boolean value-occurrence test: `profileHasVal g x = true` iff some row `r` has `(g r).1 = x`. -/
def profileHasVal {H W : ℕ} (g : Fin H → Fin (W + 1)) (x : ℕ) : Bool :=
  (List.finRange H).any (fun r => Nat.beq (g r).1 x)

lemma profileHasVal_iff {H W : ℕ} (g : Fin H → Fin (W + 1)) (x : ℕ) :
    profileHasVal g x = true ↔ ∃ r : Fin H, (g r).1 = x := by
  unfold profileHasVal
  simp only [List.any_eq_true, List.mem_finRange, true_and, Nat.beq_eq]

/-- Complete binary decision tree assigning natural-number weights to interior value signatures. -/
inductive MaskTree where
  | leaf : Nat → MaskTree
  | branch : MaskTree → MaskTree → MaskTree

/-- Depth predicate for `MaskTree`. -/
def MaskTree.checkDepth : Nat → MaskTree → Bool
  | 0, .leaf _ => true
  | d + 1, .branch f t => f.checkDepth d && t.checkDepth d
  | _, _ => false

/-- Evaluate a `MaskTree` on a Boolean predicate `pred : ℕ → Bool` starting at index `i`. -/
def MaskTree.evalPred (pred : ℕ → Bool) : ℕ → MaskTree → ℕ
  | _, .leaf w => w
  | i, .branch f t =>
    if pred i then t.evalPred pred (i + 1) else f.evalPred pred (i + 1)

lemma MaskTree.evalPred_congr {pred₁ pred₂ : ℕ → Bool} :
    ∀ (d i : ℕ) (tr : MaskTree), tr.checkDepth d = true →
      (∀ x : ℕ, i ≤ x → x < i + d → pred₁ x = pred₂ x) →
      tr.evalPred pred₁ i = tr.evalPred pred₂ i
  | 0, i, .leaf w, _, _ => rfl
  | 0, _, .branch _ _, hD, _ => by simp [MaskTree.checkDepth] at hD
  | d + 1, _, .leaf _, hD, _ => by simp [MaskTree.checkDepth] at hD
  | d + 1, i, .branch f t, hD, hEq => by
    simp only [MaskTree.checkDepth, Bool.and_eq_true] at hD
    have hi : pred₁ i = pred₂ i := hEq i le_rfl (by omega)
    have hF := f.evalPred_congr d (i + 1) hD.1 (fun x hx1 hx2 => hEq x (by omega) (by omega))
    have hT := t.evalPred_congr d (i + 1) hD.2 (fun x hx1 hx2 => hEq x (by omega) (by omega))
    simp only [MaskTree.evalPred, hi, hF, hT]

/-- Closed-form stars-and-bars fiber-weighted sum `∑_M wt(M) * C(H + 1, popcount(M) + 1)`. -/
def MaskTree.weightedFiberSum (H : Nat) : Nat → MaskTree → Nat
  | pop, .leaf w => w * Nat.choose (H + 1) (pop + 1)
  | pop, .branch f t => f.weightedFiberSum H pop + t.weightedFiberSum H (pop + 1)

/-! ## Section C: Pure-Kernel Boolean Checker for Subset-Mask Quotient Certificates -/

/-- Compressed interior predicate on `{1, ..., n - 6}` induced by `(u₁, u₂)` from a predicate
`predW` on `{1, ..., n - 4}`. -/
def compressedPred (k_w : Nat) (predW : Nat → Bool) (u₁ u₂ x : Nat) : Bool :=
  (Nat.ble x u₁ && predW x) ||
  (natLt u₁ (x + 1) && Nat.ble (x + 1) u₂ && predW (x + 1)) ||
  (natLt u₂ (x + 2) && Nat.ble (x + 2) k_w && predW (x + 2))

/-- Lookup `1`-indexed Boolean in a list `bs` (`y = 1` reads head). -/
def listPred : List Bool → Nat → Bool
  | [], _ => false
  | _ :: _, 0 => false
  | b :: _, 1 => b
  | _ :: bs, y + 2 => listPred bs (y + 1)

def sumU2Loop (k_w : Nat) (predW : Nat → Bool) (tr : MaskTree) (u₁ : Nat) : Nat → Nat
  | 0 => tr.evalPred (compressedPred k_w predW u₁ (u₁ + 1)) 1
  | rem + 1 =>
    let u₂ := u₁ + 1 + (rem + 1)
    let term :=
      if Nat.beq u₂ (u₁ + 1) || predW u₂ then
        tr.evalPred (compressedPred k_w predW u₁ u₂) 1
      else 0
    sumU2Loop k_w predW tr u₁ rem + term

def sumU1Loop (k_w : Nat) (predW : Nat → Bool) (tr : MaskTree) : Nat → Nat
  | 0 =>
    if 0 < k_w then sumU2Loop k_w predW tr 0 (k_w - 1) else 0
  | u₁ + 1 =>
    let term :=
      if predW (u₁ + 1) then
        sumU2Loop k_w predW tr (u₁ + 1) (k_w - (u₁ + 1) - 1)
      else 0
    term + sumU1Loop k_w predW tr u₁

/-- Total coverage upper bound for a `(k_w)`-bit `predW` across all valid `(u₁, u₂)` with
`0 ≤ u₁ < u₂ ≤ k_w` and `u₁ ≤ k_w - 1`. -/
def maskCovForPred (k_w : Nat) (predW : Nat → Bool) (tr : MaskTree) : Nat :=
  if k_w = 0 then 0 else sumU1Loop k_w predW tr (k_w - 1)

/-- Exhaustively check `maskCovForPred k_w (listPred bs) tr ≤ maxCov` over all `2^k_w` Boolean
lists `bs` of length `k_w` (built in reverse accumulator `acc` when recursing? Wait: let's build
`bs` cleanly from right to left so `bs.length = rem` at the end!). -/
def checkAllBoolLists (k_w maxCov : Nat) (tr : MaskTree) : Nat → List Bool → Bool
  | 0, bs => Nat.ble (maskCovForPred k_w (listPred bs) tr) maxCov
  | rem + 1, acc =>
    checkAllBoolLists k_w maxCov tr rem (false :: acc) &&
    checkAllBoolLists k_w maxCov tr rem (true :: acc)

def verifyMaskShift (n : Nat) (tr : MaskTree) (maxCov saving : Nat) : Bool :=
  Nat.ble 7 n &&
  natLt 0 maxCov &&
  tr.checkDepth (n - 6) &&
  let H := n - 2
  let sumW := tr.weightedFiberSum H 0
  natLt (saving * maxCov) (H * sumW) &&
  checkAllBoolLists (n - 4) maxCov tr (n - 4) []

/-! ## Section D: Soundness of `verifyMaskShift` -/

private lemma mask_natLt_iff (a b : ℕ) : natLt a b = true ↔ a < b := by
  unfold natLt
  cases h : Nat.ble b a
  · have h' : ¬ b ≤ a := by intro hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    simp; omega
  · have h' : b ≤ a := Nat.ble_eq.mp h
    simp; omega

/-! ### Part 1: Constructive Stars-and-Bars Lower Bound for Interior Signature Fibers -/

private def MatchesSignature {H W_a : ℕ} (req : List ℕ) (m : ℕ)
    (a : Fin H → Fin (W_a + 1)) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i < m → (profileHasVal a i = true ↔ i ∈ req)

private lemma list_getD_mem_of_lt :
    ∀ (l : List ℕ) (i : ℕ), i < l.length → l.getD i 0 ∈ l
  | [], _, h => by simp at h
  | _ :: _, 0, _ => by simp
  | _ :: xs, i + 1, h =>
    List.mem_cons_of_mem _ (list_getD_mem_of_lt xs i (by simp at h; omega))

private lemma list_getD_eq_zero_of_ge :
    ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → l.getD i 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: xs, i + 1, h => list_getD_eq_zero_of_ge xs i (by simp at h; omega)

private lemma list_getD_eq_getElem_nat :
    ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l.getD i 0 = l[i]'hi
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => list_getD_eq_getElem_nat xs i (by simp at h; omega)

private lemma list_getD_strictAnti_le :
    ∀ (l : List ℕ), l.Pairwise (· > ·) →
      ∀ {i j : ℕ}, i ≤ j → j < l.length → l.getD j 0 ≤ l.getD i 0
  | [], _, _, _, _, hj => by simp at hj
  | _ :: _, _, 0, 0, _, _ => le_rfl
  | x :: xs, hPw, 0, j + 1, _, hj => by
    simp only [List.length_cons] at hj
    have hMem : xs.getD j 0 ∈ xs := list_getD_mem_of_lt xs j (by omega)
    have hGt : x > xs.getD j 0 := (List.pairwise_cons.mp hPw).1 _ hMem
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    omega
  | _ :: _, _, _ + 1, 0, hij, _ => by omega
  | _ :: xs, hPw, _ + 1, _ + 1, hij, hj => by
    simp only [List.length_cons] at hj
    simp only [List.getD_cons_succ]
    exact list_getD_strictAnti_le xs (List.pairwise_cons.mp hPw).2 (by omega) (by omega)

private lemma list_getD_strictAnti_inj :
    ∀ (l : List ℕ), l.Pairwise (· > ·) →
      ∀ {i j : ℕ}, i < l.length → j < l.length → l.getD i 0 = l.getD j 0 → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | x :: xs, hPw, 0, j + 1, _, hj, hEq => by
    simp only [List.length_cons] at hj
    have hMem : xs.getD j 0 ∈ xs := list_getD_mem_of_lt xs j (by omega)
    have hGt : x > xs.getD j 0 := (List.pairwise_cons.mp hPw).1 _ hMem
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hEq
    omega
  | x :: xs, hPw, i + 1, 0, hi, _, hEq => by
    simp only [List.length_cons] at hi
    have hMem : xs.getD i 0 ∈ xs := list_getD_mem_of_lt xs i (by omega)
    have hGt : x > xs.getD i 0 := (List.pairwise_cons.mp hPw).1 _ hMem
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hEq
    omega
  | _ :: xs, hPw, _ + 1, _ + 1, hi, hj, hEq => by
    simp only [List.length_cons] at hi hj
    simp only [List.getD_cons_succ] at hEq
    exact congrArg Nat.succ
      (list_getD_strictAnti_inj xs (List.pairwise_cons.mp hPw).2 (by omega) (by omega) hEq)

private lemma pairwise_gt_reverse_of_lt :
    ∀ (l : List ℕ), l.Pairwise (· < ·) → l.reverse.Pairwise (· > ·) := by
  intro l h
  rw [List.pairwise_reverse]
  exact h.imp (fun hlt => hlt)

private lemma signature_fiber_card_ge (H k_a : ℕ) (req : List ℕ)
    (hPw : req.Pairwise (· < ·))
    (hBnd : ∀ x ∈ req, 1 ≤ x ∧ x ≤ k_a) :
    (H + 1).choose (req.length + 1) ≤
      ((antitoneProfiles (k_a + 1) H).filter
        (fun a => ∀ i : ℕ, 1 ≤ i → i ≤ k_a → (profileHasVal a i = true ↔ i ∈ req))).card := by
  let p := req.length
  let W_a := k_a + 1
  by_cases hpH : p ≤ H
  · let vals : List ℕ := W_a :: (req.reverse ++ [0])
    have hValsLen : vals.length = p + 2 := by
      simp [vals, p]
    have hValsPw : vals.Pairwise (· > ·) := by
      rw [List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro y hy
        simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hy
        rcases hy with hyR | rfl
        · have := (hBnd y hyR).2; dsimp [W_a]; omega
        · dsimp [W_a]; omega
      · rw [List.pairwise_append]
        refine ⟨pairwise_gt_reverse_of_lt req hPw, List.pairwise_singleton _ _, ?_⟩
        intro y hy z hz
        simp only [List.mem_reverse] at hy
        simp only [List.mem_singleton] at hz
        subst hz
        exact (hBnd y hy).1
    have hValsLe : ∀ k : ℕ, vals.getD k 0 ≤ W_a := by
      intro k
      by_cases hk : k < vals.length
      · have h0 := list_getD_strictAnti_le vals hValsPw (Nat.zero_le k) hk
        simpa [vals] using h0
      · rw [list_getD_eq_zero_of_ge vals k (by omega)]; exact Nat.zero_le _
    let barProf (B : Finset ℕ) : Fin H → Fin (W_a + 1) := fun r =>
      ⟨vals.getD (B.filter (· ≤ r.1)).card 0, Nat.lt_succ_of_le (hValsLe _)⟩
    let Bars := (Finset.range (H + 1)).powersetCard (p + 1)
    let Fiber := (antitoneProfiles W_a H).filter
      (fun a => ∀ i : ℕ, 1 ≤ i → i ≤ k_a → (profileHasVal a i = true ↔ i ∈ req))
    have hMaps : ∀ B ∈ Bars, barProf B ∈ Fiber := by
      intro B hB
      rw [Finset.mem_powersetCard] at hB
      rcases hB with ⟨hBSub, hBCard⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · intro r₁ r₂ hr
        change vals.getD (B.filter (· ≤ r₂.1)).card 0 ≤ vals.getD (B.filter (· ≤ r₁.1)).card 0
        have hSubF : B.filter (· ≤ r₁.1) ⊆ B.filter (· ≤ r₂.1) := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          have hrVal : r₁.1 ≤ r₂.1 := hr
          exact ⟨hx.1, by omega⟩
        have hCardLe : (B.filter (· ≤ r₁.1)).card ≤ (B.filter (· ≤ r₂.1)).card :=
          Finset.card_le_card hSubF
        have hCardLt : (B.filter (· ≤ r₂.1)).card < vals.length := by
          have : (B.filter (· ≤ r₂.1)).card ≤ B.card := Finset.card_filter_le _ _
          omega
        exact list_getD_strictAnti_le vals hValsPw hCardLe hCardLt
      · intro i hi1 hi2
        rw [profileHasVal_iff]
        constructor
        · rintro ⟨r, hrEq⟩
          dsimp [barProf] at hrEq
          have hCardLt : (B.filter (· ≤ r.1)).card < vals.length := by
            have : (B.filter (· ≤ r.1)).card ≤ B.card := Finset.card_filter_le _ _
            omega
          have hInVals : i ∈ vals := by
            rw [← hrEq]; exact list_getD_mem_of_lt vals _ hCardLt
          simp only [vals, List.mem_cons, List.mem_append, List.mem_reverse,
            List.not_mem_nil, or_false] at hInVals
          rcases hInVals with hEqW | hInReq | hEq0
          · dsimp [W_a] at hEqW; omega
          · exact hInReq
          · omega
        · intro hiReq
          have hiRev : i ∈ req.reverse := List.mem_reverse.mpr hiReq
          obtain ⟨j, hjLt, hjEq⟩ := List.getElem_of_mem hiRev
          have hjLtP : j < p := by simpa [p] using hjLt
          let e := B.orderEmbOfFin hBCard
          let idxJ : Fin (p + 1) := ⟨j, by omega⟩
          let idxTop : Fin (p + 1) := ⟨p, by omega⟩
          have hJltTop : idxJ < idxTop := by change j < p; exact hjLtP
          have heLtTop : e idxJ < e idxTop := e.strictMono hJltTop
          have heTopLt : e idxTop < H + 1 :=
            Finset.mem_range.mp (hBSub (Finset.orderEmbOfFin_mem B hBCard idxTop))
          have hbLtH : e idxJ < H := by omega
          let r : Fin H := ⟨e idxJ, hbLtH⟩
          have hFilterCard : (B.filter (· ≤ r.1)).card = j + 1 := by
            have hEqImg : B.filter (· ≤ r.1) =
                (Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ j)).image e := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · intro ⟨hxB, hxLe⟩
                have hxRange : x ∈ Set.range e := by
                  rw [Finset.range_orderEmbOfFin B hBCard]; exact hxB
                rcases hxRange with ⟨t, rfl⟩
                refine ⟨t, ?_, rfl⟩
                by_contra hGt
                have hJltT : idxJ < t := by change j < t.1; omega
                have : e idxJ < e t := e.strictMono hJltT
                dsimp [r] at hxLe; omega
              · rintro ⟨t, htLe, rfl⟩
                refine ⟨Finset.orderEmbOfFin_mem B hBCard t, ?_⟩
                have htLeJ : t ≤ idxJ := htLe
                exact e.monotone htLeJ
            rw [hEqImg, Finset.card_image_of_injective _ e.injective]
            have hFinBij : (Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ j)).card =
                (Finset.range (j + 1)).card := by
              refine Finset.card_bij (fun t _ => t.1) ?_ ?_ ?_
              · intro t ht
                have := (Finset.mem_filter.mp ht).2
                exact Finset.mem_range.mpr (by omega)
              · intro t₁ _ t₂ _ hEq; exact Fin.ext hEq
              · intro m hm
                have hmLt : m < j + 1 := Finset.mem_range.mp hm
                have hmLtP1 : m < p + 1 := by have : j < p := hjLtP; omega
                refine ⟨⟨m, hmLtP1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show m ≤ j by omega⟩, rfl⟩
            rw [hFinBij, Finset.card_range]
          refine ⟨r, ?_⟩
          dsimp [barProf]
          rw [hFilterCard]
          have hValAt : vals.getD (j + 1) 0 = req.reverse[j]'hjLt := by
            dsimp [vals]
            simp only [List.getD_cons_succ]
            rw [list_getD_eq_getElem_nat _ _ (by simp; omega),
              List.getElem_append_left hjLt]
          exact hValAt.trans hjEq
    have hInj : Set.InjOn barProf Bars := by
      intro B₁ hB₁ B₂ hB₂ hEqProf
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB₁ hB₂
      have hCountEq : ∀ m ≤ H, (B₁.filter (· ≤ m)).card = (B₂.filter (· ≤ m)).card := by
        intro m hm
        by_cases hmLt : m < H
        · have hAt := Fin.ext_iff.mp (congrFun hEqProf ⟨m, hmLt⟩)
          dsimp [barProf] at hAt
          have h1Lt : (B₁.filter (· ≤ m)).card < vals.length := by
            have := Finset.card_filter_le B₁ (· ≤ m); omega
          have h2Lt : (B₂.filter (· ≤ m)).card < vals.length := by
            have := Finset.card_filter_le B₂ (· ≤ m); omega
          exact list_getD_strictAnti_inj vals hValsPw h1Lt h2Lt hAt
        · have hmEq : m = H := by omega
          rw [hmEq]
          have hAll1 : B₁.filter (· ≤ H) = B₁ := Finset.filter_eq_self.mpr (fun x hx => by
            have := Finset.mem_range.mp (hB₁.1 hx); omega)
          have hAll2 : B₂.filter (· ≤ H) = B₂ := Finset.filter_eq_self.mpr (fun x hx => by
            have := Finset.mem_range.mp (hB₂.1 hx); omega)
          rw [hAll1, hAll2, hB₁.2, hB₂.2]
      have hMemIff : ∀ (B : Finset ℕ), B ⊆ Finset.range (H + 1) →
          ∀ m ≤ H, (m ∈ B ↔
            (if m = 0 then 0 else (B.filter (· ≤ m - 1)).card) < (B.filter (· ≤ m)).card) := by
        intro B _ m _
        cases m with
        | zero =>
          simp only [↓reduceIte]
          have hSub0 : B.filter (· ≤ 0) = if 0 ∈ B then {0} else ∅ := by
            ext x
            simp only [Finset.mem_filter]
            split_ifs with h0B
            · simp only [Finset.mem_singleton]
              exact ⟨fun ⟨_, hx0⟩ => by omega, fun hx => by subst hx; exact ⟨h0B, le_rfl⟩⟩
            · simp only [Finset.notMem_empty, iff_false, not_and]
              intro hxB hx0
              have : x = 0 := by omega
              subst this; exact h0B hxB
          rw [hSub0]
          split_ifs with h0B <;> simp [h0B]
        | succ y =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hSplitF : B.filter (· ≤ y + 1) =
              B.filter (· ≤ y) ∪ (if y + 1 ∈ B then {y + 1} else ∅) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_union]
            split_ifs with hyB
            · simp only [Finset.mem_singleton]
              constructor
              · intro ⟨hxB, hxLe⟩
                by_cases hxy : x ≤ y
                · exact Or.inl ⟨hxB, hxy⟩
                · exact Or.inr (by omega)
              · rintro (⟨hxB, hxLe⟩ | rfl)
                · exact ⟨hxB, by omega⟩
                · exact ⟨hyB, le_rfl⟩
            · simp only [Finset.notMem_empty, or_false]
              refine ⟨fun ⟨hxB, hxLe⟩ => ⟨hxB, ?_⟩, fun ⟨hxB, hxLe⟩ => ⟨hxB, by omega⟩⟩
              by_contra hGt
              have : x = y + 1 := by omega
              subst this; exact hyB hxB
          have hDisjF : Disjoint (B.filter (· ≤ y)) (if y + 1 ∈ B then {y + 1} else ∅) := by
            split_ifs with hyB
            · simp only [Finset.disjoint_singleton_right, Finset.mem_filter]; omega
            · exact Finset.disjoint_empty_right _
          rw [hSplitF, Finset.card_union_of_disjoint hDisjF]
          split_ifs with hyB <;> simp [hyB]
      ext x
      by_cases hxLe : x ≤ H
      · rw [hMemIff B₁ hB₁.1 x hxLe, hMemIff B₂ hB₂.1 x hxLe, hCountEq x hxLe]
        split_ifs with hx0
        · rfl
        · rw [hCountEq (x - 1) (by omega)]
      · constructor
        · intro hx1; have := Finset.mem_range.mp (hB₁.1 hx1); omega
        · intro hx2; have := Finset.mem_range.mp (hB₂.1 hx2); omega
    have hBarsCard : Bars.card = (H + 1).choose (p + 1) := by
      simp [Bars, Finset.card_powersetCard, Finset.card_range]
    rw [← hBarsCard]
    exact Finset.card_le_card_of_injOn barProf hMaps hInj
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma weightedFiberSum_le_subtree (H k_a : ℕ) :
    ∀ (d m : ℕ) (tr : MaskTree) (req : List ℕ),
      tr.checkDepth d = true →
      1 ≤ m →
      m + d = k_a + 1 →
      req.Pairwise (· < ·) →
      (∀ x ∈ req, 1 ≤ x ∧ x < m) →
      tr.weightedFiberSum H req.length ≤
        ∑ a ∈ (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req m),
          tr.evalPred (profileHasVal a) m
  | 0, m, .leaf w, req, _, _, hmd, hPw, hBnd => by
    have hmEq : m = k_a + 1 := by omega
    subst hmEq
    let Fib := (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req (k_a + 1))
    have hFibEq : Fib = (antitoneProfiles (k_a + 1) H).filter
        (fun a => ∀ i : ℕ, 1 ≤ i → i ≤ k_a → (profileHasVal a i = true ↔ i ∈ req)) := by
      ext a
      simp only [Fib, Finset.mem_filter, MatchesSignature]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i hi1 hi2 => h2 i hi1 (by omega)⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun i hi1 hi2 => h2 i hi1 (by omega)⟩⟩
    have hCard := signature_fiber_card_ge H k_a req hPw
      (fun x hx => ⟨(hBnd x hx).1, by have := (hBnd x hx).2; omega⟩)
    rw [← hFibEq] at hCard
    calc (.leaf w : MaskTree).weightedFiberSum H req.length
        = w * (H + 1).choose (req.length + 1) := rfl
      _ ≤ w * Fib.card := Nat.mul_le_mul_left w hCard
      _ = ∑ _a ∈ Fib, w := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ = ∑ a ∈ Fib, (.leaf w : MaskTree).evalPred (profileHasVal a) (k_a + 1) := rfl
  | 0, _, .branch _ _, _, hD, _, _, _, _ => by simp [MaskTree.checkDepth] at hD
  | d + 1, _, .leaf _, _, hD, _, _, _, _ => by simp [MaskTree.checkDepth] at hD
  | d + 1, m, .branch f t, req, hD, hm, hmd, hPw, hBnd => by
    simp only [MaskTree.checkDepth, Bool.and_eq_true] at hD
    let S := (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req m)
    let ST := S.filter (fun a => profileHasVal a m = true)
    let SF := S.filter (fun a => ¬ (profileHasVal a m = true))
    have hSplit : ∑ a ∈ S, (.branch f t : MaskTree).evalPred (profileHasVal a) m =
        (∑ a ∈ ST, (.branch f t : MaskTree).evalPred (profileHasVal a) m) +
        (∑ a ∈ SF, (.branch f t : MaskTree).evalPred (profileHasVal a) m) :=
      (Finset.sum_filter_add_sum_filter_not S (fun a => profileHasVal a m = true) _).symm
    have hSF_eq : SF = (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req (m + 1)) := by
      ext a
      simp only [SF, S, Finset.mem_filter, MatchesSignature]
      constructor
      · rintro ⟨⟨haA, hPr⟩, hNotM⟩
        refine ⟨haA, fun i hi1 hiLt => ?_⟩
        by_cases him : i = m
        · subst him
          exact ⟨fun hT => absurd hT hNotM, fun hIn => by have := (hBnd i hIn).2; omega⟩
        · exact hPr i hi1 (by omega)
      · rintro ⟨haA, hPr1⟩
        refine ⟨⟨haA, fun i hi1 hiLt => hPr1 i hi1 (by omega)⟩, ?_⟩
        intro hT
        have hIn : m ∈ req := (hPr1 m hm (by omega)).mp hT
        have := (hBnd m hIn).2
        omega
    have hST_eq : ST = (antitoneProfiles (k_a + 1) H).filter
        (MatchesSignature (req ++ [m]) (m + 1)) := by
      ext a
      simp only [ST, S, Finset.mem_filter, MatchesSignature, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨⟨haA, hPr⟩, hM⟩
        refine ⟨haA, fun i hi1 hiLt => ?_⟩
        by_cases him : i = m
        · subst him; simp [hM]
        · rw [hPr i hi1 (by omega)]
          exact ⟨fun h => Or.inl h, fun h => h.elim id (fun hEq => absurd hEq him)⟩
      · rintro ⟨haA, hPr1⟩
        refine ⟨⟨haA, fun i hi1 hiLt => ?_⟩, ?_⟩
        · rw [hPr1 i hi1 (by omega)]
          exact ⟨fun h => h.elim id (fun hEq => by omega), fun h => Or.inl h⟩
        · exact (hPr1 m hm (by omega)).mpr (Or.inr rfl)
    have hEvalF : ∀ a ∈ SF,
        (.branch f t : MaskTree).evalPred (profileHasVal a) m =
          f.evalPred (profileHasVal a) (m + 1) := by
      intro a ha
      have hNot : ¬ (profileHasVal a m = true) := (Finset.mem_filter.mp ha).2
      cases hB : profileHasVal a m
      · simp [MaskTree.evalPred, hB]
      · exact absurd hB hNot
    have hEvalT : ∀ a ∈ ST,
        (.branch f t : MaskTree).evalPred (profileHasVal a) m =
          t.evalPred (profileHasVal a) (m + 1) := by
      intro a ha
      have hYes : profileHasVal a m = true := (Finset.mem_filter.mp ha).2
      simp [MaskTree.evalPred, hYes]
    have hPwT : (req ++ [m]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨hPw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy
      exact (hBnd x hx).2
    have hBndT : ∀ x ∈ req ++ [m], 1 ≤ x ∧ x < m + 1 := by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hxR | rfl
      · exact ⟨(hBnd x hxR).1, by have := (hBnd x hxR).2; omega⟩
      · exact ⟨hm, by omega⟩
    have hIH_F := weightedFiberSum_le_subtree H k_a d (m + 1) f req hD.1 (by omega) (by omega) hPw
      (fun x hx => ⟨(hBnd x hx).1, by have := (hBnd x hx).2; omega⟩)
    have hIH_T := weightedFiberSum_le_subtree H k_a d (m + 1) t (req ++ [m]) hD.2
      (by omega) (by omega) hPwT hBndT
    simp only [List.length_append, List.length_singleton] at hIH_T
    rw [Finset.sum_congr rfl hEvalT, Finset.sum_congr rfl hEvalF, hST_eq, hSF_eq] at hSplit
    dsimp only [S] at hSplit
    calc (.branch f t : MaskTree).weightedFiberSum H req.length
        = f.weightedFiberSum H req.length + t.weightedFiberSum H (req.length + 1) := rfl
      _ ≤ (∑ a ∈ (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req (m + 1)),
            f.evalPred (profileHasVal a) (m + 1)) +
          (∑ a ∈ (antitoneProfiles (k_a + 1) H).filter (MatchesSignature (req ++ [m]) (m + 1)),
            t.evalPred (profileHasVal a) (m + 1)) := Nat.add_le_add hIH_F hIH_T
      _ = ∑ a ∈ (antitoneProfiles (k_a + 1) H).filter (MatchesSignature req m),
            (.branch f t : MaskTree).evalPred (profileHasVal a) m := by
        rw [Nat.add_comm]; exact hSplit.symm

lemma weightedFiberSum_le_total (H k_a : ℕ) (tr : MaskTree) (hD : tr.checkDepth k_a = true) :
    tr.weightedFiberSum H 0 ≤
      ∑ a ∈ antitoneProfiles (k_a + 1) H, tr.evalPred (profileHasVal a) 1 := by
  have hSub := weightedFiberSum_le_subtree H k_a k_a 1 tr [] hD le_rfl (by omega)
    List.Pairwise.nil (fun _ hx => nomatch hx)
  have hFilterAll : (antitoneProfiles (k_a + 1) H).filter (MatchesSignature [] 1) =
      antitoneProfiles (k_a + 1) H := by
    refine Finset.filter_eq_self.mpr (fun a _ i hi1 hiLt => by omega)
  rw [hFilterAll] at hSub
  exact hSub

private lemma weightedFiberSum_le_total_sub5 {n : ℕ} (hn : 6 ≤ n)
    (tr : MaskTree) (hD : tr.checkDepth (n - 6) = true) :
    tr.weightedFiberSum (n - 2) 0 ≤
      ∑ a ∈ antitoneProfiles (n - 5) (n - 2), tr.evalPred (profileHasVal a) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 6 := ⟨n - 6, by omega⟩
  exact weightedFiberSum_le_total (k + 6 - 2) k tr hD

/-! ### Part 2: Pointwise Coverage Upper Bound via `maskCovForPred` -/

private lemma sumU2Loop_eq_finset_sum (k_w : ℕ) (predW : ℕ → Bool) (tr : MaskTree) (u₁ : ℕ) :
    ∀ (rem : ℕ),
      sumU2Loop k_w predW tr u₁ rem =
        ∑ j ∈ Finset.range (rem + 1),
          (if Nat.beq (u₁ + 1 + j) (u₁ + 1) || predW (u₁ + 1 + j) then
             tr.evalPred (compressedPred k_w predW u₁ (u₁ + 1 + j)) 1
           else 0)
  | 0 => by simp [sumU2Loop]
  | rem + 1 => by
    rw [Finset.sum_range_succ, ← sumU2Loop_eq_finset_sum k_w predW tr u₁ rem]
    rfl

private lemma sumU1Loop_eq_finset_sum (k_w : ℕ) (hk : 0 < k_w) (predW : ℕ → Bool) (tr : MaskTree) :
    ∀ (m : ℕ), m < k_w →
      sumU1Loop k_w predW tr m =
        ∑ u₁ ∈ Finset.range (m + 1),
          (if u₁ = 0 ∨ predW u₁ = true then
             sumU2Loop k_w predW tr u₁ (k_w - u₁ - 1)
           else 0)
  | 0, _ => by
    simp [sumU1Loop, hk]
  | m + 1, hm => by
    rw [Finset.sum_range_succ, ← sumU1Loop_eq_finset_sum k_w hk predW tr m (by omega)]
    simp only [sumU1Loop, Nat.succ_ne_zero, false_or]
    omega

private lemma pointwise_shift_cov_le_maskCovForPred {n : ℕ} (hn : 7 ≤ n)
    (tr : MaskTree) (hD : tr.checkDepth (n - 6) = true)
    (w : Fin (n - 2) → Fin (n - 3 + 1)) :
    (∑ a ∈ (antitoneProfiles (n - 5) (n - 2)).attach.filter
        (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)),
      tr.evalPred (profileHasVal a.1) 1) ≤
    maskCovForPred (n - 4) (profileHasVal w) tr := by
  let H := n - 2
  let k_a := n - 6
  let k_w := n - 4
  let CovA := (antitoneProfiles (n - 5) (n - 2)).attach.filter
    (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2))
  have hExU : ∀ a ∈ CovA, ∃ u ∈ antitoneProfiles 2 H,
      ∀ r : Fin H, (w r).1 = (a.1 r).1 + (u r).1 := by
    intro a ha
    have hwIm := (Finset.mem_filter.mp ha).2
    rcases Finset.mem_image.mp hwIm with ⟨u, hu, hEq⟩
    refine ⟨u, hu, fun r => ?_⟩
    have hAt := Fin.ext_iff.mp (congrFun hEq r)
    exact hAt.symm
  let pickU (a : {a // a ∈ antitoneProfiles (n - 5) (n - 2)}) : Fin H → Fin 3 :=
    if h : a ∈ CovA then Classical.choose (hExU a h) else fun _ => 0
  let pairOf (a : {a // a ∈ antitoneProfiles (n - 5) (n - 2)}) : ℕ × ℕ :=
    (shiftThreshU1 (fun r => (w r).1) (pickU a),
     shiftThreshU2 (fun r => (w r).1) (pickU a))
  let ValidPairs : Finset (ℕ × ℕ) :=
    ((Finset.range k_w).product (Finset.range (k_w + 1))).filter (fun p =>
      p.1 < p.2 ∧
      (p.1 = 0 ∨ profileHasVal w p.1 = true) ∧
      (p.2 = p.1 + 1 ∨ profileHasVal w p.2 = true))
  have hPairSpec : ∀ a ∈ CovA,
      pairOf a ∈ ValidPairs ∧
      (∀ r : Fin H, (a.1 r).1 = shiftRecover (pairOf a).1 (pairOf a).2 (w r).1) ∧
      tr.evalPred (profileHasVal a.1) 1 =
        tr.evalPred (compressedPred k_w (profileHasVal w) (pairOf a).1 (pairOf a).2) 1 := by
    intro a ha
    have hU := Classical.choose_spec (hExU a ha)
    have hPick : pickU a = Classical.choose (hExU a ha) := dite_eq_left ha
    have haCast : a.1 ∈ antitoneProfiles (n - 5) H := a.2
    obtain ⟨hu1Le, hu12, hu2Le, hu1R, hu2R, hRec⟩ :=
      shift_thresholds_spec haCast hU.1 hU.2
    rw [← hPick] at hu1Le hu12 hu2Le hu1R hu2R hRec
    change (pairOf a).1 ≤ n - 5 at hu1Le
    change (pairOf a).1 < (pairOf a).2 at hu12
    change (pairOf a).2 ≤ n - 5 + 1 at hu2Le
    have hMemVP : pairOf a ∈ ValidPairs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hu12, ?_, ?_⟩
      · exact Finset.mem_range.mpr (by dsimp only [k_w]; omega)
      · exact Finset.mem_range.mpr (by dsimp only [k_w]; omega)
      · rcases hu1R with h0 | ⟨r, hrEq⟩
        · exact Or.inl h0
        · exact Or.inr ((profileHasVal_iff w _).mpr ⟨r, hrEq⟩)
      · rcases hu2R with h1 | ⟨r, hrEq⟩
        · exact Or.inl h1
        · exact Or.inr ((profileHasVal_iff w _).mpr ⟨r, hrEq⟩)
    refine ⟨hMemVP, hRec, ?_⟩
    apply MaskTree.evalPred_congr (n - 6) 1 tr hD
    intro x hx1 hxLt
    apply Bool.eq_iff_iff.mpr
    rw [profileHasVal_iff]
    unfold compressedPred
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, mask_natLt_iff, profileHasVal_iff]
    constructor
    · rintro ⟨r, hrA⟩
      have hRecR := hRec r
      change (a.1 r).1 = shiftRecover (pairOf a).1 (pairOf a).2 (w r).1 at hRecR
      rw [hRecR] at hrA
      unfold shiftRecover at hrA
      have hwBound : (w r).1 ≤ n - 3 := Nat.lt_succ_iff.mp (w r).2
      split_ifs at hrA with h1 h2
      · subst hrA
        exact Or.inl (Or.inl ⟨h1, ⟨r, rfl⟩⟩)
      · have hy : (w r).1 = x + 1 := by omega
        exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, ⟨r, hy⟩⟩)
      · have hy : (w r).1 = x + 2 := by omega
        have hx2Kw : x + 2 ≤ k_w := by dsimp only [k_w]; omega
        exact Or.inr ⟨⟨by omega, hx2Kw⟩, ⟨r, hy⟩⟩
    · rintro ((⟨hxLe, ⟨r, hrW⟩⟩ | ⟨⟨hGt1, hLe2⟩, ⟨r, hrW⟩⟩) | ⟨⟨hGt2, _⟩, ⟨r, hrW⟩⟩)
      · refine ⟨r, ?_⟩
        have hRecR := hRec r
        change (a.1 r).1 = shiftRecover (pairOf a).1 (pairOf a).2 (w r).1 at hRecR
        rw [hRecR, hrW]; unfold shiftRecover; rw [ite_eq_left hxLe]
      · refine ⟨r, ?_⟩
        have hRecR := hRec r
        change (a.1 r).1 = shiftRecover (pairOf a).1 (pairOf a).2 (w r).1 at hRecR
        rw [hRecR, hrW]; unfold shiftRecover
        rw [ite_eq_right (by omega), ite_eq_left hLe2]; omega
      · refine ⟨r, ?_⟩
        have hRecR := hRec r
        change (a.1 r).1 = shiftRecover (pairOf a).1 (pairOf a).2 (w r).1 at hRecR
        rw [hRecR, hrW]; unfold shiftRecover
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  have hInj : Set.InjOn pairOf CovA := by
    intro a₁ ha₁ a₂ ha₂ hEqP
    apply Subtype.ext
    funext r
    apply Fin.ext
    rw [(hPairSpec a₁ ha₁).2.1 r, (hPairSpec a₂ ha₂).2.1 r, hEqP]
  have hSumLeVP :
      (∑ a ∈ CovA, tr.evalPred (profileHasVal a.1) 1) ≤
      ∑ p ∈ ValidPairs, tr.evalPred (compressedPred k_w (profileHasVal w) p.1 p.2) 1 := by
    calc ∑ a ∈ CovA, tr.evalPred (profileHasVal a.1) 1
        = ∑ a ∈ CovA,
            tr.evalPred (compressedPred k_w (profileHasVal w) (pairOf a).1 (pairOf a).2) 1 :=
          Finset.sum_congr rfl (fun a ha => (hPairSpec a ha).2.2)
      _ = ∑ p ∈ CovA.image pairOf,
            tr.evalPred (compressedPred k_w (profileHasVal w) p.1 p.2) 1 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => tr.evalPred (compressedPred k_w (profileHasVal w) p.1 p.2) 1) hInj).symm
      _ ≤ ∑ p ∈ ValidPairs,
            tr.evalPred (compressedPred k_w (profileHasVal w) p.1 p.2) 1 :=
          Finset.sum_le_sum_of_subset (fun p hp => by
            rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
            exact (hPairSpec a ha).1)
  have hVPEqLoop :
      (∑ p ∈ ValidPairs, tr.evalPred (compressedPred k_w (profileHasVal w) p.1 p.2) 1) =
      maskCovForPred k_w (profileHasVal w) tr := by
    have hkwPos : 0 < k_w := by dsimp [k_w]; omega
    have hkwNe0 : k_w ≠ 0 := by omega
    unfold maskCovForPred
    rw [ite_eq_right hkwNe0, sumU1Loop_eq_finset_sum k_w hkwPos (profileHasVal w) tr (k_w - 1) (by omega)]
    have hRangeEq : k_w - 1 + 1 = k_w := by omega
    rw [hRangeEq]
    dsimp only [ValidPairs]
    rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl (fun u₁ hu₁ => ?_)
    have hu₁Lt : u₁ < k_w := Finset.mem_range.mp hu₁
    by_cases hU1Ok : u₁ = 0 ∨ profileHasVal w u₁ = true
    · rw [ite_eq_left hU1Ok, sumU2Loop_eq_finset_sum]
      have hInner :
          (∑ u₂ ∈ Finset.range (k_w + 1),
            if u₁ < u₂ ∧ (u₁ = 0 ∨ profileHasVal w u₁ = true) ∧
               (u₂ = u₁ + 1 ∨ profileHasVal w u₂ = true) then
              tr.evalPred (compressedPred k_w (profileHasVal w) u₁ u₂) 1
            else 0) =
          ∑ j ∈ Finset.range (k_w - u₁ - 1 + 1),
            (if (Nat.beq (u₁ + 1 + j) (u₁ + 1) || profileHasVal w (u₁ + 1 + j)) = true then
              tr.evalPred (compressedPred k_w (profileHasVal w) u₁ (u₁ + 1 + j)) 1
            else 0) := by
        let S_L := (Finset.range (k_w + 1)).filter (fun u₂ =>
          u₁ < u₂ ∧ (u₁ = 0 ∨ profileHasVal w u₁ = true) ∧
          (u₂ = u₁ + 1 ∨ profileHasVal w u₂ = true))
        let S_R := (Finset.range (k_w - u₁ - 1 + 1)).filter (fun j =>
          (Nat.beq (u₁ + 1 + j) (u₁ + 1) || profileHasVal w (u₁ + 1 + j)) = true)
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun u₂ _ => u₂ - (u₁ + 1)) ?_ ?_ ?_ ?_
        · intro u₂ hu₂
          simp only [Finset.mem_filter, Finset.mem_range] at hu₂ ⊢
          rcases hu₂ with ⟨hu₂Lt, h12, _, h2Ok⟩
          refine ⟨by omega, ?_⟩
          have hSubAdd : u₁ + 1 + (u₂ - (u₁ + 1)) = u₂ := by omega
          rw [hSubAdd]
          simp only [Bool.or_eq_true, Nat.beq_eq]
          exact h2Ok
        · intro a₁ ha₁ a₂ ha₂ hEq
          simp only [Finset.mem_filter] at ha₁ ha₂
          omega
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_range, Bool.or_eq_true, Nat.beq_eq] at hj
          refine ⟨u₁ + 1 + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            by omega, hU1Ok, hj.2⟩, by omega⟩
        · intro u₂ hu₂
          simp only [Finset.mem_filter] at hu₂
          have hSubAdd : u₁ + 1 + (u₂ - (u₁ + 1)) = u₂ := by omega
          rw [hSubAdd]
      exact hInner
    · rw [ite_eq_right hU1Ok]
      apply Finset.sum_eq_zero
      intro u₂ _
      rw [ite_eq_right]
      tauto
  dsimp only [CovA, k_w] at hSumLeVP hVPEqLoop
  omega

private lemma listPred_at_append (bs : List Bool) (b : Bool) (y : ℕ) :
    listPred (bs ++ [b]) y =
      if y = bs.length + 1 then b else listPred bs y := by
  induction bs generalizing y with
  | nil =>
    cases y with
    | zero => rfl
    | succ y' =>
      cases y' with
      | zero => simp [listPred]
      | succ y'' => simp [listPred]
  | cons hd tl ih =>
    cases y with
    | zero => simp [listPred]
    | succ y' =>
      cases y' with
      | zero =>
        simp [listPred]
      | succ y'' =>
        dsimp only [List.cons_append, listPred, List.length_cons]
        rw [ih (y'' + 1)]
        have hIff : (y'' + 1 = tl.length + 1) ↔ (y'' + 2 = tl.length + 1 + 1) := by omega
        simp only [hIff]

private lemma checkAllBoolLists_mem (k_w maxCov : ℕ) (tr : MaskTree) :
    ∀ (rem : ℕ) (acc bs : List Bool),
      bs.length = rem →
      checkAllBoolLists k_w maxCov tr rem acc = true →
      maskCovForPred k_w (listPred (bs.reverse ++ acc)) tr ≤ maxCov
  | 0, acc, [], _, hChk => by
    unfold checkAllBoolLists at hChk
    rw [Nat.ble_eq] at hChk
    simpa using hChk
  | 0, _, _ :: _, hLen, _ => by simp at hLen
  | rem + 1, acc, [], hLen, _ => by simp at hLen
  | rem + 1, acc, b :: bs, hLen, hChk => by
    unfold checkAllBoolLists at hChk
    simp only [Bool.and_eq_true] at hChk
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    cases b
    · have hIH := checkAllBoolLists_mem k_w maxCov tr rem (false :: acc) bs hLen hChk.1
      simpa [List.reverse_cons, List.append_assoc] using hIH
    · have hIH := checkAllBoolLists_mem k_w maxCov tr rem (true :: acc) bs hLen hChk.2
      simpa [List.reverse_cons, List.append_assoc] using hIH

private lemma listPred_ofFn (k_w : ℕ) (predW : ℕ → Bool) :
    ∀ (y : ℕ), 1 ≤ y → y ≤ k_w →
      listPred (List.ofFn (fun i : Fin k_w => predW (i.1 + 1))) y = predW y := by
  induction k_w with
  | zero => intro y hy1 hy2; omega
  | succ m ih =>
    intro y hy1 hy2
    have hSnoc : List.ofFn (fun i : Fin (m + 1) => predW (i.1 + 1)) =
        List.ofFn (fun i : Fin m => predW (i.1 + 1)) ++ [predW (m + 1)] := by
      ext idx b
      simp only [List.getElem?_ofFn, List.getElem?_append, List.length_ofFn]
      by_cases hLt : idx < m
      · have hLt2 : idx < m + 1 := by omega
        simp [hLt, hLt2]
      · by_cases hEq : idx = m
        · subst hEq
          simp
        · have hNot1 : ¬ idx < m + 1 := by omega
          have hNot2 : ¬ idx - m < 1 := by omega
          simp [hLt, hNot1, show idx - m ≠ 0 by omega]
    rw [hSnoc, listPred_at_append, List.length_ofFn]
    by_cases hyM : y = m + 1
    · simp [hyM]
    · rw [ite_eq_right hyM]
      exact ih y hy1 (by omega)

private lemma maskCovForPred_congr (k_w : ℕ) {p₁ p₂ : ℕ → Bool} (tr : MaskTree)
    (hD : tr.checkDepth (k_w - 2) = true)
    (hEq : ∀ y : ℕ, 1 ≤ y → y ≤ k_w → p₁ y = p₂ y) :
    maskCovForPred k_w p₁ tr = maskCovForPred k_w p₂ tr := by
  by_cases hk0 : k_w = 0
  · simp [maskCovForPred, hk0]
  · have hPos : 0 < k_w := by omega
    unfold maskCovForPred
    rw [ite_eq_right hk0, ite_eq_right hk0,
      sumU1Loop_eq_finset_sum k_w hPos p₁ tr (k_w - 1) (by omega),
      sumU1Loop_eq_finset_sum k_w hPos p₂ tr (k_w - 1) (by omega)]
    refine Finset.sum_congr rfl (fun u₁ hu₁ => ?_)
    have hu₁Lt : u₁ < k_w := by have := Finset.mem_range.mp hu₁; omega
    have hCond1 : (u₁ = 0 ∨ p₁ u₁ = true) ↔ (u₁ = 0 ∨ p₂ u₁ = true) := by
      by_cases hu0 : u₁ = 0
      · simp [hu0]
      · rw [hEq u₁ (by omega) (by omega)]
    by_cases hC1 : u₁ = 0 ∨ p₁ u₁ = true
    · have hC2 : u₁ = 0 ∨ p₂ u₁ = true := hCond1.mp hC1
      rw [ite_eq_left hC1, ite_eq_left hC2, sumU2Loop_eq_finset_sum, sumU2Loop_eq_finset_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjLt : j < k_w - u₁ - 1 + 1 := Finset.mem_range.mp hj
      have hu₂Bnd1 : 1 ≤ u₁ + 1 + j := by omega
      have hu₂Bnd2 : u₁ + 1 + j ≤ k_w := by omega
      rw [hEq (u₁ + 1 + j) hu₂Bnd1 hu₂Bnd2]
      split_ifs
      · apply MaskTree.evalPred_congr (k_w - 2) 1 tr hD
        intro x hx1 hxLt
        unfold compressedPred
        have hxB : x ≤ k_w := by omega
        rw [hEq x hx1 hxB]
        by_cases hx1B : x + 1 ≤ k_w
        · rw [hEq (x + 1) (by omega) hx1B]
          by_cases hx2B : x + 2 ≤ k_w
          · rw [hEq (x + 2) (by omega) hx2B]
          · have hBleFalse : Nat.ble (x + 2) k_w = false := by
              cases hb : Nat.ble (x + 2) k_w
              · rfl
              · exfalso; exact hx2B (Nat.ble_eq.mp hb)
            simp [hBleFalse]
        · have hu2Le : u₁ + 1 + j ≤ k_w := hu₂Bnd2
          have hBle1 : Nat.ble (x + 1) (u₁ + 1 + j) = false := by
            cases hb : Nat.ble (x + 1) (u₁ + 1 + j)
            · rfl
            · exfalso; have := Nat.ble_eq.mp hb; omega
          have hBle2 : Nat.ble (x + 2) k_w = false := by
            cases hb : Nat.ble (x + 2) k_w
            · rfl
            · exfalso; have := Nat.ble_eq.mp hb; omega
          simp [hBle1, hBle2]
      · rfl
    · have hC2 : ¬ (u₁ = 0 ∨ p₂ u₁ = true) := fun h => hC1 (hCond1.mpr h)
      rw [ite_eq_right hC1, ite_eq_right hC2]

/-- **Master Parametric Soundness Theorem for Subset-Mask Quotient Shift Certificates (`n ≥ 7`)**:
If `verifyMaskShift n tr maxCov saving = true`, then every configuration
`AvoidsCapAndGon n (n - 1) cfg` has at most `C(2n - 5, n - 2) - (saving + 1)` points. -/
theorem verifyMaskShift_sound {n : ℕ} (_hn7 : 7 ≤ n)
    {tr : MaskTree} {maxCov saving : ℕ}
    (hVer : verifyMaskShift n tr maxCov saving = true)
    {N : ℕ} {cfg : OrderedPlanarConfig N} (hAvoid : AvoidsCapAndGon n (n - 1) cfg) :
    N ≤ (2 * n - 5).choose (n - 2) - (saving + 1) := by
  unfold verifyMaskShift at hVer
  dsimp only at hVer
  simp only [Bool.and_eq_true, Nat.ble_eq, mask_natLt_iff] at hVer
  have hn : 7 ≤ n := hVer.1.1.1
  have hMaxPos : 0 < maxCov := hVer.1.1.2
  have hDepth : tr.checkDepth (n - 6) = true := hVer.1.2
  have hStrictMul : saving * maxCov < (n - 2) * tr.weightedFiberSum (n - 2) 0 := hVer.2.1
  have hAllBools : checkAllBoolLists (n - 4) maxCov tr (n - 4) [] = true := hVer.2.2
  let U := antitoneProfiles (n - 3) (n - 2)
  let prof := projectiveProfile cfg (by omega) hAvoid
  have hProfMem := (projectiveProfile_mem_and_step cfg (by omega) hAvoid).1
  have hProfInj := projectiveProfile_injective cfg (by omega) hAvoid
  let occ : Finset (Fin (n - 2) → Fin (n - 3 + 1)) := Finset.univ.image prof
  have hOccCard : occ.card = N := by
    rw [Finset.card_image_of_injective _ hProfInj, Finset.card_univ, Fintype.card_fin]
  have hOccSub : occ ⊆ U := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨v, _, rfl⟩; exact hProfMem v
  let Miss := U \ occ
  let ASet := antitoneProfiles (n - 5) (n - 2)
  -- 1. Lower bound via weightedFiberSum_le_total + missing_in_projBlock_ge:
  have hFibLe : tr.weightedFiberSum (n - 2) 0 ≤
      ∑ a ∈ ASet, tr.evalPred (profileHasVal a) 1 :=
    weightedFiberSum_le_total_sub5 (by omega) tr hDepth
  have hDoubleCount :
      (n - 2) * (∑ a ∈ ASet, tr.evalPred (profileHasVal a) 1) ≤
      ∑ w ∈ Miss, ∑ a ∈ ASet.attach.filter
        (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)),
        tr.evalPred (profileHasVal a.1) 1 := by
    have hAttachSum :
        ∑ a ∈ ASet, tr.evalPred (profileHasVal a) 1 =
        ∑ a ∈ ASet.attach, tr.evalPred (profileHasVal a.1) 1 :=
      (Finset.sum_attach ASet (fun a => tr.evalPred (profileHasVal a) 1)).symm
    rw [hAttachSum, Finset.mul_sum]
    have hSwap :
        (∑ w ∈ Miss, ∑ a ∈ ASet.attach.filter
          (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)),
          tr.evalPred (profileHasVal a.1) 1) =
        ∑ a ∈ ASet.attach,
          (Miss ∩ projBlockImage (projShiftBlock n hn a.1 a.2)).card *
            tr.evalPred (profileHasVal a.1) 1 := by
      trans (∑ w ∈ Miss, ∑ a ∈ ASet.attach,
        if w ∈ projBlockImage (projShiftBlock n hn a.1 a.2) then
          tr.evalPred (profileHasVal a.1) 1
        else 0)
      · refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.sum_filter]
        have hF : Miss.filter (fun w => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)) =
            Miss ∩ projBlockImage (projShiftBlock n hn a.1 a.2) := by
          ext w; simp
        rw [hF, Finset.sum_const, smul_eq_mul]
    rw [hSwap]
    refine Finset.sum_le_sum (fun a _ => ?_)
    exact Nat.mul_le_mul_right _
      (missing_in_projBlock_ge (by omega) hAvoid (projShiftBlock n hn a.1 a.2))
  -- 2. Upper bound for every w ∈ Miss:
  have hPtwise : ∀ w ∈ Miss,
      (∑ a ∈ ASet.attach.filter
        (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)),
        tr.evalPred (profileHasVal a.1) 1) ≤ maxCov := by
    intro w _
    dsimp only [ASet]
    have h1 := pointwise_shift_cov_le_maskCovForPred hn tr hDepth w
    let bs := (List.ofFn (fun i : Fin (n - 4) => profileHasVal w (i.1 + 1))).reverse
    have hbsLen : bs.length = n - 4 := by simp [bs]
    have hChk := checkAllBoolLists_mem (n - 4) maxCov tr (n - 4) [] bs hbsLen hAllBools
    simp only [bs, List.reverse_reverse, List.append_nil] at hChk
    have hSub2 : (n - 4) - 2 = n - 6 := by omega
    have hCongr := maskCovForPred_congr (n - 4) tr (by rwa [hSub2])
      (fun y hy1 hy2 => (listPred_ofFn (n - 4) (profileHasVal w) y hy1 hy2).symm)
    rw [hCongr] at h1
    exact le_trans h1 hChk
  have hTotalLe :
      (n - 2) * tr.weightedFiberSum (n - 2) 0 ≤ Miss.card * maxCov := by
    calc (n - 2) * tr.weightedFiberSum (n - 2) 0
        ≤ (n - 2) * (∑ a ∈ ASet, tr.evalPred (profileHasVal a) 1) :=
          Nat.mul_le_mul_left _ hFibLe
      _ ≤ ∑ w ∈ Miss, ∑ a ∈ ASet.attach.filter
            (fun a => w ∈ projBlockImage (projShiftBlock n hn a.1 a.2)),
            tr.evalPred (profileHasVal a.1) 1 := hDoubleCount
      _ ≤ ∑ _w ∈ Miss, maxCov := Finset.sum_le_sum hPtwise
      _ = Miss.card * maxCov := by simp
  have hMissGt : saving < Miss.card := by
    by_contra hLe
    have : Miss.card * maxCov ≤ saving * maxCov := Nat.mul_le_mul_right maxCov (by omega)
    omega
  have hSplit : U.card = occ.card + Miss.card := by
    have hInter : U ∩ occ = occ := Finset.inter_eq_right.mpr hOccSub
    have h1 := Finset.card_inter_add_card_sdiff U occ
    rw [hInter] at h1
    exact h1.symm
  have hUCard : U.card = (2 * n - 5).choose (n - 2) := by
    have hC := card_antitoneProfiles (n - 3) (n - 2)
    have hSum : (n - 3) + (n - 2) = 2 * n - 5 := by omega
    rw [hSum] at hC
    exact hC
  omega

/-! ## Section E: Certified Explicit Upper Bounds for `10 ≤ n ≤ 14` -/

def maskTree10 : MaskTree :=
  (.branch (.branch (.branch (.branch (.leaf 2460) (.leaf 992)) (.branch (.leaf 1270) (.leaf 556))) (.branch (.branch (.leaf 1270) (.leaf 635)) (.branch (.leaf 635) (.leaf 357)))) (.branch (.branch (.branch (.leaf 992) (.leaf 556)) (.branch (.leaf 635) (.leaf 357))) (.branch (.branch (.leaf 556) (.leaf 357)) (.branch (.leaf 357) (.leaf 238)))))

theorem verifyMaskShift_cert10 :
    verifyMaskShift 10 maskTree10 5002 1111 = true := by
  decide +kernel

/-- **Direct Projective Bound for `n = 10` (`Q_10 ≤ 5323`)**:
Every abscissa-ordered planar configuration avoiding `9`-caps and convex `10`-gons has
at most `5323` points. -/
theorem projective_10_le_5323 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 10 9 cfg) :
    N ≤ 5323 := by
  have h := verifyMaskShift_sound (n := 10) (by decide) verifyMaskShift_cert10 hAvoid
  have hVal : (2 * 10 - 5).choose (10 - 2) - (1111 + 1) = 5323 := by decide
  rwa [hVal] at h

/-- **Sharpened Explicit Convex `10`-Gon Upper Bound (`ES(10) ≤ 5325`)** via direct
projective subset-mask shift-block compression. -/
theorem erdos_szekeres_10_le_5325 : ErdosSzekeresForcing 10 5325 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (5323 + 1), ¬ AvoidsCapAndGon 10 (10 - 1) cfg := by
    intro cfg hAv
    have := projective_10_le_5323 hAv
    omega
  exact projective_root_reduction (n := 10) (Q := 5323) (by decide) hQ

def maskTree11 : MaskTree :=
  (.branch (.branch (.branch (.branch (.branch (.leaf 49201) (.leaf 19694)) (.branch (.leaf 24714) (.leaf 11411))) (.branch (.branch (.leaf 25979) (.leaf 13142)) (.branch (.leaf 13142) (.leaf 6685)))) (.branch (.branch (.branch (.leaf 24714) (.leaf 13142)) (.branch (.leaf 12876) (.leaf 8083))) (.branch (.branch (.leaf 13142) (.leaf 8083)) (.branch (.leaf 8083) (.leaf 4793))))) (.branch (.branch (.branch (.branch (.leaf 19694) (.leaf 11411)) (.branch (.leaf 13142) (.leaf 6685))) (.branch (.branch (.leaf 13142) (.leaf 8083)) (.branch (.leaf 8083) (.leaf 4793)))) (.branch (.branch (.branch (.leaf 11411) (.leaf 6685)) (.branch (.leaf 8083) (.leaf 4793))) (.branch (.branch (.leaf 6685) (.leaf 4793)) (.branch (.leaf 4793) (.leaf 3571))))))

theorem verifyMaskShift_cert11 :
    verifyMaskShift 11 maskTree11 100002 3902 = true := by
  decide +kernel

/-- **Direct Projective Bound for `n = 11` (`Q_11 ≤ 20407`)**:
Every abscissa-ordered planar configuration avoiding `10`-caps and convex `11`-gons has
at most `20407` points. -/
theorem projective_11_le_20407 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 11 10 cfg) :
    N ≤ 20407 := by
  have h := verifyMaskShift_sound (n := 11) (by decide) verifyMaskShift_cert11 hAvoid
  have hVal : (2 * 11 - 5).choose (11 - 2) - (3902 + 1) = 20407 := by decide
  rwa [hVal] at h

/-- **Sharpened Explicit Convex `11`-Gon Upper Bound (`ES(11) ≤ 20409`)** via direct
projective subset-mask shift-block compression. -/
theorem erdos_szekeres_11_le_20409 : ErdosSzekeresForcing 11 20409 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (20407 + 1), ¬ AvoidsCapAndGon 11 (11 - 1) cfg := by
    intro cfg hAv
    have := projective_11_le_20407 hAv
    omega
  exact projective_root_reduction (n := 11) (Q := 20407) (by decide) hQ

def maskTree12 : MaskTree :=
  (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 49167) (.leaf 19876)) (.branch (.leaf 24716) (.leaf 11081))) (.branch (.branch (.leaf 26577) (.leaf 12653)) (.branch (.leaf 12653) (.leaf 7130)))) (.branch (.branch (.branch (.leaf 26577) (.leaf 12741)) (.branch (.leaf 14182) (.leaf 7752))) (.branch (.branch (.leaf 12741) (.leaf 7752)) (.branch (.leaf 7752) (.leaf 4997))))) (.branch (.branch (.branch (.branch (.leaf 24716) (.leaf 12653)) (.branch (.leaf 14182) (.leaf 7752))) (.branch (.branch (.leaf 14182) (.leaf 8550)) (.branch (.leaf 8550) (.leaf 5267)))) (.branch (.branch (.branch (.leaf 12653) (.leaf 7752)) (.branch (.leaf 8550) (.leaf 5267))) (.branch (.branch (.leaf 7752) (.leaf 5267)) (.branch (.leaf 5267) (.leaf 3715)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 19876) (.leaf 11081)) (.branch (.leaf 12653) (.leaf 7130))) (.branch (.branch (.leaf 12741) (.leaf 7752)) (.branch (.leaf 7752) (.leaf 4997)))) (.branch (.branch (.branch (.leaf 12653) (.leaf 7752)) (.branch (.leaf 8550) (.leaf 5267))) (.branch (.branch (.leaf 7752) (.leaf 5267)) (.branch (.leaf 5267) (.leaf 3715))))) (.branch (.branch (.branch (.branch (.leaf 11081) (.leaf 7130)) (.branch (.leaf 7752) (.leaf 4997))) (.branch (.branch (.leaf 7752) (.leaf 5267)) (.branch (.leaf 5267) (.leaf 3715)))) (.branch (.branch (.branch (.leaf 7130) (.leaf 4997)) (.branch (.leaf 5267) (.leaf 3715))) (.branch (.branch (.leaf 4997) (.leaf 3715)) (.branch (.leaf 3715) (.leaf 2748)))))))

theorem verifyMaskShift_cert12 :
    verifyMaskShift 12 maskTree12 100003 13818 = true := by
  decide +kernel

/-- **Direct Projective Bound for `n = 12` (`Q_12 ≤ 78559`)**:
Every abscissa-ordered planar configuration avoiding `11`-caps and convex `12`-gons has
at most `78559` points. -/
theorem projective_12_le_78559 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 12 11 cfg) :
    N ≤ 78559 := by
  have h := verifyMaskShift_sound (n := 12) (by decide) verifyMaskShift_cert12 hAvoid
  have hVal : (2 * 12 - 5).choose (12 - 2) - (13818 + 1) = 78559 := by decide
  rwa [hVal] at h

/-- **Sharpened Explicit Convex `12`-Gon Upper Bound (`ES(12) ≤ 78561`)** via direct
projective subset-mask shift-block compression. -/
theorem erdos_szekeres_12_le_78561 : ErdosSzekeresForcing 12 78561 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (78559 + 1), ¬ AvoidsCapAndGon 12 (12 - 1) cfg := by
    intro cfg hAv
    have := projective_12_le_78559 hAv
    omega
  exact projective_root_reduction (n := 12) (Q := 78559) (by decide) hQ

def maskTree13 : MaskTree :=
  (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 491674) (.leaf 198771)) (.branch (.leaf 246331) (.leaf 110783))) (.branch (.branch (.leaf 265433) (.leaf 126667)) (.branch (.leaf 126667) (.leaf 71336)))) (.branch (.branch (.branch (.leaf 255721) (.leaf 128584)) (.branch (.leaf 143221) (.leaf 77215))) (.branch (.branch (.leaf 128584) (.leaf 77215)) (.branch (.leaf 77215) (.leaf 49954))))) (.branch (.branch (.branch (.branch (.leaf 265433) (.leaf 128584)) (.branch (.leaf 166263) (.leaf 75513))) (.branch (.branch (.leaf 166263) (.leaf 84423)) (.branch (.leaf 84423) (.leaf 53055)))) (.branch (.branch (.branch (.leaf 128584) (.leaf 75513)) (.branch (.leaf 84423) (.leaf 53055))) (.branch (.branch (.leaf 75513) (.leaf 53055)) (.branch (.leaf 53055) (.leaf 36868)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 246331) (.leaf 126667)) (.branch (.leaf 143221) (.leaf 77215))) (.branch (.branch (.leaf 166263) (.leaf 84423)) (.branch (.leaf 84423) (.leaf 53055)))) (.branch (.branch (.branch (.leaf 143221) (.leaf 84423)) (.branch (.leaf 85425) (.leaf 57287))) (.branch (.branch (.leaf 84423) (.leaf 57287)) (.branch (.leaf 57287) (.leaf 37855))))) (.branch (.branch (.branch (.branch (.leaf 126667) (.leaf 77215)) (.branch (.leaf 84423) (.leaf 53055))) (.branch (.branch (.leaf 84423) (.leaf 57287)) (.branch (.leaf 57287) (.leaf 37855)))) (.branch (.branch (.branch (.leaf 77215) (.leaf 53055)) (.branch (.leaf 57287) (.leaf 37855))) (.branch (.branch (.leaf 53055) (.leaf 37855)) (.branch (.leaf 37855) (.leaf 29486))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 198771) (.leaf 110783)) (.branch (.leaf 126667) (.leaf 71336))) (.branch (.branch (.leaf 128584) (.leaf 77215)) (.branch (.leaf 77215) (.leaf 49954)))) (.branch (.branch (.branch (.leaf 128584) (.leaf 75513)) (.branch (.leaf 84423) (.leaf 53055))) (.branch (.branch (.leaf 75513) (.leaf 53055)) (.branch (.leaf 53055) (.leaf 36868))))) (.branch (.branch (.branch (.branch (.leaf 126667) (.leaf 77215)) (.branch (.leaf 84423) (.leaf 53055))) (.branch (.branch (.leaf 84423) (.leaf 57287)) (.branch (.leaf 57287) (.leaf 37855)))) (.branch (.branch (.branch (.leaf 77215) (.leaf 53055)) (.branch (.leaf 57287) (.leaf 37855))) (.branch (.branch (.leaf 53055) (.leaf 37855)) (.branch (.leaf 37855) (.leaf 29486)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 110783) (.leaf 71336)) (.branch (.leaf 77215) (.leaf 49954))) (.branch (.branch (.leaf 75513) (.leaf 53055)) (.branch (.leaf 53055) (.leaf 36868)))) (.branch (.branch (.branch (.leaf 77215) (.leaf 53055)) (.branch (.leaf 57287) (.leaf 37855))) (.branch (.branch (.leaf 53055) (.leaf 37855)) (.branch (.leaf 37855) (.leaf 29486))))) (.branch (.branch (.branch (.branch (.leaf 71336) (.leaf 49954)) (.branch (.leaf 53055) (.leaf 36868))) (.branch (.branch (.leaf 53055) (.leaf 37855)) (.branch (.leaf 37855) (.leaf 29486)))) (.branch (.branch (.branch (.leaf 49954) (.leaf 36868)) (.branch (.leaf 37855) (.leaf 29486))) (.branch (.branch (.leaf 36868) (.leaf 29486)) (.branch (.leaf 29486) (.leaf 19377))))))))

theorem verifyMaskShift_cert13 :
    verifyMaskShift 13 maskTree13 1000007 49421 = true := by
  decide +kernel

/-- **Direct Projective Bound for `n = 13` (`Q_13 ≤ 303294`)**:
Every abscissa-ordered planar configuration avoiding `12`-caps and convex `13`-gons has
at most `303294` points. -/
theorem projective_13_le_303294 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 13 12 cfg) :
    N ≤ 303294 := by
  have h := verifyMaskShift_sound (n := 13) (by decide) verifyMaskShift_cert13 hAvoid
  have hVal : (2 * 13 - 5).choose (13 - 2) - (49421 + 1) = 303294 := by decide
  rwa [hVal] at h

/-- **Sharpened Explicit Convex `13`-Gon Upper Bound (`ES(13) ≤ 303296`)** via direct
projective subset-mask shift-block compression. -/
theorem erdos_szekeres_13_le_303296 : ErdosSzekeresForcing 13 303296 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (303294 + 1), ¬ AvoidsCapAndGon 13 (13 - 1) cfg := by
    intro cfg hAv
    have := projective_13_le_303294 hAv
    omega
  exact projective_root_reduction (n := 13) (Q := 303294) (by decide) hQ

def maskTree14 : MaskTree :=
  (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 4916737) (.leaf 1987662)) (.branch (.leaf 2476351) (.leaf 1107939))) (.branch (.branch (.leaf 2668132) (.leaf 1267219)) (.branch (.leaf 1267219) (.leaf 713197)))) (.branch (.branch (.branch (.leaf 2622983) (.leaf 1269185)) (.branch (.leaf 1404922) (.leaf 772909))) (.branch (.branch (.leaf 1269185) (.leaf 772909)) (.branch (.leaf 772909) (.leaf 499578))))) (.branch (.branch (.branch (.branch (.leaf 2622983) (.leaf 1259914)) (.branch (.leaf 1555937) (.leaf 772955))) (.branch (.branch (.leaf 1555937) (.leaf 851498)) (.branch (.leaf 851498) (.leaf 527251)))) (.branch (.branch (.branch (.leaf 1259914) (.leaf 772955)) (.branch (.leaf 851498) (.leaf 527251))) (.branch (.branch (.leaf 772955) (.leaf 527251)) (.branch (.leaf 527251) (.leaf 370136)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 2668132) (.leaf 1269185)) (.branch (.leaf 1555937) (.leaf 772955))) (.branch (.branch (.leaf 1580273) (.leaf 858713)) (.branch (.leaf 858713) (.leaf 528025)))) (.branch (.branch (.branch (.leaf 1555937) (.leaf 858713)) (.branch (.leaf 912012) (.leaf 561124))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515))))) (.branch (.branch (.branch (.branch (.leaf 1269185) (.leaf 772955)) (.branch (.leaf 858713) (.leaf 528025))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515)))) (.branch (.branch (.branch (.leaf 772955) (.leaf 528025)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 528025) (.leaf 385515)) (.branch (.leaf 385515) (.leaf 285506))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 2476351) (.leaf 1267219)) (.branch (.leaf 1404922) (.leaf 772909))) (.branch (.branch (.leaf 1555937) (.leaf 851498)) (.branch (.leaf 851498) (.leaf 527251)))) (.branch (.branch (.branch (.leaf 1555937) (.leaf 858713)) (.branch (.leaf 912012) (.leaf 561124))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515))))) (.branch (.branch (.branch (.branch (.leaf 1404922) (.leaf 851498)) (.branch (.leaf 912012) (.leaf 561124))) (.branch (.branch (.leaf 912012) (.leaf 597042)) (.branch (.leaf 597042) (.leaf 402958)))) (.branch (.branch (.branch (.leaf 851498) (.leaf 561124)) (.branch (.leaf 597042) (.leaf 402958))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1267219) (.leaf 772909)) (.branch (.leaf 851498) (.leaf 527251))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515)))) (.branch (.branch (.branch (.leaf 851498) (.leaf 561124)) (.branch (.leaf 597042) (.leaf 402958))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590))))) (.branch (.branch (.branch (.branch (.leaf 772909) (.leaf 527251)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590)))) (.branch (.branch (.branch (.leaf 527251) (.leaf 385515)) (.branch (.leaf 402958) (.leaf 293590))) (.branch (.branch (.leaf 385515) (.leaf 293590)) (.branch (.leaf 293590) (.leaf 228597)))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 1987662) (.leaf 1107939)) (.branch (.leaf 1267219) (.leaf 713197))) (.branch (.branch (.leaf 1269185) (.leaf 772909)) (.branch (.leaf 772909) (.leaf 499578)))) (.branch (.branch (.branch (.leaf 1259914) (.leaf 772955)) (.branch (.leaf 851498) (.leaf 527251))) (.branch (.branch (.leaf 772955) (.leaf 527251)) (.branch (.leaf 527251) (.leaf 370136))))) (.branch (.branch (.branch (.branch (.leaf 1269185) (.leaf 772955)) (.branch (.leaf 858713) (.leaf 528025))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515)))) (.branch (.branch (.branch (.leaf 772955) (.leaf 528025)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 528025) (.leaf 385515)) (.branch (.leaf 385515) (.leaf 285506)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 1267219) (.leaf 772909)) (.branch (.leaf 851498) (.leaf 527251))) (.branch (.branch (.leaf 858713) (.leaf 561124)) (.branch (.leaf 561124) (.leaf 385515)))) (.branch (.branch (.branch (.leaf 851498) (.leaf 561124)) (.branch (.leaf 597042) (.leaf 402958))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590))))) (.branch (.branch (.branch (.branch (.leaf 772909) (.leaf 527251)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590)))) (.branch (.branch (.branch (.leaf 527251) (.leaf 385515)) (.branch (.leaf 402958) (.leaf 293590))) (.branch (.branch (.leaf 385515) (.leaf 293590)) (.branch (.leaf 293590) (.leaf 228597))))))) (.branch (.branch (.branch (.branch (.branch (.branch (.leaf 1107939) (.leaf 713197)) (.branch (.leaf 772909) (.leaf 499578))) (.branch (.branch (.leaf 772955) (.leaf 527251)) (.branch (.leaf 527251) (.leaf 370136)))) (.branch (.branch (.branch (.leaf 772955) (.leaf 528025)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 528025) (.leaf 385515)) (.branch (.leaf 385515) (.leaf 285506))))) (.branch (.branch (.branch (.branch (.leaf 772909) (.leaf 527251)) (.branch (.leaf 561124) (.leaf 385515))) (.branch (.branch (.leaf 561124) (.leaf 402958)) (.branch (.leaf 402958) (.leaf 293590)))) (.branch (.branch (.branch (.leaf 527251) (.leaf 385515)) (.branch (.leaf 402958) (.leaf 293590))) (.branch (.branch (.leaf 385515) (.leaf 293590)) (.branch (.leaf 293590) (.leaf 228597)))))) (.branch (.branch (.branch (.branch (.branch (.leaf 713197) (.leaf 499578)) (.branch (.leaf 527251) (.leaf 370136))) (.branch (.branch (.leaf 528025) (.leaf 385515)) (.branch (.leaf 385515) (.leaf 285506)))) (.branch (.branch (.branch (.leaf 527251) (.leaf 385515)) (.branch (.leaf 402958) (.leaf 293590))) (.branch (.branch (.leaf 385515) (.leaf 293590)) (.branch (.leaf 293590) (.leaf 228597))))) (.branch (.branch (.branch (.branch (.leaf 499578) (.leaf 370136)) (.branch (.leaf 385515) (.leaf 285506))) (.branch (.branch (.leaf 385515) (.leaf 293590)) (.branch (.leaf 293590) (.leaf 228597)))) (.branch (.branch (.branch (.leaf 370136) (.leaf 285506)) (.branch (.leaf 293590) (.leaf 228597))) (.branch (.branch (.leaf 285506) (.leaf 228597)) (.branch (.leaf 228597) (.leaf 177051)))))))))

theorem verifyMaskShift_cert14 :
    verifyMaskShift 14 maskTree14 10000002 177537 = true := by
  decide +kernel

/-- **Direct Projective Bound for `n = 14` (`Q_14 ≤ 1174540`)**:
Every abscissa-ordered planar configuration avoiding `13`-caps and convex `14`-gons has
at most `1174540` points. -/
theorem projective_14_le_1174540 {N : ℕ} {cfg : OrderedPlanarConfig N}
    (hAvoid : AvoidsCapAndGon 14 13 cfg) :
    N ≤ 1174540 := by
  have h := verifyMaskShift_sound (n := 14) (by decide) verifyMaskShift_cert14 hAvoid
  have hVal : (2 * 14 - 5).choose (14 - 2) - (177537 + 1) = 1174540 := by decide
  rwa [hVal] at h

/-- **Sharpened Explicit Convex `14`-Gon Upper Bound (`ES(14) ≤ 1174542`)** via direct
projective subset-mask shift-block compression. -/
theorem erdos_szekeres_14_le_1174542 : ErdosSzekeresForcing 14 1174542 := by
  have hQ : ∀ cfg : OrderedPlanarConfig (1174540 + 1), ¬ AvoidsCapAndGon 14 (14 - 1) cfg := by
    intro cfg hAv
    have := projective_14_le_1174540 hAv
    omega
  exact projective_root_reduction (n := 14) (Q := 1174540) (by decide) hQ

end TruthMines.Results.PlanarHappyEndingProblem

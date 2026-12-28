module

public import Mathlib.Data.List.Chain
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement

/-!
# Space-Time Syndrome Pebbling Barrier on Dyadic `CNOT` Fanout Trees

Purely combinatorial formalization of the space-time fault weight `dp0`, its `1^m`-symmetrized
norm `treeMu`, exact subadditivity over `(Fin (2^k) → Fin 2)`, the two-step parity induction
proving the minimax pebbling barrier `⌈k / 2⌉` (1-bit steps) and `⌊k / 2⌋` (sibling-pair 2-bit
steps), the antisymmetric low-weight component cut sign `treeCutSign`, and the single-fault
dyadic propagation bound `dp0 ≤ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

/-- Output `X`-syndrome bitstring on `2^k` wires of a height-`k` dyadic `CNOT` fanout tree. -/
abbrev TreeBits (k : ℕ) := Fin (2 ^ k) → Fin 2

/-- The all-ones bitstring `1^{2^k}` on `2^k` wires. -/
def onesBits (k : ℕ) : TreeBits k := fun _ => 1

/-- Standard basis bitstring `e_w` with `1` at wire `w` and `0` elsewhere. -/
def singleBit (k : ℕ) (w : Fin (2 ^ k)) : TreeBits k :=
  fun i => if i = w then 1 else 0

/-- Integer weight (`0` or `1`) of a single `Fin 2` coordinate. -/
def bitWt (b : Fin 2) : ℕ := b.1

@[simp] theorem fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

@[simp] theorem fin2_sub_eq_add (a b : Fin 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> decide

theorem bitWt_add_le (a b : Fin 2) : bitWt (a + b) ≤ bitWt a + bitWt b := by
  fin_cases a <;> fin_cases b <;> decide

theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

theorem fin_two_pow_zero_eq (i : Fin (2 ^ 0)) : i = ⟨0, Nat.one_pos⟩ := by
  apply Fin.ext; have := i.2; omega

theorem map_ne_nil_of_ne_nil {α β : Type*} (f : α → β) {L : List α} (h : L ≠ []) :
    L.map f ≠ [] := by
  cases L with
  | nil => exact absurd rfl h
  | cons _ _ => simp

@[simp] theorem treeBits_add_self {k : ℕ} (x : TreeBits k) : x + x = 0 := by
  funext i; exact fin2_add_self (x i)

theorem onesBits_ne_zero (k : ℕ) : onesBits k ≠ 0 := by
  intro h
  have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  change (1 : Fin 2) = 0 at h0
  exact absurd h0 (by decide)

theorem lt_two_pow_succ_double {k n : ℕ} (h : n < 2 ^ (k + 1)) : n < 2 ^ k + 2 ^ k := by
  rw [Nat.pow_succ] at h; omega

/-! ## 1. Left and right dyadic halves -/

/-- Left half `0 .. 2^k - 1` of a `2^(k+1)`-wire bitstring. -/
def leftHalf {k : ℕ} (x : TreeBits (k + 1)) : TreeBits k :=
  fun i => x ⟨i.1, by rw [Nat.pow_succ]; have := i.2; omega⟩

/-- Right half `2^k .. 2^(k+1) - 1` of a `2^(k+1)`-wire bitstring. -/
def rightHalf {k : ℕ} (x : TreeBits (k + 1)) : TreeBits k :=
  fun i => x ⟨2 ^ k + i.1, by rw [Nat.pow_succ]; have := i.2; omega⟩

/-- Combine left and right `2^k`-wire bitstrings into a `2^(k+1)`-wire bitstring. -/
def joinHalves {k : ℕ} (xL xR : TreeBits k) : TreeBits (k + 1) :=
  fun i =>
    if h : i.1 < 2 ^ k then xL ⟨i.1, h⟩
    else xR ⟨i.1 - 2 ^ k, by have := lt_two_pow_succ_double i.2; omega⟩

@[simp] theorem leftHalf_joinHalves {k : ℕ} (xL xR : TreeBits k) :
    leftHalf (joinHalves xL xR) = xL := by
  funext i
  simp [leftHalf, joinHalves, i.2]

@[simp] theorem rightHalf_joinHalves {k : ℕ} (xL xR : TreeBits k) :
    rightHalf (joinHalves xL xR) = xR := by
  funext i
  have hnot : ¬ (2 ^ k + i.1 < 2 ^ k) := by omega
  simp [rightHalf, joinHalves, hnot]

@[simp] theorem joinHalves_halves {k : ℕ} (x : TreeBits (k + 1)) :
    joinHalves (leftHalf x) (rightHalf x) = x := by
  funext i
  by_cases h : i.1 < 2 ^ k
  · simp [joinHalves, leftHalf, h]
  · simp only [joinHalves, h, ↓reduceDIte, rightHalf]
    congr 1; apply Fin.ext; dsimp; omega

theorem ext_halves {k : ℕ} {x y : TreeBits (k + 1)}
    (hL : leftHalf x = leftHalf y) (hR : rightHalf x = rightHalf y) : x = y := by
  rw [← joinHalves_halves x, ← joinHalves_halves y, hL, hR]

@[simp] theorem leftHalf_zero (k : ℕ) : leftHalf (0 : TreeBits (k + 1)) = 0 := rfl
@[simp] theorem rightHalf_zero (k : ℕ) : rightHalf (0 : TreeBits (k + 1)) = 0 := rfl
@[simp] theorem leftHalf_ones (k : ℕ) : leftHalf (onesBits (k + 1)) = onesBits k := rfl
@[simp] theorem rightHalf_ones (k : ℕ) : rightHalf (onesBits (k + 1)) = onesBits k := rfl

@[simp] theorem leftHalf_add {k : ℕ} (x y : TreeBits (k + 1)) :
    leftHalf (x + y) = leftHalf x + leftHalf y := rfl

@[simp] theorem rightHalf_add {k : ℕ} (x y : TreeBits (k + 1)) :
    rightHalf (x + y) = rightHalf x + rightHalf y := rfl

/-! ## 2. Exact Space-Time Fault Weight Recurrence `(dp0, dp1)` and `treeMu` -/

/-- Root `CNOT` combination of left and right subtree cost pairs `(g0, g1)`. -/
def combinePair (pL pR : ℕ × ℕ) : ℕ × ℕ :=
  (min (min (pL.1 + pR.1) (1 + pL.1 + pR.2)) (min (1 + pL.2 + pR.2) (2 + pL.2 + pR.1)),
   min (min (pL.2 + pR.2) (1 + pL.2 + pR.1)) (min (1 + pL.1 + pR.1) (2 + pL.1 + pR.2)))

/-- Recursive pair `(g0(x), g1(x))` giving minimum space-time `X`-fault count on `T_k` with
incoming root value `0` vs `1`. -/
def dpPair : ∀ k : ℕ, TreeBits k → ℕ × ℕ
  | 0, x => if x ⟨0, Nat.one_pos⟩ = 0 then (0, 1) else (1, 0)
  | k + 1, x => combinePair (dpPair k (leftHalf x)) (dpPair k (rightHalf x))

/-- Minimum space-time fault weight `g0(x)` on `T_k` starting from `0`. -/
def dp0 {k : ℕ} (x : TreeBits k) : ℕ := (dpPair k x).1

/-- Minimum space-time fault weight `g1(x)` on `T_k` starting from incoming root `1`. -/
def dp1 {k : ℕ} (x : TreeBits k) : ℕ := (dpPair k x).2

/-- Incoming-bit-indexed cost `dpBit a x` (`a ∈ Fin 2`). -/
def dpBit {k : ℕ} (a : Fin 2) (x : TreeBits k) : ℕ :=
  if a = 0 then dp0 x else dp1 x

/-- Symmetrized `1^m`-invariant fault norm `μ_k(x) = min(dp0 x, dp1 x)`. -/
def treeMu {k : ℕ} (x : TreeBits k) : ℕ := min (dp0 x) (dp1 x)

theorem dpPair_zero_level (x : TreeBits 0) :
    dpPair 0 x = if x ⟨0, Nat.one_pos⟩ = 0 then (0, 1) else (1, 0) := rfl

theorem dpPair_succ (k : ℕ) (x : TreeBits (k + 1)) :
    dpPair (k + 1) x = combinePair (dpPair k (leftHalf x)) (dpPair k (rightHalf x)) := rfl

theorem dp0_succ (k : ℕ) (x : TreeBits (k + 1)) :
    dp0 x = (combinePair (dpPair k (leftHalf x)) (dpPair k (rightHalf x))).1 := rfl

theorem dp1_succ (k : ℕ) (x : TreeBits (k + 1)) :
    dp1 x = (combinePair (dpPair k (leftHalf x)) (dpPair k (rightHalf x))).2 := rfl

@[simp] theorem dpPair_zero (k : ℕ) : dpPair k 0 = (0, 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [dpPair, ih, combinePair]

@[simp] theorem dp0_zero (k : ℕ) : dp0 (0 : TreeBits k) = 0 := by
  simp [dp0]

@[simp] theorem dp1_zero (k : ℕ) : dp1 (0 : TreeBits k) = 1 := by
  simp [dp1]

theorem dpPair_compl (k : ℕ) (x : TreeBits k) :
    dpPair k (x + onesBits k) = (dp1 x, dp0 x) := by
  induction k with
  | zero =>
      unfold dp0 dp1
      rw [dpPair_zero_level, dpPair_zero_level]
      rcases fin2_eq_zero_or_one (x ⟨0, Nat.one_pos⟩) with h | h
      · have h1 : (x + onesBits 0) ⟨0, Nat.one_pos⟩ = 1 := by
          change x ⟨0, Nat.one_pos⟩ + 1 = 1; rw [h]; decide
        rw [h, h1]; decide
      · have h1 : (x + onesBits 0) ⟨0, Nat.one_pos⟩ = 0 := by
          change x ⟨0, Nat.one_pos⟩ + 1 = 0; rw [h]; decide
        rw [h, h1]; decide
  | succ k ih =>
      rw [dpPair_succ]
      have hL : leftHalf (x + onesBits (k + 1)) = leftHalf x + onesBits k := rfl
      have hR : rightHalf (x + onesBits (k + 1)) = rightHalf x + onesBits k := rfl
      rw [hL, hR, ih (leftHalf x), ih (rightHalf x), dp0_succ, dp1_succ]
      unfold combinePair dp0 dp1
      ext <;> dsimp

@[simp] theorem dp0_ones (k : ℕ) : dp0 (onesBits k) = 1 := by
  have h := dpPair_compl k 0
  rw [zero_add] at h
  unfold dp0
  rw [h, dp1_zero]

@[simp] theorem dp1_ones (k : ℕ) : dp1 (onesBits k) = 0 := by
  have h := dpPair_compl k 0
  rw [zero_add] at h
  unfold dp1
  rw [h, dp0_zero]

@[simp] theorem treeMu_zero (k : ℕ) : treeMu (0 : TreeBits k) = 0 := by
  simp [treeMu]

@[simp] theorem treeMu_ones (k : ℕ) : treeMu (onesBits k) = 0 := by
  simp [treeMu]

theorem treeMu_compl {k : ℕ} (x : TreeBits k) :
    treeMu (x + onesBits k) = treeMu x := by
  unfold treeMu dp0 dp1
  rw [dpPair_compl]
  dsimp [dp0, dp1]
  exact Nat.min_comm _ _

theorem dp0_pos_of_ne_zero {k : ℕ} {x : TreeBits k} (hx : x ≠ 0) : 1 ≤ dp0 x := by
  induction k with
  | zero =>
      unfold dp0
      rw [dpPair_zero_level]
      by_cases h : x ⟨0, Nat.one_pos⟩ = 0
      · exfalso; apply hx; funext i
        rw [fin_two_pow_zero_eq i]; exact h
      · simp only [h, ↓reduceIte]; omega
  | succ k ih =>
      rw [dp0_succ]
      unfold combinePair
      dsimp
      by_cases hL : leftHalf x = 0
      · have hR : rightHalf x ≠ 0 := fun hR => hx (ext_halves hL hR)
        have := ih hR; unfold dp0 at this; omega
      · have := ih hL; unfold dp0 at this; omega

theorem dp1_pos_of_ne_ones {k : ℕ} {x : TreeBits k} (hx : x ≠ onesBits k) : 1 ≤ dp1 x := by
  have hne : x + onesBits k ≠ 0 := by
    intro h
    have h2 := congrArg (· + onesBits k) h
    simp only [add_assoc, treeBits_add_self, add_zero, zero_add] at h2
    exact hx h2
  have hpos := dp0_pos_of_ne_zero hne
  unfold dp0 at hpos
  rw [dpPair_compl] at hpos
  exact hpos

theorem dp_diff_le_one (k : ℕ) (x : TreeBits k) :
    dp0 x ≤ dp1 x + 1 ∧ dp1 x ≤ dp0 x + 1 := by
  induction k with
  | zero =>
      unfold dp0 dp1
      rw [dpPair_zero_level]
      generalize x ⟨0, Nat.one_pos⟩ = u
      fin_cases u <;> decide
  | succ k ih =>
      have hL := ih (leftHalf x)
      have hR := ih (rightHalf x)
      rw [dp0_succ, dp1_succ]
      unfold combinePair
      unfold dp0 dp1 at hL hR
      dsimp at *
      omega

theorem treeMu_succ_eq {k : ℕ} (x : TreeBits (k + 1)) :
    treeMu x =
      min (min (dp0 (leftHalf x) + dp0 (rightHalf x))
               (dp1 (leftHalf x) + dp1 (rightHalf x)))
          (min (1 + dp0 (leftHalf x) + dp1 (rightHalf x))
               (1 + dp1 (leftHalf x) + dp0 (rightHalf x))) := by
  unfold treeMu
  rw [dp0_succ, dp1_succ]
  unfold combinePair dp0 dp1
  dsimp
  omega

/-! ## 3. Exact Subadditivity of `dp0` and `treeMu` -/

theorem dpBit_eq_choice {k : ℕ} (a : Fin 2) (x : TreeBits (k + 1))
    (e0 e1 : Fin 2) :
    dpBit a x ≤
      bitWt e0 + bitWt e1 +
        dpBit (a + e0) (leftHalf x) + dpBit (a + e0 + e1) (rightHalf x) := by
  fin_cases a <;> fin_cases e0 <;> fin_cases e1 <;>
    · unfold dpBit bitWt
      rw [dp0_succ, dp1_succ]
      unfold combinePair dp0 dp1
      dsimp
      omega

theorem dpBit_exists_choice {k : ℕ} (a : Fin 2) (x : TreeBits (k + 1)) :
    ∃ e0 e1 : Fin 2,
      dpBit a x =
        bitWt e0 + bitWt e1 +
          dpBit (a + e0) (leftHalf x) + dpBit (a + e0 + e1) (rightHalf x) := by
  fin_cases a
  · have h :
      dp0 x = dp0 (leftHalf x) + dp0 (rightHalf x) ∨
      dp0 x = 1 + dp0 (leftHalf x) + dp1 (rightHalf x) ∨
      dp0 x = 1 + dp1 (leftHalf x) + dp1 (rightHalf x) ∨
      dp0 x = 2 + dp1 (leftHalf x) + dp0 (rightHalf x) := by
      rw [dp0_succ]; unfold combinePair dp0 dp1; dsimp; omega
    rcases h with h | h | h | h
    · refine ⟨0, 0, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨0, 1, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨1, 0, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨1, 1, ?_⟩; simp [dpBit, bitWt, h]
  · have h :
      dp1 x = dp1 (leftHalf x) + dp1 (rightHalf x) ∨
      dp1 x = 1 + dp1 (leftHalf x) + dp0 (rightHalf x) ∨
      dp1 x = 1 + dp0 (leftHalf x) + dp0 (rightHalf x) ∨
      dp1 x = 2 + dp0 (leftHalf x) + dp1 (rightHalf x) := by
      rw [dp1_succ]; unfold combinePair dp0 dp1; dsimp; omega
    rcases h with h | h | h | h
    · refine ⟨0, 0, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨0, 1, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨1, 0, ?_⟩; simp [dpBit, bitWt, h]
    · refine ⟨1, 1, ?_⟩; simp [dpBit, bitWt, h]

theorem dpBit_add_le :
    ∀ (k : ℕ) (a b : Fin 2) (x y : TreeBits k),
      dpBit (a + b) (x + y) ≤ dpBit a x + dpBit b y
  | 0, a, b, x, y => by
      have hxy : (x + y) ⟨0, Nat.one_pos⟩ = x ⟨0, Nat.one_pos⟩ + y ⟨0, Nat.one_pos⟩ := rfl
      unfold dpBit dp0 dp1
      rw [dpPair_zero_level, dpPair_zero_level, dpPair_zero_level, hxy]
      generalize x ⟨0, Nat.one_pos⟩ = u
      generalize y ⟨0, Nat.one_pos⟩ = v
      fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> decide
  | k + 1, a, b, x, y => by
      obtain ⟨e0x, e1x, hx⟩ := dpBit_exists_choice a x
      obtain ⟨e0y, e1y, hy⟩ := dpBit_exists_choice b y
      have hchoice := dpBit_eq_choice (a + b) (x + y) (e0x + e0y) (e1x + e1y)
      have heq1 : a + b + (e0x + e0y) = (a + e0x) + (b + e0y) := by abel
      have heq2 : (a + e0x) + (b + e0y) + (e1x + e1y) =
          (a + e0x + e1x) + (b + e0y + e1y) := by abel
      rw [leftHalf_add, rightHalf_add, heq1, heq2] at hchoice
      have ihL := dpBit_add_le k (a + e0x) (b + e0y) (leftHalf x) (leftHalf y)
      have ihR := dpBit_add_le k (a + e0x + e1x) (b + e0y + e1y) (rightHalf x) (rightHalf y)
      have hwt0 := bitWt_add_le e0x e0y
      have hwt1 := bitWt_add_le e1x e1y
      rw [hx, hy]
      omega

theorem dp0_add_le {k : ℕ} (x y : TreeBits k) : dp0 (x + y) ≤ dp0 x + dp0 y := by
  simpa [dpBit] using dpBit_add_le k 0 0 x y

theorem treeMu_add_le {k : ℕ} (x y : TreeBits k) : treeMu (x + y) ≤ treeMu x + treeMu y := by
  have h1 : dp0 (x + y) ≤ dp0 x + dp0 y := dp0_add_le x y
  have h2 : dp1 (x + y) ≤ dp0 x + dp1 y := by
    simpa [dpBit] using dpBit_add_le k 0 1 x y
  have h3 : dp1 (x + y) ≤ dp1 x + dp0 y := by
    simpa [dpBit] using dpBit_add_le k 1 0 x y
  have h4 : dp0 (x + y) ≤ dp1 x + dp1 y := by
    simpa [dpBit] using dpBit_add_le k 1 1 x y
  unfold treeMu
  omega

/-! ## 4. Single-Bit and Dyadic-Subtree Fault Bounds -/

theorem dp0_singleBit_le_one : ∀ (k : ℕ) (w : Fin (2 ^ k)), dp0 (singleBit k w) ≤ 1
  | 0, w => by
      have hw : w = ⟨0, Nat.one_pos⟩ := fin_two_pow_zero_eq w
      subst hw
      simp [dp0, dpPair, singleBit]
  | k + 1, w => by
      by_cases hw : w.1 < 2 ^ k
      · have hL : leftHalf (singleBit (k + 1) w) = singleBit k ⟨w.1, hw⟩ := by
          funext i; simp [leftHalf, singleBit, Fin.ext_iff]
        have hR : rightHalf (singleBit (k + 1) w) = 0 := by
          funext i; simp only [rightHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
          split_ifs with h <;> omega
        have ih := dp0_singleBit_le_one k ⟨w.1, hw⟩
        rw [dp0_succ, hL, hR, dpPair_zero]
        unfold combinePair
        unfold dp0 at ih
        dsimp; omega
      · have hw' : w.1 - 2 ^ k < 2 ^ k := by
          have := lt_two_pow_succ_double w.2; omega
        have hL : leftHalf (singleBit (k + 1) w) = 0 := by
          funext i; simp only [leftHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
          have := i.2
          split_ifs with h <;> omega
        have hR : rightHalf (singleBit (k + 1) w) = singleBit k ⟨w.1 - 2 ^ k, hw'⟩ := by
          funext i; simp only [rightHalf, singleBit, Fin.ext_iff]
          split_ifs with h1 h2
          · rfl
          · omega
          · omega
          · rfl
        have ih := dp0_singleBit_le_one k ⟨w.1 - 2 ^ k, hw'⟩
        rw [dp0_succ, hL, hR, dpPair_zero]
        unfold combinePair
        unfold dp0 at ih
        dsimp; omega

/-- Top-level `CNOT(0 → 2^k)` action on `X`-syndromes of `T_{k+1}`. -/
def cnotTopX {k : ℕ} (x : TreeBits (k + 1)) : TreeBits (k + 1) :=
  joinHalves (leftHalf x)
    (rightHalf x +
      if (leftHalf x) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ = 1 then
        singleBit k ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
      else 0)

/-- Action of `CNOT` tree level `r` (`0 ≤ r < k`) on `X`-syndromes of `T_k`. -/
def cnotTreeLayerX : ∀ (_k : ℕ), ℕ → TreeBits _k → TreeBits _k
  | 0, _, x => x
  | _ + 1, 0, x => cnotTopX x
  | k + 1, r + 1, x =>
      joinHalves (cnotTreeLayerX k r (leftHalf x)) (cnotTreeLayerX k r (rightHalf x))

/-- Forward propagation through `CNOT` tree levels `r, r + 1, ..., k - 1`. -/
def cnotTreeSuffixX (k : ℕ) : ℕ → TreeBits k → TreeBits k
  | r, x =>
      if _hr : r < k then
        cnotTreeSuffixX k (r + 1) (cnotTreeLayerX k r x)
      else x
termination_by r => k - r

theorem cnotTreeSuffixX_of_lt {k r : ℕ} (hr : r < k) (x : TreeBits k) :
    cnotTreeSuffixX k r x = cnotTreeSuffixX k (r + 1) (cnotTreeLayerX k r x) := by
  rw [cnotTreeSuffixX]; simp [hr]

theorem cnotTreeSuffixX_of_not_lt {k r : ℕ} (hr : ¬ (r < k)) (x : TreeBits k) :
    cnotTreeSuffixX k r x = x := by
  rw [cnotTreeSuffixX]; simp [hr]

theorem cnotTopX_add {k : ℕ} (x y : TreeBits (k + 1)) :
    cnotTopX (x + y) = cnotTopX x + cnotTopX y := by
  apply ext_halves
  · simp [cnotTopX]
  · rw [rightHalf_add]
    funext i
    unfold cnotTopX
    rw [Pi.add_apply, rightHalf_joinHalves, rightHalf_joinHalves, rightHalf_joinHalves]
    have hLxy : (leftHalf (x + y)) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ =
        (leftHalf x) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ +
        (leftHalf y) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ := rfl
    have hRxy : (rightHalf (x + y)) i = rightHalf x i + rightHalf y i := rfl
    rw [hLxy, Pi.add_apply, Pi.add_apply, Pi.add_apply, hRxy]
    have hite : ∀ (c : Prop) [Decidable c] (f : TreeBits k),
        (if c then f else 0) i = if c then f i else 0 := by
      intro c _ f; split_ifs <;> rfl
    rw [hite, hite, hite]
    generalize (leftHalf x) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ = a
    generalize (leftHalf y) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ = b
    generalize rightHalf x i = rx
    generalize rightHalf y i = ry
    generalize singleBit k ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ i = s
    fin_cases a <;> fin_cases b <;> fin_cases rx <;> fin_cases ry <;> fin_cases s <;> decide

theorem cnotTreeLayerX_add : ∀ (k r : ℕ) (x y : TreeBits k),
    cnotTreeLayerX k r (x + y) = cnotTreeLayerX k r x + cnotTreeLayerX k r y
  | 0, _, _, _ => rfl
  | _ + 1, 0, x, y => cnotTopX_add x y
  | k + 1, r + 1, x, y => by
      apply ext_halves
      · simp [cnotTreeLayerX, cnotTreeLayerX_add k r]
      · simp [cnotTreeLayerX, cnotTreeLayerX_add k r]

@[simp] theorem cnotTreeLayerX_zero (k r : ℕ) : cnotTreeLayerX k r 0 = 0 := by
  have h := cnotTreeLayerX_add k r 0 0
  rw [add_zero] at h
  have h2 := congrArg (· + cnotTreeLayerX k r 0) h
  simpa [add_assoc] using h2.symm

theorem cnotTreeSuffixX_add (k : ℕ) : ∀ (r : ℕ) (x y : TreeBits k),
    cnotTreeSuffixX k r (x + y) = cnotTreeSuffixX k r x + cnotTreeSuffixX k r y := by
  intro r
  induction h : k - r generalizing r with
  | zero =>
      intro x y
      have hnot : ¬ (r < k) := by omega
      simp [cnotTreeSuffixX_of_not_lt hnot]
  | succ d ih =>
      intro x y
      have hlt : r < k := by omega
      rw [cnotTreeSuffixX_of_lt hlt, cnotTreeSuffixX_of_lt hlt,
        cnotTreeSuffixX_of_lt hlt, cnotTreeLayerX_add]
      exact ih (r + 1) (by omega) _ _

@[simp] theorem cnotTreeSuffixX_zero (k r : ℕ) : cnotTreeSuffixX k r 0 = 0 := by
  have h := cnotTreeSuffixX_add k r 0 0
  rw [add_zero] at h
  have h2 := congrArg (· + cnotTreeSuffixX k r 0) h
  simpa [add_assoc] using h2.symm

theorem cnotTreeSuffixX_succ_step (k r : ℕ) (x : TreeBits (k + 1)) :
    cnotTreeSuffixX (k + 1) (r + 1) x =
      joinHalves (cnotTreeSuffixX k r (leftHalf x)) (cnotTreeSuffixX k r (rightHalf x)) := by
  induction h : k - r generalizing r x with
  | zero =>
      have hnot1 : ¬ (r + 1 < k + 1) := by omega
      have hnot0 : ¬ (r < k) := by omega
      rw [cnotTreeSuffixX_of_not_lt hnot1, cnotTreeSuffixX_of_not_lt hnot0,
        cnotTreeSuffixX_of_not_lt hnot0, joinHalves_halves]
  | succ d ih =>
      have hlt1 : r + 1 < k + 1 := by omega
      have hlt0 : r < k := by omega
      rw [cnotTreeSuffixX_of_lt hlt1, cnotTreeLayerX,
        ih (r + 1) _ (by omega), leftHalf_joinHalves, rightHalf_joinHalves,
        ← cnotTreeSuffixX_of_lt hlt0, ← cnotTreeSuffixX_of_lt hlt0]

theorem cnotTreeSuffixX_root : ∀ (k : ℕ),
    cnotTreeSuffixX k 0 (singleBit k ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) = onesBits k
  | 0 => by
      rw [cnotTreeSuffixX_of_not_lt (by omega)]
      funext i
      rw [fin_two_pow_zero_eq i]; rfl
  | k + 1 => by
      rw [cnotTreeSuffixX_of_lt (Nat.succ_pos k), cnotTreeLayerX]
      have htop : cnotTopX (singleBit (k + 1) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) =
          joinHalves (singleBit k ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
            (singleBit k ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) := by
        apply ext_halves
        · unfold cnotTopX
          rw [leftHalf_joinHalves, leftHalf_joinHalves]
          funext i; simp only [leftHalf, singleBit, Fin.ext_iff]
        · unfold cnotTopX
          rw [rightHalf_joinHalves, rightHalf_joinHalves]
          have hL0 : leftHalf (singleBit (k + 1) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩)
              ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ = 1 := rfl
          have hR0 : rightHalf (singleBit (k + 1) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) = 0 := by
            funext i; simp only [rightHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
            split_ifs with h <;> omega
          rw [hL0, hR0, zero_add]
          simp only [↓reduceIte]
      rw [htop, cnotTreeSuffixX_succ_step, leftHalf_joinHalves, rightHalf_joinHalves,
        cnotTreeSuffixX_root k]
      apply ext_halves <;> simp

/-- Every single-wire fault injected before any `CNOT` tree level `r` propagates to an output
`X`-syndrome of space-time weight `dp0 ≤ 1`. -/
theorem dp0_cnotTreeSuffixX_singleBit_le_one :
    ∀ (k r : ℕ) (w : Fin (2 ^ k)), dp0 (cnotTreeSuffixX k r (singleBit k w)) ≤ 1
  | 0, r, w => by
      rw [cnotTreeSuffixX_of_not_lt (by omega)]
      exact dp0_singleBit_le_one 0 w
  | k + 1, 0, w => by
      by_cases hw0 : w.1 = 0
      · have hw_eq : w = ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ := Fin.ext hw0
        rw [hw_eq, cnotTreeSuffixX_root, dp0_ones]
      · rw [cnotTreeSuffixX_of_lt (Nat.succ_pos k), cnotTreeLayerX]
        have hL0 : leftHalf (singleBit (k + 1) w) ⟨0, Nat.pos_of_ne_zero (by positivity)⟩ = 0 := by
          simp only [leftHalf, singleBit, Fin.ext_iff, Ne.symm hw0, ↓reduceIte]
        have htop : cnotTopX (singleBit (k + 1) w) = singleBit (k + 1) w := by
          unfold cnotTopX
          have hne1 : (0 : Fin 2) ≠ 1 := by decide
          rw [hL0]
          simp only [hne1, ↓reduceIte, add_zero, joinHalves_halves]
        rw [htop, cnotTreeSuffixX_succ_step]
        by_cases hw : w.1 < 2 ^ k
        · have hL : leftHalf (singleBit (k + 1) w) = singleBit k ⟨w.1, hw⟩ := by
            funext i; simp [leftHalf, singleBit, Fin.ext_iff]
          have hR : rightHalf (singleBit (k + 1) w) = 0 := by
            funext i; simp only [rightHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
            split_ifs with h <;> omega
          rw [hL, hR, cnotTreeSuffixX_zero]
          have ih := dp0_cnotTreeSuffixX_singleBit_le_one k 0 ⟨w.1, hw⟩
          rw [dp0_succ, leftHalf_joinHalves, rightHalf_joinHalves, dpPair_zero]
          unfold combinePair
          unfold dp0 at ih; dsimp; omega
        · have hw' : w.1 - 2 ^ k < 2 ^ k := by
            have := lt_two_pow_succ_double w.2; omega
          have hL : leftHalf (singleBit (k + 1) w) = 0 := by
            funext i; simp only [leftHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
            have := i.2; split_ifs with h <;> omega
          have hR : rightHalf (singleBit (k + 1) w) = singleBit k ⟨w.1 - 2 ^ k, hw'⟩ := by
            funext i; simp only [rightHalf, singleBit, Fin.ext_iff]
            split_ifs <;> omega
          rw [hL, hR, cnotTreeSuffixX_zero]
          have ih := dp0_cnotTreeSuffixX_singleBit_le_one k 0 ⟨w.1 - 2 ^ k, hw'⟩
          rw [dp0_succ, leftHalf_joinHalves, rightHalf_joinHalves, dpPair_zero]
          unfold combinePair
          unfold dp0 at ih; dsimp; omega
  | k + 1, r + 1, w => by
      rw [cnotTreeSuffixX_succ_step]
      by_cases hw : w.1 < 2 ^ k
      · have hL : leftHalf (singleBit (k + 1) w) = singleBit k ⟨w.1, hw⟩ := by
          funext i; simp [leftHalf, singleBit, Fin.ext_iff]
        have hR : rightHalf (singleBit (k + 1) w) = 0 := by
          funext i; simp only [rightHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
          split_ifs with h <;> omega
        rw [hL, hR, cnotTreeSuffixX_zero]
        have ih := dp0_cnotTreeSuffixX_singleBit_le_one k r ⟨w.1, hw⟩
        rw [dp0_succ, leftHalf_joinHalves, rightHalf_joinHalves, dpPair_zero]
        unfold combinePair
        unfold dp0 at ih; dsimp; omega
      · have hw' : w.1 - 2 ^ k < 2 ^ k := by
          have := lt_two_pow_succ_double w.2; omega
        have hL : leftHalf (singleBit (k + 1) w) = 0 := by
          funext i; simp only [leftHalf, singleBit, Fin.ext_iff, Pi.zero_apply]
          have := i.2; split_ifs with h <;> omega
        have hR : rightHalf (singleBit (k + 1) w) = singleBit k ⟨w.1 - 2 ^ k, hw'⟩ := by
          funext i; simp only [rightHalf, singleBit, Fin.ext_iff]
          split_ifs <;> omega
        rw [hL, hR, cnotTreeSuffixX_zero]
        have ih := dp0_cnotTreeSuffixX_singleBit_le_one k r ⟨w.1 - 2 ^ k, hw'⟩
        rw [dp0_succ, leftHalf_joinHalves, rightHalf_joinHalves, dpPair_zero]
        unfold combinePair
        unfold dp0 at ih; dsimp; omega

/-! ## 5. Single-Bit & Sibling-Pair Walks and the Two-Step Parity Pebbling Induction -/

/-- Single-bit-or-stutter transition (`x` and `y` differ in at most one coordinate). -/
def IsBitStep {k : ℕ} (x y : TreeBits k) : Prop :=
  x = y ∨ ∃ w : Fin (2 ^ k), y = x + singleBit k w

/-- Valid 1-bit-or-stutter walk from `a` to `b` encoded as a non-empty list of states. -/
def IsBitWalk {k : ℕ} (a b : TreeBits k) (L : List (TreeBits k)) : Prop :=
  ∃ hne : L ≠ [],
    L.head hne = a ∧ L.getLast hne = b ∧ L.IsChain IsBitStep

theorem isBitStep_leftHalf {k : ℕ} {x y : TreeBits (k + 1)} (h : IsBitStep x y) :
    IsBitStep (leftHalf x) (leftHalf y) := by
  rcases h with rfl | ⟨w, rfl⟩
  · exact Or.inl rfl
  · by_cases hw : w.1 < 2 ^ k
    · refine Or.inr ⟨⟨w.1, hw⟩, ?_⟩
      ext i; simp [leftHalf, singleBit, Fin.ext_iff]
    · left
      ext i
      simp only [leftHalf, Pi.add_apply, singleBit, Fin.ext_iff]
      have := i.2
      have hne : i.1 ≠ w.1 := by omega
      simp [hne]

theorem isBitStep_rightHalf {k : ℕ} {x y : TreeBits (k + 1)} (h : IsBitStep x y) :
    IsBitStep (rightHalf x) (rightHalf y) := by
  rcases h with rfl | ⟨w, rfl⟩
  · exact Or.inl rfl
  · by_cases hw : w.1 < 2 ^ k
    · left
      ext i
      simp only [rightHalf, Pi.add_apply, singleBit, Fin.ext_iff]
      have hne : 2 ^ k + i.1 ≠ w.1 := by omega
      simp [hne]
    · have hw' : w.1 - 2 ^ k < 2 ^ k := by
        have := lt_two_pow_succ_double w.2; omega
      refine Or.inr ⟨⟨w.1 - 2 ^ k, hw'⟩, ?_⟩
      ext i
      simp only [rightHalf, Pi.add_apply, singleBit, Fin.ext_iff]
      split_ifs <;> omega

theorem isBitStep_one_half_unchanged {k : ℕ} {x y : TreeBits (k + 1)} (h : IsBitStep x y) :
    leftHalf x = leftHalf y ∨ rightHalf x = rightHalf y := by
  rcases h with rfl | ⟨w, rfl⟩
  · exact Or.inl rfl
  · by_cases hw : w.1 < 2 ^ k
    · right
      ext i
      simp only [rightHalf, Pi.add_apply, singleBit, Fin.ext_iff]
      have hne : 2 ^ k + i.1 ≠ w.1 := by omega
      simp [hne]
    · left
      ext i
      simp only [leftHalf, Pi.add_apply, singleBit, Fin.ext_iff]
      have := i.2
      have hne : i.1 ≠ w.1 := by omega
      simp [hne]

theorem isChain_map_of_rel {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ x y, R x y → S (f x) (f y)) :
    ∀ L : List α, L.IsChain R → (L.map f).IsChain S
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | a :: b :: rest, List.IsChain.cons_cons h1 h2 =>
      List.IsChain.cons_cons (hf a b h1) (isChain_map_of_rel f hf (b :: rest) h2)

theorem isBitWalk_leftHalf {k : ℕ} {a b : TreeBits (k + 1)} {L : List (TreeBits (k + 1))}
    (hW : IsBitWalk a b L) : IsBitWalk (leftHalf a) (leftHalf b) (L.map leftHalf) := by
  rcases hW with ⟨hne, hhead, hlast, hchain⟩
  refine ⟨map_ne_nil_of_ne_nil leftHalf hne, ?_, ?_,
    isChain_map_of_rel leftHalf (fun _ _ => isBitStep_leftHalf) L hchain⟩
  · rw [List.head_map, hhead]
  · rw [List.getLast_map, hlast]

theorem isBitWalk_rightHalf {k : ℕ} {a b : TreeBits (k + 1)} {L : List (TreeBits (k + 1))}
    (hW : IsBitWalk a b L) : IsBitWalk (rightHalf a) (rightHalf b) (L.map rightHalf) := by
  rcases hW with ⟨hne, hhead, hlast, hchain⟩
  refine ⟨map_ne_nil_of_ne_nil rightHalf hne, ?_, ?_,
    isChain_map_of_rel rightHalf (fun _ _ => isBitStep_rightHalf) L hchain⟩
  · rw [List.head_map, hhead]
  · rw [List.getLast_map, hlast]

/-- Extract the prefix walk up to the first vertex satisfying a decidable predicate `P`. -/
theorem exists_prefix_first_hit {α : Type*} {R : α → α → Prop} (P : α → Prop) [DecidablePred P] :
    ∀ (L : List α) (hne : L ≠ []), L.IsChain R → ¬ P (L.head hne) → P (L.getLast hne) →
      ∃ (L₁ : List α) (hne₁ : L₁ ≠ []),
        (∀ u ∈ L₁, u ∈ L) ∧
        L₁.head hne₁ = L.head hne ∧
        P (L₁.getLast hne₁) ∧
        (∀ u ∈ L₁.dropLast, ¬ P u) ∧
        (∃ prev ∈ L₁.dropLast, R prev (L₁.getLast hne₁)) ∧
        L₁.IsChain R
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, h0, h1 => absurd h1 h0
  | a :: b :: rest, _, List.IsChain.cons_cons hab hrest, hnot_a, hlast_P => by
      by_cases hb : P b
      · refine ⟨[a, b], by simp, ?_, rfl, hb, ?_, ⟨a, by simp, hab⟩,
          List.IsChain.cons_cons hab (List.IsChain.singleton b)⟩
        · intro u hu; simp at hu; rcases hu with rfl | rfl <;> simp
        · intro u hu; simp at hu; subst hu; exact hnot_a
      · obtain ⟨L₁, hne₁, hsub, hhead₁, hlast₁, hdrop₁, ⟨prev, hprev, hRprev⟩, hchain₁⟩ :=
          exists_prefix_first_hit P (b :: rest) (by simp) hrest hb hlast_P
        refine ⟨a :: L₁, by simp, ?_, rfl, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hsub u hu)
        · simpa [List.getLast_cons hne₁] using hlast₁
        · intro u hu
          rw [List.dropLast_cons_of_ne_nil hne₁] at hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hnot_a
          · exact hdrop₁ u hu
        · refine ⟨prev, ?_, ?_⟩
          · rw [List.dropLast_cons_of_ne_nil hne₁]; exact List.mem_cons_of_mem a hprev
          · simpa [List.getLast_cons hne₁] using hRprev
        · cases L₁ with
          | nil => exact absurd rfl hne₁
          | cons c tail =>
              simp only [List.head_cons] at hhead₁
              subst hhead₁
              exact List.IsChain.cons_cons hab hchain₁

/-- Extract the suffix walk starting from the last vertex satisfying a decidable predicate `P`. -/
theorem exists_suffix_last_hit {α : Type*} {R : α → α → Prop} (P : α → Prop) [DecidablePred P] :
    ∀ (L : List α) (hne : L ≠ []), L.IsChain R → P (L.head hne) → ¬ P (L.getLast hne) →
      ∃ (L₂ : List α) (hne₂ : L₂ ≠ []),
        (∀ u ∈ L₂, u ∈ L) ∧
        P (L₂.head hne₂) ∧
        L₂.getLast hne₂ = L.getLast hne ∧
        (∀ u ∈ L₂.tail, ¬ P u) ∧
        L₂.IsChain R
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, h0, h1 => absurd h0 h1
  | a :: b :: rest, _, List.IsChain.cons_cons hab hrest, ha, hnot_last => by
      by_cases h_any : ∃ u ∈ (b :: rest), P u
      · rcases h_any with ⟨u, hu, hPu⟩
        have hrec : ∀ (M : List α) (hM : M ≠ []), M.IsChain R → (∃ u ∈ M, P u) → ¬ P (M.getLast hM) →
            ∃ (L₂ : List α) (hne₂ : L₂ ≠ []),
              (∀ v ∈ L₂, v ∈ M) ∧ P (L₂.head hne₂) ∧ L₂.getLast hne₂ = M.getLast hM ∧
              (∀ v ∈ L₂.tail, ¬ P v) ∧ L₂.IsChain R := by
          intro M
          induction M with
          | nil => intro hM; exact absurd rfl hM
          | cons x xs ih =>
              intro hM hch hex hnl
              cases xs with
              | nil =>
                  rcases hex with ⟨v, hv, hPv⟩
                  simp at hv; subst hv; exact absurd hPv hnl
              | cons y ys =>
                  cases hch with
                  | cons_cons hxy hys =>
                      by_cases hy_any : ∃ v ∈ (y :: ys), P v
                      · obtain ⟨L₂, hne₂, hsub, hh, hl, ht, hc⟩ := ih (by simp) hys hy_any hnl
                        exact ⟨L₂, hne₂, fun v hv => List.mem_cons_of_mem x (hsub v hv), hh, hl, ht, hc⟩
                      · have hy_none : ∀ v ∈ (y :: ys), ¬ P v :=
                          fun v hv hPv => hy_any ⟨v, hv, hPv⟩
                        have hPx : P x := by
                          rcases hex with ⟨v, hv, hPv⟩
                          rcases List.mem_cons.mp hv with rfl | hv
                          · exact hPv
                          · exact absurd hPv (hy_none v hv)
                        exact ⟨x :: y :: ys, by simp, fun _ hv => hv, hPx, rfl, hy_none,
                          List.IsChain.cons_cons hxy hys⟩
        obtain ⟨L₂, hne₂, hsub, hh, hl, ht, hc⟩ :=
          hrec (b :: rest) (by simp) hrest ⟨u, hu, hPu⟩ hnot_last
        exact ⟨L₂, hne₂, fun v hv => List.mem_cons_of_mem a (hsub v hv), hh, hl, ht, hc⟩
      · have h_none : ∀ v ∈ (b :: rest), ¬ P v :=
          fun v hv hPv => h_any ⟨v, hv, hPv⟩
        exact ⟨a :: b :: rest, by simp, fun _ hv => hv, ha, rfl, h_none,
          List.IsChain.cons_cons hab hrest⟩

/-- **Odd-step induction (`2m → 2m + 1`):** if every 1-bit walk on `T_k` hits `dp0 ≥ m + 1`,
then every 1-bit walk on `T_{k+1}` hits `treeMu ≥ m + 1`. -/
theorem treeMu_barrier_of_dp0_barrier {k m : ℕ}
    (ih : ∀ L : List (TreeBits k), IsBitWalk 0 (onesBits k) L → ∃ y ∈ L, m + 1 ≤ dp0 y) :
    ∀ L : List (TreeBits (k + 1)), IsBitWalk 0 (onesBits (k + 1)) L →
      ∃ x ∈ L, m + 1 ≤ treeMu x := by
  intro L ⟨hne, hhead, hlast, hchain⟩
  let P : TreeBits (k + 1) → Prop := fun x => leftHalf x = onesBits k ∨ rightHalf x = onesBits k
  have hP0 : ¬ P (L.head hne) := by
    rw [hhead]; simp [P, Ne.symm (onesBits_ne_zero k)]
  have hP1 : P (L.getLast hne) := by
    rw [hlast]; exact Or.inl (leftHalf_ones k)
  obtain ⟨L₁, hne₁, hsub, hhead₁, hlast₁, hdrop₁, ⟨prev, hprev_mem, hstep⟩, hchain₁⟩ :=
    exists_prefix_first_hit P L hne hchain hP0 hP1
  have hnot_prev : ¬ P prev := hdrop₁ prev hprev_mem
  simp only [P, not_or] at hnot_prev
  have hstep_halves := isBitStep_one_half_unchanged hstep
  have hall_L₁ : ∀ u ∈ L₁, u ∈ L₁.dropLast ∨ u = L₁.getLast hne₁ := by
    intro u hu
    rw [← List.dropLast_append_getLast hne₁] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    exact hu
  rcases hlast₁ with hL_hit | hR_hit
  · -- Left half hits `onesBits k` first; right half is never `onesBits k` anywhere in `L₁`!
    have hR_last_ne : rightHalf (L₁.getLast hne₁) ≠ onesBits k := by
      rcases hstep_halves with hL_eq | hR_eq
      · exfalso; apply hnot_prev.1; rw [hL_eq, hL_hit]
      · rw [← hR_eq]; exact hnot_prev.2
    have hR_ne_all : ∀ u ∈ L₁, rightHalf u ≠ onesBits k := by
      intro u hu
      rcases hall_L₁ u hu with hmem | rfl
      · exact (not_or.mp (hdrop₁ u hmem)).2
      · exact hR_last_ne
    have hwalkL : IsBitWalk 0 (onesBits k) (L₁.map leftHalf) := by
      refine ⟨map_ne_nil_of_ne_nil leftHalf hne₁, ?_, ?_,
        isChain_map_of_rel leftHalf (fun _ _ => isBitStep_leftHalf) L₁ hchain₁⟩
      · rw [List.head_map, hhead₁, hhead, leftHalf_zero]
      · rw [List.getLast_map, hL_hit]
    obtain ⟨y, hy_mem, hy_dp0⟩ := ih (L₁.map leftHalf) hwalkL
    rw [List.mem_map] at hy_mem
    rcases hy_mem with ⟨u, hu_mem, rfl⟩
    have hR1 : 1 ≤ dp1 (rightHalf u) := dp1_pos_of_ne_ones (hR_ne_all u hu_mem)
    have hdiff := (dp_diff_le_one k (leftHalf u)).1
    refine ⟨u, hsub u hu_mem, ?_⟩
    rw [treeMu_succ_eq]
    omega
  · -- Symmetric case: right half hits `onesBits k` first; left half is never `onesBits k` in `L₁`!
    have hL_last_ne : leftHalf (L₁.getLast hne₁) ≠ onesBits k := by
      rcases hstep_halves with hL_eq | hR_eq
      · rw [← hL_eq]; exact hnot_prev.1
      · exfalso; apply hnot_prev.2; rw [hR_eq, hR_hit]
    have hL_ne_all : ∀ u ∈ L₁, leftHalf u ≠ onesBits k := by
      intro u hu
      rcases hall_L₁ u hu with hmem | rfl
      · exact (not_or.mp (hdrop₁ u hmem)).1
      · exact hL_last_ne
    have hwalkR : IsBitWalk 0 (onesBits k) (L₁.map rightHalf) := by
      refine ⟨map_ne_nil_of_ne_nil rightHalf hne₁, ?_, ?_,
        isChain_map_of_rel rightHalf (fun _ _ => isBitStep_rightHalf) L₁ hchain₁⟩
      · rw [List.head_map, hhead₁, hhead, rightHalf_zero]
      · rw [List.getLast_map, hR_hit]
    obtain ⟨y, hy_mem, hy_dp0⟩ := ih (L₁.map rightHalf) hwalkR
    rw [List.mem_map] at hy_mem
    rcases hy_mem with ⟨u, hu_mem, rfl⟩
    have hL1 : 1 ≤ dp1 (leftHalf u) := dp1_pos_of_ne_ones (hL_ne_all u hu_mem)
    have hdiff := (dp_diff_le_one k (rightHalf u)).1
    refine ⟨u, hsub u hu_mem, ?_⟩
    rw [treeMu_succ_eq]
    omega

/-- **Even-step induction (`2m + 1 → 2m + 2`):** if every 1-bit walk on `T_k` hits `treeMu ≥ m + 1`,
then every 1-bit walk on `T_{k+1}` hits `dp0 ≥ m + 2`. -/
theorem dp0_barrier_of_treeMu_barrier {k m : ℕ}
    (ih : ∀ L : List (TreeBits k), IsBitWalk 0 (onesBits k) L → ∃ y ∈ L, m + 1 ≤ treeMu y) :
    ∀ L : List (TreeBits (k + 1)), IsBitWalk 0 (onesBits (k + 1)) L →
      ∃ x ∈ L, m + 2 ≤ dp0 x := by
  intro L ⟨hne, hhead, hlast, hchain⟩
  let P : TreeBits (k + 1) → Prop := fun x => leftHalf x = 0 ∨ rightHalf x = 0
  have hP0 : P (L.head hne) := by
    rw [hhead]; exact Or.inl (leftHalf_zero k)
  have hP1 : ¬ P (L.getLast hne) := by
    rw [hlast]; simp [P, onesBits_ne_zero k]
  obtain ⟨L₂, hne₂, hsub, hhead₂, hlast₂, htail₂, hchain₂⟩ :=
    exists_suffix_last_hit P L hne hchain hP0 hP1
  have hall_L₂ : ∀ u ∈ L₂, u = L₂.head hne₂ ∨ u ∈ L₂.tail := by
    cases L₂ with
    | nil => exact absurd rfl hne₂
    | cons c cs =>
        intro u hu
        simp only [List.mem_cons, List.head_cons, List.tail_cons] at hu ⊢
        exact hu
  rcases hhead₂ with hL_zero | hR_zero
  · have hwalkL : IsBitWalk 0 (onesBits k) (L₂.map leftHalf) := by
      refine ⟨map_ne_nil_of_ne_nil leftHalf hne₂, ?_, ?_,
        isChain_map_of_rel leftHalf (fun _ _ => isBitStep_leftHalf) L₂ hchain₂⟩
      · rw [List.head_map, hL_zero]
      · rw [List.getLast_map, hlast₂, hlast, leftHalf_ones]
    obtain ⟨y, hy_mem, hy_mu⟩ := ih (L₂.map leftHalf) hwalkL
    rw [List.mem_map] at hy_mem
    rcases hy_mem with ⟨u, hu_mem, rfl⟩
    have hu_ne_head : u ≠ L₂.head hne₂ := by
      intro h_eq
      rw [h_eq, hL_zero, treeMu_zero] at hy_mu
      omega
    have hu_tail : u ∈ L₂.tail := by
      rcases hall_L₂ u hu_mem with h_eq | h_tl
      · exact absurd h_eq hu_ne_head
      · exact h_tl
    have hnot_Pu : ¬ P u := htail₂ u hu_tail
    simp only [P, not_or] at hnot_Pu
    have hR0 : 1 ≤ dp0 (rightHalf u) := dp0_pos_of_ne_zero hnot_Pu.2
    refine ⟨u, hsub u hu_mem, ?_⟩
    rw [dp0_succ]
    unfold treeMu at hy_mu
    unfold combinePair
    unfold dp0 dp1 at hy_mu
    unfold dp0 at hR0
    dsimp at *
    omega
  · have hwalkR : IsBitWalk 0 (onesBits k) (L₂.map rightHalf) := by
      refine ⟨map_ne_nil_of_ne_nil rightHalf hne₂, ?_, ?_,
        isChain_map_of_rel rightHalf (fun _ _ => isBitStep_rightHalf) L₂ hchain₂⟩
      · rw [List.head_map, hR_zero]
      · rw [List.getLast_map, hlast₂, hlast, rightHalf_ones]
    obtain ⟨y, hy_mem, hy_mu⟩ := ih (L₂.map rightHalf) hwalkR
    rw [List.mem_map] at hy_mem
    rcases hy_mem with ⟨u, hu_mem, rfl⟩
    have hu_ne_head : u ≠ L₂.head hne₂ := by
      intro h_eq
      rw [h_eq, hR_zero, treeMu_zero] at hy_mu
      omega
    have hu_tail : u ∈ L₂.tail := by
      rcases hall_L₂ u hu_mem with h_eq | h_tl
      · exact absurd h_eq hu_ne_head
      · exact h_tl
    have hnot_Pu : ¬ P u := htail₂ u hu_tail
    simp only [P, not_or] at hnot_Pu
    have hL0 : 1 ≤ dp0 (leftHalf u) := dp0_pos_of_ne_zero hnot_Pu.1
    refine ⟨u, hsub u hu_mem, ?_⟩
    rw [dp0_succ]
    unfold treeMu at hy_mu
    unfold combinePair
    unfold dp0 dp1 at hy_mu
    unfold dp0 at hL0
    dsimp at *
    omega

/-- **Main 1-Bit Pebbling Barrier Theorem:**
For every `k : ℕ` and every 1-bit walk `L` from `0` to `1^{2^k}` on `T_k`:
- some state `x ∈ L` satisfies `k / 2 + 1 ≤ dp0 x`, and
- (for `1 ≤ k`) some state `y ∈ L` satisfies `(k + 1) / 2 ≤ treeMu y`. -/
theorem tree_pebbling_barrier :
    ∀ k : ℕ,
      (∀ L : List (TreeBits k), IsBitWalk 0 (onesBits k) L → ∃ x ∈ L, k / 2 + 1 ≤ dp0 x) ∧
      (1 ≤ k → ∀ L : List (TreeBits k), IsBitWalk 0 (onesBits k) L → ∃ y ∈ L, (k + 1) / 2 ≤ treeMu y)
  | 0 => by
      refine ⟨?_, fun h => by omega⟩
      intro L ⟨hne, _, hlast, _⟩
      refine ⟨L.getLast hne, List.getLast_mem hne, ?_⟩
      rw [hlast, dp0_ones]
  | k + 1 => by
      obtain ⟨ih_dp0, ih_mu⟩ := tree_pebbling_barrier k
      by_cases hk0 : k = 0
      · subst hk0
        have hmu1 : ∀ L : List (TreeBits 1), IsBitWalk 0 (onesBits 1) L → ∃ y ∈ L, 1 ≤ treeMu y :=
          treeMu_barrier_of_dp0_barrier ih_dp0
        refine ⟨?_, fun _ => hmu1⟩
        intro L hW
        obtain ⟨y, hy, h1⟩ := hmu1 L hW
        refine ⟨y, hy, ?_⟩
        unfold treeMu at h1; omega
      · have hk1 : 1 ≤ k := by omega
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · -- `k = 2 * m` (`m ≥ 1`): `ih_dp0` gives `m + 1 ≤ dp0` at `2*m`, so `treeMu_barrier_of_dp0_barrier`
          -- gives `m + 1 ≤ treeMu` at `2*m + 1`!
          have hmu_next : ∀ L : List (TreeBits (2 * m + 1)),
              IsBitWalk 0 (onesBits (2 * m + 1)) L → ∃ y ∈ L, m + 1 ≤ treeMu y := by
            apply treeMu_barrier_of_dp0_barrier
            intro L hW
            obtain ⟨x, hx, hbound⟩ := ih_dp0 L hW
            exact ⟨x, hx, by omega⟩
          refine ⟨?_, fun _ L hW => ?_⟩
          · intro L hW
            obtain ⟨y, hy, hbound⟩ := hmu_next L hW
            refine ⟨y, hy, ?_⟩
            unfold treeMu at hbound; omega
          · obtain ⟨y, hy, hbound⟩ := hmu_next L hW
            exact ⟨y, hy, by omega⟩
        · -- `k = 2 * m + 1`: `ih_mu` gives `m + 1 ≤ treeMu` at `2*m + 1`, so `dp0_barrier_of_treeMu_barrier`
          -- gives `m + 2 ≤ dp0` at `2*m + 2`, while `ih_dp0` gives `m + 1 ≤ treeMu` at `2*m + 2`!
          have hdp0_next : ∀ L : List (TreeBits (2 * m + 1 + 1)),
              IsBitWalk 0 (onesBits (2 * m + 1 + 1)) L → ∃ x ∈ L, m + 2 ≤ dp0 x := by
            apply dp0_barrier_of_treeMu_barrier
            intro L hW
            obtain ⟨y, hy, hbound⟩ := ih_mu hk1 L hW
            exact ⟨y, hy, by omega⟩
          have hmu_next : ∀ L : List (TreeBits (2 * m + 1 + 1)),
              IsBitWalk 0 (onesBits (2 * m + 1 + 1)) L → ∃ y ∈ L, m + 1 ≤ treeMu y := by
            apply treeMu_barrier_of_dp0_barrier
            intro L hW
            obtain ⟨x, hx, hbound⟩ := ih_dp0 L hW
            exact ⟨x, hx, by omega⟩
          refine ⟨fun L hW => ?_, fun _ L hW => ?_⟩
          · obtain ⟨x, hx, hbound⟩ := hdp0_next L hW
            exact ⟨x, hx, by omega⟩
          · obtain ⟨y, hy, hbound⟩ := hmu_next L hW
            exact ⟨y, hy, by omega⟩

/-! ## 6. Two-Bit Steps, Low-Weight Connected Components, and the Antisymmetric Cut Sign `treeCutSign` -/

/-- Two-bit-or-less transition (`x` and `y` differ on at most two wires, covering all 2-qubit
final-layer gates). -/
def IsTwoBitStep {k : ℕ} (x y : TreeBits k) : Prop :=
  ∃ w₁ w₂ : Fin (2 ^ k),
    y = x ∨ y = x + singleBit k w₁ ∨ y = x + singleBit k w₁ + singleBit k w₂

theorem treeMu_singleBit_le_one (k : ℕ) (w : Fin (2 ^ k)) : treeMu (singleBit k w) ≤ 1 := by
  unfold treeMu
  have := dp0_singleBit_le_one k w
  omega

theorem treeMu_twoBitStep_diff {k : ℕ} {x y : TreeBits k} (h : IsTwoBitStep x y) :
    treeMu y ≤ treeMu x + 2 ∧ treeMu x ≤ treeMu y + 2 := by
  rcases h with ⟨w₁, w₂, rfl | rfl | rfl⟩
  · omega
  · have h1 := treeMu_add_le x (singleBit k w₁)
    have h2 : x = (x + singleBit k w₁) + singleBit k w₁ := by
      funext i; simp [add_assoc]
    have h3 := treeMu_add_le (x + singleBit k w₁) (singleBit k w₁)
    rw [← h2] at h3
    have hw1 := treeMu_singleBit_le_one k w₁
    omega
  · have h1 := treeMu_add_le (x + singleBit k w₁) (singleBit k w₂)
    have h1' := treeMu_add_le x (singleBit k w₁)
    have h2 : x = (x + singleBit k w₁ + singleBit k w₂) + singleBit k w₂ + singleBit k w₁ := by
      funext i; simp [add_assoc]
    have h3 := treeMu_add_le ((x + singleBit k w₁ + singleBit k w₂) + singleBit k w₂) (singleBit k w₁)
    have h3' := treeMu_add_le (x + singleBit k w₁ + singleBit k w₂) (singleBit k w₂)
    rw [← h2] at h3
    have hw1 := treeMu_singleBit_le_one k w₁
    have hw2 := treeMu_singleBit_le_one k w₂
    omega

/-- Expand a 2-bit-step chain into a 1-bit-step chain by inserting 1-bit midpoints. -/
noncomputable def expandTwoBitChain {k : ℕ} : List (TreeBits k) → List (TreeBits k)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      if h : ∃ w₁ w₂ : Fin (2 ^ k), y = x + singleBit k w₁ + singleBit k w₂ then
        let w₁ := Classical.choose h
        x :: (x + singleBit k w₁) :: expandTwoBitChain (y :: rest)
      else
        x :: expandTwoBitChain (y :: rest)

theorem head_expandTwoBitChain {k : ℕ} :
    ∀ (L : List (TreeBits k)) (hne : L ≠ []),
      ∃ hne' : expandTwoBitChain L ≠ [], (expandTwoBitChain L).head hne' = L.head hne
  | [], hne => absurd rfl hne
  | [_], _ => ⟨by simp [expandTwoBitChain], rfl⟩
  | _ :: _ :: _, _ => by
      unfold expandTwoBitChain
      split_ifs <;> exact ⟨by simp, rfl⟩

theorem getLast_expandTwoBitChain {k : ℕ} :
    ∀ (L : List (TreeBits k)) (hne : L ≠ []),
      ∃ hne' : expandTwoBitChain L ≠ [], (expandTwoBitChain L).getLast hne' = L.getLast hne
  | [], hne => absurd rfl hne
  | [_], _ => ⟨by simp [expandTwoBitChain], rfl⟩
  | _ :: y :: rest, _ => by
      obtain ⟨hne_tail, hlast_tail⟩ := getLast_expandTwoBitChain (y :: rest) (by simp)
      unfold expandTwoBitChain
      split_ifs
      · refine ⟨by simp, ?_⟩
        rw [List.getLast_cons (by simp), List.getLast_cons hne_tail, hlast_tail]
        simp
      · refine ⟨by simp, ?_⟩
        rw [List.getLast_cons hne_tail, hlast_tail]
        simp

theorem isChain_expandTwoBitChain {k : ℕ} :
    ∀ (L : List (TreeBits k)), L.IsChain IsTwoBitStep → (expandTwoBitChain L).IsChain IsBitStep
  | [], _ => List.IsChain.nil
  | [_], _ => List.IsChain.singleton _
  | x :: y :: rest, List.IsChain.cons_cons hxy hrest => by
      have ih := isChain_expandTwoBitChain (y :: rest) hrest
      obtain ⟨hne_tail, hhead_tail⟩ := head_expandTwoBitChain (y :: rest) (by simp)
      unfold expandTwoBitChain
      split_ifs with h2
      · have hw2 := Classical.choose_spec h2
        rcases hw2 with ⟨w₂, hy_eq⟩
        set w₁ := Classical.choose h2
        have hstep1 : IsBitStep x (x + singleBit k w₁) := Or.inr ⟨w₁, rfl⟩
        have hstep2 : IsBitStep (x + singleBit k w₁) y := Or.inr ⟨w₂, hy_eq⟩
        cases hExp : expandTwoBitChain (y :: rest) with
        | nil => exact absurd hExp hne_tail
        | cons z zs =>
            rw [hExp] at ih
            have hz : z = y := by
              simpa [hExp] using hhead_tail
            subst hz
            exact List.IsChain.cons_cons hstep1 (List.IsChain.cons_cons hstep2 ih)
      · have hstep1 : IsBitStep x y := by
          rcases hxy with ⟨w₁, w₂, rfl | rfl | hboth⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨w₁, rfl⟩
          · exact absurd ⟨w₁, w₂, hboth⟩ h2
        cases hExp : expandTwoBitChain (y :: rest) with
        | nil => exact absurd hExp hne_tail
        | cons z zs =>
            rw [hExp] at ih
            have hz : z = y := by
              simpa [hExp] using hhead_tail
            subst hz
            exact List.IsChain.cons_cons hstep1 ih

theorem mem_expandTwoBitChain_bound {k : ℕ} :
    ∀ (L : List (TreeBits k)) (z : TreeBits k),
      z ∈ expandTwoBitChain L → ∃ u ∈ L, treeMu z ≤ treeMu u + 1
  | [], _, hz => by simp [expandTwoBitChain] at hz
  | [x], z, hz => by
      simp [expandTwoBitChain] at hz
      rw [hz]
      exact ⟨x, by simp, by omega⟩
  | x :: y :: rest, z, hz => by
      unfold expandTwoBitChain at hz
      split_ifs at hz with h2
      · rcases List.mem_cons.mp hz with hzx | hz1
        · rw [hzx]; exact ⟨x, by simp, by omega⟩
        · rcases List.mem_cons.mp hz1 with hzm | hz_rest
          · rw [hzm]
            refine ⟨x, by simp, ?_⟩
            have h1 := treeMu_add_le x (singleBit k (Classical.choose h2))
            have hw := treeMu_singleBit_le_one k (Classical.choose h2)
            omega
          · obtain ⟨u, hu, hmu⟩ := mem_expandTwoBitChain_bound (y :: rest) z hz_rest
            exact ⟨u, List.mem_cons_of_mem x hu, hmu⟩
      · rcases List.mem_cons.mp hz with hzx | hz_rest
        · rw [hzx]; exact ⟨x, by simp, by omega⟩
        · obtain ⟨u, hu, hmu⟩ := mem_expandTwoBitChain_bound (y :: rest) z hz_rest
          exact ⟨u, List.mem_cons_of_mem x hu, hmu⟩

/-- **2-Bit Step Pebbling Barrier:**
For `k ≥ 2`, every 2-bit-step walk from `0` to `1^{2^k}` hits `treeMu ≥ (k - 1) / 2`. -/
theorem twoBitWalk_treeMu_barrier {k : ℕ} (hk : 1 ≤ k)
    (L : List (TreeBits k)) (hne : L ≠ [])
    (hhead : L.head hne = 0) (hlast : L.getLast hne = onesBits k)
    (hchain : L.IsChain IsTwoBitStep) :
    ∃ u ∈ L, (k + 1) / 2 ≤ treeMu u + 1 := by
  obtain ⟨hne', hhead'⟩ := head_expandTwoBitChain L hne
  obtain ⟨_, hlast'⟩ := getLast_expandTwoBitChain L hne
  have hW : IsBitWalk 0 (onesBits k) (expandTwoBitChain L) :=
    ⟨hne', hhead'.trans hhead, hlast'.trans hlast, isChain_expandTwoBitChain L hchain⟩
  obtain ⟨z, hz_mem, hz_mu⟩ := (tree_pebbling_barrier k).2 hk (expandTwoBitChain L) hW
  obtain ⟨u, hu_mem, hu_le⟩ := mem_expandTwoBitChain_bound L z hz_mem
  exact ⟨u, hu_mem, by omega⟩

/-- Reachability inside the sublevel set `{y : treeMu y ≤ B}` by 2-bit steps. -/
def LowMuReach {k : ℕ} (B : ℕ) (u v : TreeBits k) : Prop :=
  ∃ (L : List (TreeBits k)) (hne : L ≠ []),
    L.head hne = u ∧ L.getLast hne = v ∧
    L.IsChain IsTwoBitStep ∧ (∀ z ∈ L, treeMu z ≤ B)

theorem lowMuReach_refl {k : ℕ} {B : ℕ} {u : TreeBits k} (hu : treeMu u ≤ B) :
    LowMuReach B u u :=
  ⟨[u], by simp, rfl, rfl, List.IsChain.singleton u, fun z hz => by simp at hz; subst hz; exact hu⟩

theorem isTwoBitStep_symm {k : ℕ} {x y : TreeBits k} (h : IsTwoBitStep x y) :
    IsTwoBitStep y x := by
  rcases h with ⟨w₁, w₂, rfl | rfl | rfl⟩
  · exact ⟨w₁, w₂, Or.inl rfl⟩
  · refine ⟨w₁, w₂, Or.inr (Or.inl ?_)⟩
    funext i; simp [add_assoc]
  · refine ⟨w₂, w₁, Or.inr (Or.inr ?_)⟩
    funext i; simp [add_assoc]

theorem isChain_reverse_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) :
    ∀ L : List α, L.IsChain R → L.reverse.IsChain R
  | [], _ => List.IsChain.nil
  | [_], _ => by simp
  | a :: b :: rest, List.IsChain.cons_cons hab hrest => by
      have ih := isChain_reverse_symm hsym (b :: rest) hrest
      have happ : ∀ (M : List α) (hM : M ≠ []), M.IsChain R → R (M.getLast hM) a →
          (M ++ [a]).IsChain R := by
        intro M
        induction M with
        | nil => intro hM; exact absurd rfl hM
        | cons c cs ihM =>
            intro _ hch hlastR
            cases cs with
            | nil =>
                simp only [List.getLast_singleton] at hlastR
                exact List.IsChain.cons_cons hlastR (List.IsChain.singleton a)
            | cons d ds =>
                cases hch with
                | cons_cons hcd hds =>
                    exact List.IsChain.cons_cons hcd (ihM (by simp) hds hlastR)
      have hne_rev : (b :: rest).reverse ≠ [] := by simp
      have hlast_rev : ((b :: rest).reverse).getLast hne_rev = b := by simp
      simpa using happ (b :: rest).reverse hne_rev ih (by rw [hlast_rev]; exact hsym a b hab)

theorem lowMuReach_symm {k : ℕ} {B : ℕ} {u v : TreeBits k} (h : LowMuReach B u v) :
    LowMuReach B v u := by
  rcases h with ⟨L, hne, hhead, hlast, hchain, hmu⟩
  refine ⟨L.reverse, List.reverse_ne_nil_iff.mpr hne, ?_, ?_,
    isChain_reverse_symm (fun _ _ => isTwoBitStep_symm) L hchain,
    fun z hz => hmu z (List.mem_reverse.mp hz)⟩
  · rw [List.head_reverse, hlast]
  · rw [List.getLast_reverse, hhead]

theorem isChain_append_overlap {α : Type*} {R : α → α → Prop} :
    ∀ (L₁ L₂ : List α) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
      L₁.IsChain R → L₂.IsChain R → L₁.getLast h₁ = L₂.head h₂ →
      (L₁ ++ L₂.tail).IsChain R
  | [], _, h₁, _, _, _, _ => absurd rfl h₁
  | [_], L₂, _, h₂, _, hch₂, hjoin => by
      cases L₂ with
      | nil => exact absurd rfl h₂
      | cons b bs =>
          simp only [List.getLast_singleton, List.head_cons] at hjoin
          subst hjoin; simpa using hch₂
  | a :: b :: rest, L₂, _, h₂, List.IsChain.cons_cons hab hrest, hch₂, hjoin => by
      have ih := isChain_append_overlap (b :: rest) L₂ (by simp) h₂ hrest hch₂ hjoin
      exact List.IsChain.cons_cons hab ih

theorem lowMuReach_trans {k : ℕ} {B : ℕ} {u v w : TreeBits k}
    (h1 : LowMuReach B u v) (h2 : LowMuReach B v w) : LowMuReach B u w := by
  rcases h1 with ⟨L₁, hne₁, hh₁, hl₁, hc₁, hm₁⟩
  rcases h2 with ⟨L₂, hne₂, hh₂, hl₂, hc₂, hm₂⟩
  refine ⟨L₁ ++ L₂.tail, by simp [hne₁], ?_, ?_,
    isChain_append_overlap L₁ L₂ hne₁ hne₂ hc₁ hc₂ (hl₁.trans hh₂.symm), ?_⟩
  · cases L₁ with
    | nil => exact absurd rfl hne₁
    | cons a as => simpa using hh₁
  · cases L₂ with
    | nil => exact absurd rfl hne₂
    | cons b bs =>
        cases bs with
        | nil =>
            simp only [List.head_cons, List.getLast_singleton, List.tail_cons, List.append_nil] at hh₂ hl₂ ⊢
            exact hl₁.trans (hh₂.symm.trans hl₂)
        | cons c cs =>
            have hne_tl : (c :: cs) ≠ [] := by simp
            rw [List.tail_cons, List.getLast_append_of_ne_nil _ hne_tl]
            simpa using hl₂
  · intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · exact hm₁ z hz
    · exact hm₂ z (List.mem_of_mem_tail hz)

theorem isTwoBitStep_add_const {k : ℕ} {x y : TreeBits k} (c : TreeBits k)
    (h : IsTwoBitStep x y) : IsTwoBitStep (x + c) (y + c) := by
  rcases h with ⟨w₁, w₂, rfl | rfl | rfl⟩
  · exact ⟨w₁, w₂, Or.inl rfl⟩
  · refine ⟨w₁, w₂, Or.inr (Or.inl ?_)⟩; abel
  · refine ⟨w₁, w₂, Or.inr (Or.inr ?_)⟩; abel

theorem lowMuReach_add_ones {k : ℕ} {B : ℕ} {u v : TreeBits k} (h : LowMuReach B u v) :
    LowMuReach B (u + onesBits k) (v + onesBits k) := by
  rcases h with ⟨L, hne, hh, hl, hc, hm⟩
  refine ⟨L.map (· + onesBits k), map_ne_nil_of_ne_nil (· + onesBits k) hne, ?_, ?_,
    isChain_map_of_rel (· + onesBits k) (fun _ _ => isTwoBitStep_add_const (onesBits k)) L hc, ?_⟩
  · rw [List.head_map, hh]
  · rw [List.getLast_map, hl]
  · intro z hz
    rw [List.mem_map] at hz
    rcases hz with ⟨a, ha, rfl⟩
    rw [treeMu_compl]
    exact hm a ha

/-- **Disjointness of Partner Low-Weight Components (`K ∩ (1^m ⊕ K) = ∅`):**
Whenever `2 * B + 2 ≤ (k + 1) / 2` (`k ≥ 1`), no state `u` can reach `u + onesBits k` inside
`{z : treeMu z ≤ B}` by 2-bit steps! -/
theorem not_lowMuReach_compl {k B : ℕ} (hk : 1 ≤ k) (hB : 2 * B + 2 ≤ (k + 1) / 2)
    (u : TreeBits k) : ¬ LowMuReach B u (u + onesBits k) := by
  rintro ⟨L, hne, hh, hl, hc, hm⟩
  let L' := L.map (· + u)
  have hne' : L' ≠ [] := map_ne_nil_of_ne_nil (· + u) hne
  have hh' : L'.head hne' = 0 := by
    dsimp [L']; rw [List.head_map, hh, treeBits_add_self]
  have hl' : L'.getLast hne' = onesBits k := by
    dsimp [L']; rw [List.getLast_map, hl]
    funext i
    simp only [Pi.add_apply]
    have hcomm : u i + onesBits k i + u i = (u i + u i) + onesBits k i := by abel
    rw [hcomm, fin2_add_self, zero_add]
  have hc' : L'.IsChain IsTwoBitStep :=
    isChain_map_of_rel (· + u) (fun _ _ => isTwoBitStep_add_const u) L hc
  obtain ⟨z, hz_mem, hz_big⟩ := twoBitWalk_treeMu_barrier hk L' hne' hh' hl' hc'
  dsimp [L'] at hz_mem
  rw [List.mem_map] at hz_mem
  rcases hz_mem with ⟨a, ha_mem, rfl⟩
  have hu_le : treeMu u ≤ B := by
    rw [← hh]; exact hm _ (List.head_mem hne)
  have ha_le : treeMu a ≤ B := hm a ha_mem
  have hsum := treeMu_add_le a u
  omega

/-- Canonical binary-integer encoding of `TreeBits k` giving a strict total order on `TreeBits k`. -/
def treeBitsCode {k : ℕ} (x : TreeBits k) : ℕ :=
  ∑ i : Fin (2 ^ k), (x i).1 * 2 ^ i.1

theorem treeBitsCode_injective {k : ℕ} : Function.Injective (@treeBitsCode k) := by
  have hgen : ∀ (m : ℕ) (f g : Fin m → Fin 2),
      (∑ i : Fin m, (f i).1 * 2 ^ i.1) = (∑ i : Fin m, (g i).1 * 2 ^ i.1) → f = g := by
    intro m
    induction m with
    | zero => intro f g _; funext i; exact Fin.elim0 i
    | succ m ih =>
        intro f g hsum
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum
        have hlt : ∀ h : Fin (m + 1) → Fin 2,
            (∑ i : Fin m, (h i.castSucc).1 * 2 ^ i.1) < 2 ^ m := by
          clear f g hsum ih
          induction m with
          | zero => intro h; simp
          | succ n ihn =>
              intro h
              rw [Fin.sum_univ_castSucc]
              have h1 := ihn (fun i => h i.castSucc)
              have h2 : (h (Fin.last n).castSucc).1 = 0 ∨ (h (Fin.last n).castSucc).1 = 1 := by
                have := (h (Fin.last n).castSucc).2; omega
              simp only [Fin.val_castSucc, Fin.val_last] at h1 h2 ⊢
              rw [Nat.pow_succ]
              rcases h2 with h2 | h2 <;> rw [h2] <;> omega
        have hf_lt := hlt f
        have hg_lt := hlt g
        have hfl : (f (Fin.last m)).1 = 0 ∨ (f (Fin.last m)).1 = 1 := by
          have := (f (Fin.last m)).2; omega
        have hgl : (g (Fin.last m)).1 = 0 ∨ (g (Fin.last m)).1 = 1 := by
          have := (g (Fin.last m)).2; omega
        simp only [Fin.val_castSucc, Fin.val_last] at hsum hf_lt hg_lt
        have hlast_eq : (f (Fin.last m)).1 = (g (Fin.last m)).1 := by
          rcases hfl with hf0 | hf1 <;> rcases hgl with hg0 | hg1
          · rw [hf0, hg0]
          · rw [hf0, hg1] at hsum; omega
          · rw [hf1, hg0] at hsum; omega
          · rw [hf1, hg1]
        have hinit_eq : (∑ i : Fin m, (f i.castSucc).1 * 2 ^ i.1) =
            (∑ i : Fin m, (g i.castSucc).1 * 2 ^ i.1) := by
          rw [hlast_eq] at hsum; omega
        have hfg_init := ih (fun i => f i.castSucc) (fun i => g i.castSucc) hinit_eq
        funext i
        exact @Fin.lastCases m (fun j => f j = g j)
          (Fin.ext hlast_eq) (fun j => congrFun hfg_init j) i
  intro x y hxy
  exact hgen (2 ^ k) x y hxy

/-- Minimum `treeBitsCode` attained across the `LowMuReach B` connected component of `y`. -/
noncomputable def lowMuCompMin {k : ℕ} (B : ℕ) (y : TreeBits k) : ℕ :=
  let S : Finset ℕ :=
    (Finset.univ.filter fun u : TreeBits k =>
      (Classical.propDecidable (LowMuReach B y u)).decide).image treeBitsCode
  if h : S.Nonempty then S.min' h else 0

theorem lowMuCompMin_eq_of_reach {k B : ℕ} {u v : TreeBits k} (h : LowMuReach B u v) :
    lowMuCompMin B u = lowMuCompMin B v := by
  unfold lowMuCompMin
  have hset :
      (Finset.univ.filter fun z : TreeBits k => (Classical.propDecidable (LowMuReach B u z)).decide) =
      (Finset.univ.filter fun z : TreeBits k => (Classical.propDecidable (LowMuReach B v z)).decide) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun huz => lowMuReach_trans (lowMuReach_symm h) huz,
           fun hvz => lowMuReach_trans h hvz⟩
  rw [hset]

theorem lowMuCompMin_ne_compl {k B : ℕ} (hk : 1 ≤ k) (hB : 2 * B + 2 ≤ (k + 1) / 2)
    {y : TreeBits k} (hy : treeMu y ≤ B) :
    lowMuCompMin B y ≠ lowMuCompMin B (y + onesBits k) := by
  unfold lowMuCompMin
  dsimp only
  set F1 := Finset.univ.filter fun u : TreeBits k =>
    (Classical.propDecidable (LowMuReach B y u)).decide
  set F2 := Finset.univ.filter fun u : TreeBits k =>
    (Classical.propDecidable (LowMuReach B (y + onesBits k) u)).decide
  have h1_mem : y ∈ F1 := by
    simp [F1, decide_eq_true_eq, lowMuReach_refl hy]
  have h2_mem : y + onesBits k ∈ F2 := by
    have hy' : treeMu (y + onesBits k) ≤ B := by rw [treeMu_compl]; exact hy
    simp [F2, decide_eq_true_eq, lowMuReach_refl hy']
  have hS1 : (F1.image treeBitsCode).Nonempty := ⟨treeBitsCode y, Finset.mem_image_of_mem _ h1_mem⟩
  have hS2 : (F2.image treeBitsCode).Nonempty :=
    ⟨treeBitsCode (y + onesBits k), Finset.mem_image_of_mem _ h2_mem⟩
  simp only [hS1, hS2, ↓reduceDIte]
  intro heq
  have hm1 := Finset.min'_mem (F1.image treeBitsCode) hS1
  have hm2 := Finset.min'_mem (F2.image treeBitsCode) hS2
  rw [heq] at hm1
  rw [Finset.mem_image] at hm1 hm2
  rcases hm1 with ⟨u₁, hu₁, hcode₁⟩
  rcases hm2 with ⟨u₂, hu₂, hcode₂⟩
  have hu_eq : u₁ = u₂ := treeBitsCode_injective (hcode₁.trans hcode₂.symm)
  subst hu_eq
  simp only [F1, F2, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hu₁ hu₂
  exact not_lowMuReach_compl hk hB y (lowMuReach_trans hu₁ (lowMuReach_symm hu₂))

/-- **Antisymmetric Low-Weight Component Cut Sign `treeCutSign k B y ∈ {+1, -1}`:**
Assigns opposite signs to `{K, 1^m ⊕ K}` pairs of `LowMuReach B` connected components on
`{treeMu ≤ B}`, and pairs `{y, y + 1^m}` outside `{treeMu ≤ B}` by `treeBitsCode`. -/
noncomputable def treeCutSign {k : ℕ} (B : ℕ) (y : TreeBits k) : ℝ :=
  if treeMu y ≤ B then
    if lowMuCompMin B y < lowMuCompMin B (y + onesBits k) then 1 else -1
  else
    if treeBitsCode y < treeBitsCode (y + onesBits k) then 1 else -1

theorem treeCutSign_eq_one_or_neg_one {k : ℕ} (B : ℕ) (y : TreeBits k) :
    treeCutSign B y = 1 ∨ treeCutSign B y = -1 := by
  unfold treeCutSign
  split_ifs <;> simp

@[simp] theorem treeCutSign_sq {k : ℕ} (B : ℕ) (y : TreeBits k) :
    (treeCutSign B y) ^ 2 = 1 := by
  rcases treeCutSign_eq_one_or_neg_one B y with h | h <;> rw [h] <;> norm_num

/-- Exact antisymmetry `treeCutSign B (y + 1^m) = - treeCutSign B y` whenever `2 * B + 2 ≤ (k + 1) / 2`. -/
theorem treeCutSign_compl {k B : ℕ} (hk : 1 ≤ k) (hB : 2 * B + 2 ≤ (k + 1) / 2)
    (y : TreeBits k) :
    treeCutSign B (y + onesBits k) = - treeCutSign B y := by
  have invol : y + onesBits k + onesBits k = y := by
    rw [add_assoc, treeBits_add_self, add_zero]
  unfold treeCutSign
  rw [treeMu_compl, invol]
  by_cases hy : treeMu y ≤ B
  · simp only [hy, ↓reduceIte]
    have hne := lowMuCompMin_ne_compl hk hB hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (lowMuCompMin B (y + onesBits k) < lowMuCompMin B y) := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceIte]
    · have hnot : ¬ (lowMuCompMin B y < lowMuCompMin B (y + onesBits k)) := not_lt_of_gt hgt
      simp only [hgt, hnot, ↓reduceIte]; norm_num
  · simp only [hy, ↓reduceIte]
    have hne_vec : y ≠ y + onesBits k := by
      intro h
      have h2 := congrArg (· + y) h
      simp only [treeBits_add_self, add_comm (y + onesBits k) y, ← add_assoc, zero_add] at h2
      exact onesBits_ne_zero k h2.symm
    have hne_code : treeBitsCode y ≠ treeBitsCode (y + onesBits k) :=
      fun hc => hne_vec (treeBitsCode_injective hc)
    rcases lt_or_gt_of_ne hne_code with hlt | hgt
    · have hnot : ¬ (treeBitsCode (y + onesBits k) < treeBitsCode y) := not_lt_of_gt hlt
      simp only [hlt, hnot, ↓reduceIte]
    · have hnot : ¬ (treeBitsCode y < treeBitsCode (y + onesBits k)) := not_lt_of_gt hgt
      simp only [hgt, hnot, ↓reduceIte]; norm_num

/-- **Local Constancy Below the Barrier:**
If `u` and `v` differ by at most two bits (`IsTwoBitStep u v`) and `dp0 u + 2 ≤ B`, then
`treeCutSign B u = treeCutSign B v`! -/
theorem treeCutSign_eq_of_twoBitStep_of_dp0_le {k B : ℕ} {u v : TreeBits k}
    (hstep : IsTwoBitStep u v) (hdp : dp0 u + 2 ≤ B) :
    treeCutSign B u = treeCutSign B v := by
  have hmu_u : treeMu u ≤ B := by
    unfold treeMu at *; omega
  have hmu_v : treeMu v ≤ B := by
    have h1 : treeMu u + 2 ≤ B := by unfold treeMu at *; omega
    have h2 := (treeMu_twoBitStep_diff hstep).1
    omega
  have hreach : LowMuReach B u v :=
    ⟨[u, v], by simp, rfl, rfl,
      List.IsChain.cons_cons hstep (List.IsChain.singleton v),
      fun z hz => by
        rcases List.mem_cons.mp hz with hzu | hzv
        · rw [hzu]; exact hmu_u
        · simp at hzv; rw [hzv]; exact hmu_v⟩
  have hreach_c : LowMuReach B (u + onesBits k) (v + onesBits k) :=
    lowMuReach_add_ones hreach
  unfold treeCutSign
  simp only [hmu_u, hmu_v, ↓reduceIte,
    lowMuCompMin_eq_of_reach hreach, lowMuCompMin_eq_of_reach hreach_c]

end TruthMines.Results.ABN24SuperpolynomialBarrier

